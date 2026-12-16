# The window of Lean 2048. No game logic: it reports keys, clicks and ticks with `report`, and Lean
# answers with the commands below: clear, box, text, glow, veil, later.
# Lengths arrive in hundredths of a pixel and are multiplied by ::scale.

set system [tk windowingsystem]
wm withdraw .
wm title . "Lean 2048"
wm resizable . 0 0

# Full size if the screen is high enough, smaller on a small screen, larger on a dense one.
set dense [expr {$system eq "aqua" ? 1.0 : max(1.0, round([tk scaling] * 0.75 * 4) / 4.0)}]
set scale [expr {min($dense, ([winfo screenheight .] - 110) / 816.0)}]
set width [expr {round(580 * $scale)}]
set height [expr {round(816 * $scale)}]

canvas .c -width $width -height $height -highlightthickness 0 -borderwidth 0 -background #faf8ef
pack .c

set family "Clear Sans"
if {$family ni [font families]} {
    foreach family {"Helvetica Neue" "Segoe UI" "DejaVu Sans" "Arial"} {
        if {$family in [font families]} break
    }
}

proc px {length} { return [expr {$length * $::scale / 100.0}] }

# A font of a size and weight, made once.
proc font_for {size weight} {
    set pixels [expr {max(1, round([px $size]))}]
    set name "font_$pixels$weight"
    if {$name ni [font names]} {
        font create $name -family $::family -size -$pixels -weight $weight
    }
    return $name
}

proc clear {} {
    .c delete all
    after cancel show_cursor
    after idle show_cursor
    # Colours change while a message fades in: do not keep the corners of all of them.
    if {$::corners > 400} {
        foreach old [image names] { if {[string match corner_* $old]} { image delete $old } }
        set ::corners 0
    }
}
set corners 0

# A quarter of a disc as a small picture with smooth edges. `right` and `lower` say which quarter.
proc corner_picture {r color right lower} {
    set name "corner_$r$color$right$lower"
    if {$name in [image names]} { return $name }
    incr ::corners
    set rows {}
    for {set j 0} {$j < $r} {incr j} {
        set row {}
        for {set i 0} {$i < $r} {incr i} {
            set dx [expr {$right ? $i + 0.5 : $r - $i - 0.5}]
            set dy [expr {$lower ? $j + 0.5 : $r - $j - 0.5}]
            set cover [expr {min(1.0, max(0.0, $r - hypot($dx, $dy) + 0.5))}]
            lappend row $color[format %02x [expr {round(255 * $cover)}]]
        }
        lappend rows $row
    }
    image create photo $name -width $r -height $r
    $name put $rows
    return $name
}

# A box on systems whose canvas does not smooth edges (Linux, Windows).
proc pixel_box {layer x y w h radius color} {
    set x1 [expr {round([px $x])}]; set y1 [expr {round([px $y])}]
    set x2 [expr {round([px [expr {$x + $w}]])}]; set y2 [expr {round([px [expr {$y + $h}]])}]
    set r [expr {min(round([px $radius]), ($x2 - $x1) / 2, ($y2 - $y1) / 2)}]
    if {$r < 1} {
        .c create rectangle $x1 $y1 $x2 $y2 -fill $color -width 0 -tags $layer
        return
    }
    .c create rectangle [expr {$x1 + $r}] $y1 [expr {$x2 - $r}] $y2 -fill $color -width 0 -tags $layer
    .c create rectangle $x1 [expr {$y1 + $r}] $x2 [expr {$y2 - $r}] -fill $color -width 0 -tags $layer
    foreach {cx right} [list $x1 0 [expr {$x2 - $r}] 1] {
        foreach {cy lower} [list $y1 0 [expr {$y2 - $r}] 1] {
            .c create image $cx $cy -anchor nw -image [corner_picture $r $color $right $lower] -tags $layer
        }
    }
}

# A box with round corners.
proc box {layer x y w h radius color} {
    if {$::system ne "aqua"} { return [pixel_box $layer $x $y $w $h $radius $color] }
    set x1 [px $x]; set y1 [px $y]
    set x2 [px [expr {$x + $w}]]; set y2 [px [expr {$y + $h}]]
    set r [px $radius]
    if {$r < 1} {
        .c create rectangle $x1 $y1 $x2 $y2 -fill $color -width 0 -tags $layer
        return
    }
    set points {}
    foreach {cx cy from} [list [expr {$x2 - $r}] [expr {$y1 + $r}] -90 [expr {$x2 - $r}] [expr {$y2 - $r}] 0 \
            [expr {$x1 + $r}] [expr {$y2 - $r}] 90 [expr {$x1 + $r}] [expr {$y1 + $r}] 180] {
        foreach step {0 22.5 45 67.5 90} {
            set angle [expr {($from + $step) * 0.017453292519943295}]
            lappend points [expr {$cx + $r * cos($angle)}] [expr {$cy + $r * sin($angle)}]
        }
    }
    .c create polygon $points -fill $color -outline {} -tags $layer
}

# A line of text made of pieces: normal or bold, and the words.
proc text {layer x y size align color args} {
    set total 0
    foreach {weight words} $args { incr total [font measure [font_for $size $weight] $words] }
    set left [px $x]
    if {$align eq "center"} { set left [expr {$left - $total / 2.0}] }
    if {$align eq "e"} { set left [expr {$left - $total}] }
    foreach {weight words} $args {
        set font [font_for $size $weight]
        .c create text $left [px $y] -text $words -font $font -fill $color -anchor w -tags $layer
        set left [expr {$left + [font measure $font $words]}]
    }
}

# How much of a soft shadow of 30 pixels falls on a point at distance d from the middle of a side
# of length 127 (the tile and 10 pixels around it).
proc shade {d} {
    set total 0
    foreach {edge sign} {63.5 1 -63.5 -1} {
        set z [expr {($edge - $d) / (15 * sqrt(2))}]
        # The error function, by a standard approximation.
        set t [expr {1 / (1 + 0.3275911 * abs($z))}]
        set erf [expr {1 - ((((1.061405429 * $t - 1.453152027) * $t + 1.421413741) * $t - 0.284496736) * $t
                + 0.254829592) * $t * exp(-$z * $z)}]
        if {$z < 0} { set erf [expr {-$erf}] }
        set total [expr {$total + $sign * $erf / 2}]
    }
    return $total
}

# The golden glow around a tile, as a picture with transparency. Made once for each level.
proc glow_picture {level} {
    set name "glow_$level"
    if {$name in [image names]} { return $name }
    set strength [lindex {0 0.2381 0.31746 0.39683 0.47619 0.55556} $level]
    set half [expr {int(54 * $::scale) + int(44 * $::scale)}]
    set small [expr {($half + 1) / 2}]
    set column {}
    for {set i -$small} {$i < $small} {incr i} { lappend column [shade [expr {(2 * $i + 1) / $::scale}]] }
    set rows {}
    foreach a $column {
        set row {}
        foreach b $column { lappend row [format "#f3d774%02x" [expr {round(255 * $strength * $a * $b)}]] }
        lappend rows $row
    }
    set half_size [image create photo -width [expr {2 * $small}] -height [expr {2 * $small}]]
    $half_size put $rows
    image create photo $name
    $name copy $half_size -zoom 2
    image delete $half_size
    return $name
}

proc glow {layer x y level} {
    .c create image [px [expr {$x + 5350}]] [px [expr {$y + 5350}]] -image [glow_picture $level] -tags $layer
}

# A see-through sheet with round corners.
proc veil {layer x y w h radius color percent} {
    set w [expr {round([px $w])}]; set h [expr {round([px $h])}]; set r [expr {round([px $radius])}]
    if {"sheet" ni [image names]} { image create photo sheet -width $w -height $h }
    if {![info exists ::sheet_now] || $::sheet_now ne "$color $percent"} {
        set ::sheet_now "$color $percent"
        set full [format %02x [expr {round(2.55 * $percent)}]]
        sheet put $color$full -to 0 0 $w $h
        for {set row 0} {$row < $r} {incr row} {
            set inset [expr {$r - sqrt($r * $r - ($r - $row - 0.5) ** 2)}]
            set n [expr {int($inset)}]
            set part $color[format %02x [expr {round(2.55 * $percent * (1 - $inset + $n))}]]
            foreach line [list $row [expr {$h - 1 - $row}]] {
                if {$n > 0} {
                    sheet put ${color}00 -to 0 $line $n [expr {$line + 1}]
                    sheet put ${color}00 -to [expr {$w - $n}] $line $w [expr {$line + 1}]
                }
                sheet put $part -to $n $line [expr {$n + 1}] [expr {$line + 1}]
                sheet put $part -to [expr {$w - $n - 1}] $line [expr {$w - $n}] [expr {$line + 1}]
            }
        }
    }
    .c create image [px $x] [px $y] -anchor nw -image sheet -tags $layer
}

# Something still moves: ask for the next picture soon.
proc later {} {
    after cancel {report tick}
    after 12 {report tick}
}

proc click {x y} {
    report "click [expr {round($x * 100 / $::scale)}] [expr {round($y * 100 / $::scale)}]"
}

proc about {} {
    tk_messageBox -parent . -title "About Lean 2048" -message "Lean 2048 $::version" -detail \
"The game 2048 with its rules written and proved in Lean 4.

This is a remake, not the official version. The original 2048 was created by Gabriele Cirulli \
(https://github.com/gabrielecirulli/2048, MIT licence), who is not involved in this remake.

Font: Clear Sans, © 2012 Intel Corporation, Apache License 2.0."
}

bind . <KeyPress> {report "key %K %s"}
bind .c <ButtonRelease-1> {click %x %y}
# A hand over a button. Looked at again after each drawing, because buttons come and go.
set hand [expr {$system eq "aqua" ? "pointinghand" : "hand2"}]
proc show_cursor {} {
    set x [expr {[winfo pointerx .c] - [winfo rootx .c]}]
    set y [expr {[winfo pointery .c] - [winfo rooty .c]}]
    set cursor {}
    foreach item [.c find overlapping $x $y $x $y] {
        if {"button" in [.c gettags $item]} { set cursor $::hand }
    }
    if {[.c cget -cursor] ne $cursor} { .c configure -cursor $cursor }
}
bind .c <Motion> show_cursor
wm protocol . WM_DELETE_WINDOW exit
proc bgerror {message} { puts stderr "Lean 2048: $message\n$::errorInfo" }

if {$system eq "aqua"} {
    menu .menu
    menu .menu.apple -tearoff 0
    .menu.apple add command -label "About Lean 2048" -command about
    .menu add cascade -menu .menu.apple
    menu .menu.game -tearoff 0
    .menu.game add command -label "New Game" -command {report "key r 0"}
    .menu add cascade -label "Game" -menu .menu.game
    . configure -menu .menu
    catch {tk::unsupported::MacWindowStyle appearance . aqua}
    proc ::tk::mac::ReopenApplication {} { wm deiconify .; raise . }
    proc ::tk::mac::Quit {} { exit }
} else {
    bind . <F1> about
    set icon [file join [file dirname [info script]] icon.png]
    if {[file exists $icon]} { wm iconphoto . -default [image create photo -file $icon] }
}

wm geometry . +[expr {([winfo screenwidth .] - $width) / 2}]+[expr {max(0, ([winfo screenheight .] - $height - 60) / 2)}]
begin
wm deiconify .
raise .
focus -force .
