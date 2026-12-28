/-
The claims about the picture speak of every picture that lean-gtk prepares for the window. This test shows that there are
such pictures, and looks at their pixels: for some games and some sizes, lean-gtk prepares the picture without an error,
paints nothing outside the window, leaves nothing of the old picture inside, and gives the tiles their colours.
-/
import Window.Main
import Window.Rules
import LeanGtk.App.Fast.Surface

open LeanGtk Lean2048 Lean2048.Window

private def rolls : Rolls := ⟨⟨3, 5⟩, ⟨1, 2⟩⟩

/-- Name, saved game, a move to the right first, the time since then, the text about the app. -/
private def games : List (String × String × Bool × Nat × Bool) :=
  [ ("all tiles", "2048 1 90000 50000 1 2 4 8 16 32 64 128 256 512 1024 2048 4096 8 8 0 2", false, 5000, false),
    ("a new game", "", false, 5000, false),
    ("won", "2048 1 20480 20480 0 2048 1024 4 2 8 16 32 64 0 0 0 0 2 0 0 0", false, 9000, false),
    ("over", "2048 1 3000 900 0 2 4 8 16 4 8 16 32 8 16 32 64 32 64 128 0", true, 9000, false),
    ("moving", "2048 1 60 20 0 2 4 8 0 0 0 0 0 0 0 0 0 0 0 0 2", true, 60, false),
    ("about", "2048 1 60 20 0 2 4 8 16 0 0 0 0 0 0 0 0 0 0 0 2", false, 5000, true) ]

private def lim : Limits := .default

/-- The number of wrong pixels in one picture. -/
private def wrong (look : Look) (fonts : LayoutFonts lim) (scale : Scale) (m : Model) (tiles : Bool) : IO Nat := do
  let settings : Snapshot.Context lim := { fonts, scale, constraints := .tight windowSize }
  -- With the text about the app open this is the program with one window, which shows it over the board.
  let shown := if m.about then fitted look [(scale.factor, Thunk.pure look.glow)] 1 m else program look m
  let frame ← Driver.checked (Snapshot.buildWith Snapshot.keyed settings shown none ⟨m, []⟩)
  let window := windowAt scale
  -- On two different backgrounds, a little larger than the window. This is the painter the program runs with; lean-gtk
  -- proves that it gives the same pixels as the one in the claims, which is too slow for a test.
  let (w, h) := (window.x1.toNat + 7, window.y1.toNat + 5)
  let on := fun background => return (← Driver.checked
    (Presentation.surfacePresent { w, h, background } none frame)).front.surface
  let red := Rgba.ofRgb 255 0 0
  let blue := Rgba.ofRgb 0 0 255
  let one ← on red
  let two ← on blue
  -- Where the window ends inside a pixel, its last column or row is mixed with the background. The program's is cream,
  -- like the edge of the picture, so nothing is seen of it.
  let real ← on (rgba cream)
  let whole := scale.factor * 4 = (scale.factor * 4).floor
  let mut bad := 0
  for y in [0:h] do
    for x in [0:w] do
      let (a, b) := (one.get x y, two.get x y)
      if window.contains ⟨x, y⟩ then
        if a != b && (whole || real.get x y != rgba cream) then bad := bad + 1
      else if a != red || b != blue then bad := bad + 1
  if tiles && scale.factor = 1 then
    for r in [0:4] do
      for c in [0:4] do
        let v := cellAt m.app.game.board (r, c)
        if v ≠ 0 then
          let s := strip (r, c)
          for y in [s.y0.toNat:s.y1.toNat] do
            for x in [s.x0.toNat:s.x1.toNat] do
              if one.get x y != rgba (tileColor v) then bad := bad + 1
  return bad

def main : IO UInt32 := do
  let mut failed := false
  let fonts ← Driver.startupFonts none
  for zoom in [(1 : Rat) / 2, 658 / 816, 1, 5 / 4, 3 / 2, 2] do
    let some scale := Scale.ofRat? zoom | throw (.userError "not a scale")
    let look ← readLook zoom
    for (name, saved, move, time, about) in games do
      let begin_ : App := { game := start saved rolls, since := 0 }
      let app := if move then { game := step begin_.game (.move .right) rolls, since := 0 } else begin_
      if name = "over" && !app.game.over then throw (.userError "the game is not over")
      if name = "won" && !app.game.won then throw (.userError "the game is not won")
      let m : Model := { app, now := time, notice := none, about }
      let bad ← wrong look fonts scale m (time = 5000 && !about)
      IO.println s!"{if bad = 0 then "ok  " else "BAD "} zoom {zoom}, {name}: {bad} wrong pixels"
      (← IO.getStdout).flush
      if bad ≠ 0 then failed := true
  return if failed then 1 else 0
