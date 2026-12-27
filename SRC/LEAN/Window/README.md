# The window on lean-gtk

The window of Lean 2048 drawn by [lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk), a GUI toolkit written
in Lean. The game, its picture, its keys and buttons and the saved game are the same code on every system (`../CODE`).
There is no C code of our own here.

**What is released:** on Linux this window. On macOS and Windows still the one made with Tcl/Tk (`../../NATIVE`); this one can
be built there and tried, see "macOS and Windows".

lean-gtk is taken at commit `8a37ebe`, for now on its branch `local-notation` (pull request 53 there): its main branch of
26 December 2026 with two notations made `local`, which VeriLib's checker needs. Before a release the pin moves to the commit
on main after that merge.

```sh
cd SRC/LEAN
lake build Window lean-2048                # the program and all proofs, lean-gtk included
python3 ../TOOLS/claims.py check           # SPEC/Challenge matches the proofs
python3 ../TOOLS/claims.py window lake     # no claim is unproved or assumes more
lake build picture-test && .lake/build/bin/picture-test   # looks at the pixels of 36 pictures
.lake/build/bin/lean-2048
```

| File | What is in it |
|---|---|
| `Paint.lean` | from the shapes of the picture to lean-gtk's drawing commands |
| `App.lean` | the program: messages, keys, clicks, what is asked of the world |
| `World.lean` | fonts, random numbers, the file with the saved game, the command line |
| `Main.lean` | the program on Linux and Windows |
| `Fit.lean` | the same program in a window that may be smaller, for macOS and Windows |
| `Mac.lean`, `../macos.sh` | the program on macOS with its menu, and its build |
| `Screen.lean` | asks the X server for the size of the screen and of its letters |
| `Rules.lean` | the words the claims are written with |
| `Proof` | the proofs |
| `../test/window.py` | plays in the real window on Linux, macOS or Windows and keeps pictures of the screen |
| `../test/Picture.lean` | a test that such pictures exist and have the right pixels, at six zooms |
| `../SPEC/Challenge/Window` | the eight claims without their proofs |

## What is proved

- `picture_is_the_drawing_of_the_state`: every pixel lean-gtk paints in the window is the one that the drawing commands for
  the current state give, and nothing outside the window changes. For every zoom. This is about the picture lean-gtk makes,
  not about how it reaches the screen.
- `picture_covers_the_window`: at normal size no pixel of an older picture stays.
- `tiles_have_the_colour_of_their_number`: at normal size, a strip of 60 by 11 pixels in every resting tile has exactly the
  red, green and blue that belong to its number.
- `click_on_a_button_works`, `arrow_keys_work`: from lean-gtk's report of the mouse or the key to the step of the game,
  while the text about the app (F1) is closed.
- `every_change_is_saved`: a changed game is saved at once, and exactly that game.
- `program_only_asks_for_random_numbers_and_saving`: in every run, the program asks lean-gtk for nothing else.
- `window_always_plays_by_the_rules`: in every run, whatever is reported in whatever order, the game only reaches states
  that a player can get to, and the windows are made from such a state.

Eleven wrong versions were tried, and the proofs fail for each of them: click on press instead of release; a changed game
not saved; the old game saved; up and down exchanged; the window closes itself; boxes 4 pixels too far right; letters
painted anywhere; shapes in reverse order; the zoom ignored; a line of text over the tiles; the red channel taken from
blue. The first wording of the tile claim did not notice this last one, so it was made sharper.

## What is not proved

- That the letters look like the right digits, the glow, the rest of each tile, and the colours while something moves or
  a message fades in. The table of colours itself is part of the definitions: read it in `../CODE/Draw.lean`.
- lean-gtk adds its own animations between the picture and the screen. The game uses none, but this step is not part of
  `picture_is_the_drawing_of_the_state`. Neither is the way from the painted picture to the X11 server.
- That the colours are right at a zoom other than 1; `test/Picture.lean` only tests that the window is filled there.
- The window with the text about the app, the hand over a button, `Window/Screen.lean`, `Window/Main.lean`: reading the fonts, the clock, random numbers and the file. Lean's compiler, the X11 server.

## What this window does not have, compared with Tcl/Tk

- The desktop chooses the place of the window with the text about the app (F1). While it is open, a key or a click in either
  window, or closing one of them, closes only that text, much as the message box of Tcl/Tk had to be answered first.

The pointer is a hand over a button, and the window has its icon and a class of its own (`Lean2048`), as with Tcl/Tk.
The window becomes smaller if it does not fit on the screen, and larger if the desktop asks for larger letters
(`Xft.dpi`), as with Tcl/Tk. If the window ends inside a pixel, its last column or row is mixed with the background of the
window, which is the same cream.

## macOS and Windows

```sh
bash SRC/LEAN/macos.sh OUT          # on an Apple silicon Mac: OUT/Lean 2048.app
cd SRC/LEAN && lake build lean-2048 # on Windows, with the compiler named in lean-gtk's docs/tutorial.md
```

`.github/workflows/window.yml` builds both, plays in the real windows, and keeps pictures of the screen.

**What the claims say here.** They are about `program` in `Window/App.lean`. On these systems `fitted` in `Window/Fit.lean`
runs: it uses the same `update`, shapes and drawing commands, but it can make the window smaller, turns the place of a click
and of the pointer back, picks the glow for the density of the screen, and shows the text about the app over the board. No
claim covers these additions; they are tested.

**Compared with the released window** (Tcl/Tk):

| | Tcl/Tk | lean-gtk |
|---|---|---|
| size | 580 x 816, smaller if the screen is lower | the same; it also counts the taskbar, the Dock and the menu bar |
| place | centre of the screen | macOS and Windows choose it |
| dense screens | Windows in quarter steps, Mac in points | drawn for the density of the screen |
| icon | yes | yes: from the app on a Mac, from the program on Windows |
| F1, and About on a Mac | a window of its own | a text over the board: lean-gtk has one window for each program here |
| pointer over a button | hand | hand |
| menu "Lean 2048" on a Mac | About, Hide, Quit (⌘Q) | the same, from lean-gtk |
| when saving fails | a line under the board | the same line, from the same code; not tried on these systems |

**Seen so far**, only on the machines of GitHub Actions (macOS 15, Windows Server 2025), both with a screen of 1024 x 768 at
density 1, so the window was always the smaller one: start, keys, a click on New Game, F1, closing, the icon; on the Mac
also the hand over New Game, About, Hide and New Game from the menus, and ⌘Q. The Windows machine has no mouse and shows no
pointer: there the test asks which one the window has set. **Not seen:** the window at full size on these systems, a dense
screen, two screens, and a person playing on a real Mac or PC. On Linux the same test plays on a virtual screen of
1400 x 1000, with the window at full size.

## Notes about lean-gtk

What was missing here in v1.0.0-rc1 is in its main branch now, and used: a start without `~/.Xauthority`, the hand over a
button, icon and class of the window, keys and clicks by window, the room on the screen (macOS and Windows), and on a Mac
a window of a fixed size and the menu with About, Hide and Quit. Still open:

1. **On X11 a program cannot learn the size of the screen**, so a window with a fixed size cannot choose a smaller scale
   when it does not fit. Worked around in `Window/Screen.lean` with a connection of its own.
2. **One window for each program on macOS and Windows**, so the text about the app lies over the board there.
3. **A held key that opens a window is a new key there.** On X11 the repeats of F1 reach the new window as first presses
   (`repeat` is false, and `Sub.activated` sends them). `ofAbout` in `Window/App.lean` leaves F1 out for that reason.
4. **`Canvas` always paints under a transform**, and shadows are slow there. A node with its own `draw` in device pixels
   was used instead. Seen in v1.0.0-rc1, not measured again.
5. **No theorem about the inside of a rounded rectangle** (that its coverage is full there). It is needed to say anything
   about the colour of a box. `Window/Proof/Cover.lean` has one that could move to lean-gtk.
6. **Private definitions in `LaidOut.buildPaint` and `MeasuredTree.prepare`** make it hard to prove what a custom node
   paints. A theorem "a node with only `draw` paints exactly that, cut to its frame" would save each program about 200
   lines (`Window/Proof/Picture.lean`).

What worked well: the build needs only Lean, the program links against nothing but the C library, it uses no processor
time at rest, and the theorems about whole runs (`window_runtime_run`, `window_runtime_source`) were easy to use.
