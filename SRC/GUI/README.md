# The window on lean-gtk

The window of Lean 2048 on Linux, drawn by [lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk), a GUI toolkit
written in Lean, at its tag v1.0.0-rc1. The game, its picture, its keys and buttons and the saved game are the same code as
on the other systems (`../LEAN`). There is no C code of our own here. On Mac and Windows the window is made with Tcl/Tk
(`../NATIVE`), see "Why only Linux".

```sh
cd SRC/GUI
lake build                                 # the program and all proofs, lean-gtk included
python3 ../TOOLS/claims.py check           # Challenge.lean matches the proofs
python3 ../TOOLS/claims.py window lake     # no claim is unproved or assumes more
lake build picture-test && .lake/build/bin/picture-test   # looks at the pixels of 36 pictures
.lake/build/bin/lean-2048
```

| File | What is in it |
|---|---|
| `Window/Paint.lean` | from the shapes of the picture to lean-gtk's drawing commands |
| `Window/App.lean` | the program: messages, keys, clicks, what is asked of the world |
| `Window/Main.lean` | fonts, random numbers, the file with the saved game |
| `Window/Screen.lean` | asks the X server for the size of the screen and of its letters |
| `Window/Rules.lean` | the words the claims are written with |
| `Window/Proof` | the proofs |
| `test/Picture.lean` | a test that such pictures exist and have the right pixels, at six zooms |
| `Challenge.lean` | the eight claims without their proofs |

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
  a message fades in. The table of colours itself is part of the definitions: read it in `../LEAN/CODE/Draw.lean`.
- lean-gtk adds its own animations between the picture and the screen. The game uses none, but this step is not part of
  `picture_is_the_drawing_of_the_state`. Neither is the way from the painted picture to the X11 server.
- That the colours are right at a zoom other than 1; `test/Picture.lean` only tests that the window is filled there.
- The text about the app, `Window/Screen.lean`, `Window/Main.lean`: reading the fonts, the clock, random numbers and the file. Lean's compiler, the X11 server.

## What this window does not have, compared with Tcl/Tk

- The mouse pointer does not become a hand over a button.
- The window has no icon of its own. The desktop finds the icon through the entry in its menu (`StartupWMClass`), so a
  program that was only unpacked shows none.
- F1 shows the text about the app over the board, not in a window of its own.

The window becomes smaller if it does not fit on the screen, and larger if the desktop asks for larger letters
(`Xft.dpi`), as with Tcl/Tk. If the window ends inside a pixel, its last column or row is mixed with the background of the
window, which is the same cream.

## Why only Linux

- **macOS.** The driver in v1.0.0-rc1 always lets the player change the size of the window and does not use the largest
  and smallest size a program asks for (`c/macos/lgtk_appkit.m`, `lgtk_mac_open`). This window has one size, so a larger
  one would be partly empty and a smaller one cut off. We also have no Mac with a screen to test it on. Not tried.
- **Windows.** v1.0.0-rc1 has no driver. There is one on lean-gtk's main branch since 25 December 2026, in no release
  yet. Not tried.

## Notes about lean-gtk (v1.0.0-rc1, read again on main at 55d37cb)

1. **It stops when there is no `~/.Xauthority`.** With `authority := none`, no `XAUTHORITY` and no such file, `Driver.run`
   ends with `no such file or directory`. Seen under a plain `Xvfb :7`; other programs connect without a password then.
   Smallest example: `Xvfb :7 & env -u XAUTHORITY HOME=/tmp/empty DISPLAY=:7 <any program>`. Worked around in
   `Window/Main.lean` (`authority`).
2. **No pointer shape for a view.** `Backend/X11/Cursor.lean` has the shapes, but a program cannot ask for the hand over
   its own button.
3. **No window icon.** `Backend/X11/Icon.lean` can make one, but neither `Config` nor `WindowOptions` takes a picture.
4. **A program cannot learn the size of the screen**, so a window with a fixed size cannot choose a smaller scale when it
   does not fit. Worked around in `Window/Screen.lean` with a connection of its own.
5. **`Sub.activated` and `Sub.rawKeys` do not say which window an event came from.** With a second window (an "About"
   box) a click there cannot be told from a click on the board.
6. **`Canvas` always paints under a transform**, and shadows are slow there. A node with its own `draw` in device pixels
   was used instead. A `Canvas` without transform would help games.
7. **No theorem about the inside of a rounded rectangle** (that its coverage is full there). It is needed to say anything
   about the colour of a box. `Window/Proof/Cover.lean` has one that could move to lean-gtk.
8. **Private definitions in `LaidOut.buildPaint` and `MeasuredTree.prepare`** make it hard to prove what a custom node
   paints. A theorem "a node with only `draw` paints exactly that, cut to its frame" would save each program about 200
   lines (`Window/Proof/Picture.lean`).
9. **`PaintedTree.render` is very slow** when it is called directly: one picture took more than 100 seconds. The program
   uses `Presentation.surfacePresent`, which is proved equal and takes well under a second.
10. **The class of the window is always `LeanGtk`**, whatever `applicationName` says, so two programs on lean-gtk look like
   one to the desktop.

What worked well: the build needs only Lean, the program links against nothing but the C library, it uses no processor
time at rest, and the theorems about whole runs (`window_runtime_run`, `window_runtime_source`) were easy to use.
