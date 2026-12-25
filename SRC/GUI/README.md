# The window on lean-gtk

The window of Lean 2048 drawn by [lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk), a GUI toolkit written
in Lean. The game, its picture, its keys and buttons and the saved game are the same code on every system (`../LEAN`).
There is no C code of our own here.

**What is released:** on Linux this window. On macOS and Windows still the one made with Tcl/Tk (`../NATIVE`); this one can
be built there and tried, see "macOS and Windows".

lean-gtk is taken at commit `fc92302` of its branch `for-lean-2048`: its main branch of 25 December 2026 with eight changes
that this window needs or profits from and that are not merged yet (pull requests 27 to 30 and 34 to 37 there). Before a
release the pin must move to a commit of its main branch.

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
| `Window/World.lean` | fonts, random numbers, the file with the saved game, the command line |
| `Window/Main.lean` | the program on Linux and Windows |
| `Window/Fit.lean` | the same program in a window that may be smaller, for macOS and Windows |
| `Window/Mac.lean`, `macos.sh` | the program on macOS with its menu, and its build |
| `Window/Screen.lean` | asks the X server for the size of the screen and of its letters |
| `Window/Rules.lean` | the words the claims are written with |
| `Window/Proof` | the proofs |
| `test/window.py` | plays in the real window on macOS or Windows and keeps pictures of the screen |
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

## macOS and Windows

```sh
bash SRC/GUI/macos.sh OUT          # on an Apple silicon Mac: OUT/Lean 2048.app
cd SRC/GUI && lake build lean-2048 # on Windows, with the compiler named in lean-gtk's docs/tutorial.md
```

`.github/workflows/window.yml` builds both, plays in the real windows, and keeps pictures of the screen.

**What the claims say here.** They are about `program` in `Window/App.lean`. On these systems `fitted` in `Window/Fit.lean`
runs: it uses the same `update`, shapes and drawing commands, but it can make the window smaller, turns the place of a click
back, picks the glow for the density of the screen, and can quit. No claim covers these additions; they are tested.

**Compared with the released window** (Tcl/Tk):

| | Tcl/Tk | lean-gtk |
|---|---|---|
| size | 580 x 816, smaller if the screen is lower | the same; it also counts the taskbar, the Dock and the menu bar |
| place | centre of the screen | macOS and Windows choose it |
| dense screens | Windows in quarter steps, Mac in points | drawn for the density of the screen |
| icon | yes | yes: from the app on a Mac, from the program on Windows |
| F1 | a window of its own | a text over the board, as on Linux |
| pointer over a button | hand | arrow |
| About on a Mac | in the menu "Lean 2048" | in the menu "Game" |
| Quit on a Mac | in the menu "Lean 2048", ⌘Q | in the menu "Game", ⌘Q, written "Meta+Q" there |
| when saving fails | a line under the board | the same line, from the same code; not tried on these systems |

**Seen so far**, only on the machines of GitHub Actions (macOS 15, Windows Server 2025), both with a screen of 1024 x 768 at
density 1: start, keys, a click on New Game, F1, closing, the icon; on the Mac also the menu, ⌘Q and a start with `open`. The
window was therefore always the smaller one. **Not seen:** the window at full size, a dense screen, two screens, and a person
playing on a real Mac or PC.

## Notes about lean-gtk (v1.0.0-rc1, read again on main at 55d37cb)

Reported there: 1 is pull request 28, 3 and 10 are 29, 4 is 30 for macOS and Windows, 2 is issue 31, 5 is issue 32. Found with
the Mac and Windows windows: no fixed size on a Mac (27), a window partly under the taskbar (34), a Mac app that ended at once
(35), a Mac menu that closed with every frame (36), a sent shortcut that ended the program (37), and an application menu
without About, Hide and Quit (issue 33).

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
