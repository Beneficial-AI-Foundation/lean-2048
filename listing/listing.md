# Lean 2048: texts for the app page

**Name:** Lean2048
**Version:** 1.0.0
**Category:** Games
**Licence:** MIT
**Author:** Armin Vrevic. The downloads are built by VeriLib: the Mac app is signed with the Developer ID of Improve the
News Foundation, and the Linux package and the Windows installer name the Beneficial AI Foundation.
**Source:** https://github.com/Beneficial-AI-Foundation/lean-2048

## Tagline

The number puzzle 2048, with rules that are mathematically proved.

## Short description

Slide the tiles with the arrow keys (or W, A, S, D, or H, J, K, L), join equal numbers and try to reach 2048. R or the
button "New Game" starts over. Lean 2048 is a remake of the well-known puzzle for your computer. It works without the
internet, has no ads and continues your game where you stopped. Its rules are not only tested: they are written in the
language Lean 4 and proved for every game that can be played.

## What is proved

A computer has checked a mathematical proof of each of these, for every game and all random numbers:

- The tiles slide and merge by the rule of 2048. A tile merges at most once per move, and no tile gets lost.
- After a move that changed the board, exactly one new tile appears, a 2 or a 4, in an empty cell. A move that changes
  nothing adds nothing.
- The score grows by exactly the sum of the tiles made by merging. The best score is always exact.
- "Game over!" is shown exactly when no move is left. "You win!" is shown exactly when there is a tile of 2048 or more,
  you have not chosen "Keep going" and a move is still possible; this is also so for a saved game that is opened again.
  Both messages fade in and are fully there two seconds after your last move; from then on this is proved. While they
  fade in it is proved that "Game over!" is only shown when no move is left, that "You win!" is only shown when there is
  a tile of 2048 or more and you have not chosen "Keep going", and that both are never shown together.
- Once the tiles have stopped sliding (0.3 seconds after a move), the picture shows exactly the tiles of the board. At
  every moment it shows the score and the best score, each under its own label. (This is the picture as the game's code
  describes it; how it is drawn in the window is listed under "What is trusted".)
- Each key and button does what it says. Other keys, clicks beside the buttons and time passing change nothing.
- Saving and opening: the text the app saves holds the tiles, the score and whether you chose "Keep going", and these
  come back unchanged when the app starts from this text. Its best score is the higher of yours and the one in the old
  text that it replaces (for example from a second window). From the text of a lost game a new game begins and keeps
  the best score. (When the app saves, and reading and writing the file on the disk, are trusted, see below.)

All claims (the certificate calls them specifications; each is a theorem in Lean), in plain English next to the exact
statement, are in the source code in `SRC/LEAN/SPEC/Challenge`
(https://github.com/Beneficial-AI-Foundation/lean-2048/tree/main/SRC/LEAN/SPEC/Challenge) and on the certificate.

**The window.** From this version the app draws its window with lean-gtk
(https://github.com/Beneficial-AI-Foundation/lean-gtk), a toolkit written in Lean, on all three systems. Eight more claims
are proved about it, stated for the program as it runs on Linux:

- Every pixel lean-gtk paints is the one that the drawing commands for the current game give, and nothing is painted
  outside the window. At normal size nothing of an older picture stays.
- At normal size, a strip in the upper left part of each resting tile has exactly the colour that belongs to its
  number, unless a message lies over the board or the text about the app is open.
- A click on a button does what the button says, and the arrow keys move the tiles, from lean-gtk's report of the
  mouse or the key to the step of the game.
- Every change of the game asks to be saved at once. Besides its window, the program asks lean-gtk only for random
  numbers and for saving.
- Whatever lean-gtk reports and in whatever order, the game only reaches states that a player can get to by the rules.

These eight are on the certificate too, under "Window". On Mac and Windows the same code makes the picture, reads the keys
and asks to save, but one more step fits the window to the screen, finds the place of a click in it and shows the text about
the app over the board. No claim covers that step.

Certificate: VeriLib's certificate for this version lists the 48 claims, and Lean has checked all 48. VeriLib still
marks the certificate "Not yet certified" and "Not yet anchored on Ethereum mainnet": its record is on the Sepolia test
network only. Until both marks are gone, read "proved" on this page as "checked by Lean, certificate not yet complete".

## What is tested

- Thousands of moves are played through the game's code in the finished program, without the window, while a second,
  independent set of rules checks every step. This is part of every build.
- A test program (`SRC/TEST/compare_original.js`, not part of the build) plays the same random games in the original
  2048 and in this app and compares every step, including winning, "Keep going" and losing.
- Saving is tested on the real disk in every build: damaged files and two running copies of the app. The test for a full
  disk (`SRC/TEST/saving.py`) was run by hand on Linux; the builds do not run it.
- Every build also looks at the pixels of 36 pictures, at six sizes of the window.
- The finished app was played in its window by a test program that presses keys, clicks New Game, opens the text about the
  app, closes the window and opens the game again; screenshots were looked at. This was done on Linux on a virtual screen,
  on macOS 15, and on Windows Server. The screens on Mac and Windows were small (1024 x 768), so the window was there
  always a little smaller than normal. It was not tried on a high-density screen, with two screens, on Windows 10 or 11,
  or by a person on a real monitor.

## What is trusted

Not proved, but trusted, on all systems: that the letters look right, the glow around high tiles, the colours while
something moves or fades, and how new and merged tiles grow; keyboard and mouse; the clock; the random numbers of the
operating system (the proofs show that every cell and every tile size gets its fair share of the numbers' values, not
that the numbers are random); the line about saving that the window shows above the board, and reading and writing the
file on the disk; the Lean proof checker, the compiler and the operating system. Also trusted: that each statement
says what its plain-English text says.

Also trusted: the colours outside the strips named above and at other sizes than the normal one, the text about the app, the
shape of the mouse pointer, lean-gtk's C code and its drivers, a few lines of C that start the app on a Mac, the way from its picture to the screen, and the part of the
system that shows windows. On Mac and Windows also the step that fits the window to the screen (see above).

## Requirements

- Mac with Apple silicon, macOS 14 or later
- Linux on x86_64 with a desktop (X11, or Wayland with XWayland), such as Ubuntu 22.04 or Debian 12 and later
- Windows 10 (version 1903) or later, x86_64

## Install

Before you install, compare the SHA-256 of the file with the one on this page.

- Mac (Apple silicon): open `Lean2048-macos-arm64.dmg` and drag Lean 2048 to Applications, or unzip
  `Lean2048-macos-arm64.zip` and move Lean 2048 to Applications. The app is signed with an Apple Developer ID and
  notarized by Apple; the first time, macOS asks whether to open an app downloaded from the internet: choose Open.
  `Lean2048-macos-arm64-unsigned.zip` is the same app before signing, the file that VeriLib built twice with the same
  result.
- Linux (Ubuntu, Debian): `sudo apt install ./Lean2048-linux-x86_64.deb`, then start Lean 2048 from the menu or with
  `lean-2048`. Or unpack `Lean2048-linux-x86_64.tar.gz` anywhere and run `Lean2048/bin/lean-2048`.
- Windows: run `Lean2048-Setup.exe` (it installs for you alone and needs no administrator), or unpack
  `Lean2048-windows-x86_64.zip` and run `Lean2048\Lean2048.exe`. These files are not signed, so Windows may say
  "Windows protected your PC": choose "More info", then "Run anyway".

## Your saved game

Lean 2048 keeps your game and your best score in a small text file named game.txt: on Linux in ~/.local/share/lean-2048
(or $XDG_DATA_HOME/lean-2048), on the Mac in ~/Library/Application Support/Lean 2048, on Windows in %APPDATA%\Lean 2048.
The app does not use the network: nothing is sent anywhere. Delete the folder to remove the saved game. A file the app
cannot read is kept next to it as game.bad (or game-2.bad and so on).

## What's new in 1.0.0

The window is now drawn by lean-gtk, a toolkit written in Lean, with eight proved claims of its own. The game, its rules and
your saved game are the same. On Mac and Windows the text about the app (F1) now lies over the board instead of in a window
of its own. On Windows, --help and --version typed into a terminal no longer print there; sent to a file or another program
they still do.

## What's new in 0.1.1

A new game is saved at once. The window says when a game cannot be saved, or when a saved game could not be opened and
was kept as game.bad. --help and --version answer in the terminal, and unknown options are refused. Four claims now say
exactly what is proved.

## What's new in 0.1.0

The first version: the complete game for Mac, Linux and Windows.

## Credit

The original 2048 was created by Gabriele Cirulli (https://github.com/gabrielecirulli/2048, MIT licence). This remake
follows its rules, texts, colours and layout. He is not involved in it, and it is not an official version. The font is
Clear Sans by Intel (Apache License 2.0).

## Pictures

| File | What it shows |
|---|---|
| `icon.png` | the icon, 512 by 512 |
| `1-playing.png` | a game in progress |
| `2-start.png` | a new game |
| `3-win.png` | "You win!" with the buttons "Keep going" and "Try again" |
| `4-game-over.png` | "Game over!" with the button "Try again" |
