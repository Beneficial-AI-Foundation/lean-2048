# Lean 2048: texts for the app page

**Name:** Lean 2048
**Version:** 0.1.0
**Category:** Games
**Licence:** MIT
**Source:** https://github.com/avrevic/lean-2048

## Tagline

The number puzzle 2048, with rules that are mathematically proved.

## Short description

Slide the tiles, join equal numbers and try to reach 2048. Lean 2048 is a remake of the well-known puzzle for your
computer. It works without the internet, has no ads and continues your game where you stopped. Its rules are not only tested:
they are written in the language Lean 4 and proved for every game that can be played.

## What is proved

A computer has checked a mathematical proof of each of these, for every game and all random numbers:

- The tiles slide and merge by the rule of 2048. A tile merges at most once per move, and no tile gets lost.
- After a move that changed the board, exactly one new tile appears, a 2 or a 4, in an empty cell. A move that changes
  nothing adds nothing.
- The score grows by exactly the sum of the tiles made by merging. The best score is always exact.
- "Game over!" is shown exactly when no move is left, and "You win!" exactly when a move makes the first 2048 tile and
  another move is still possible. Both messages take up to two seconds to fade in; neither is ever shown wrongly.
- The picture that the game decides on shows exactly the tiles of the board, the score and the best score.
- Each key and button does what it says. Other keys, clicks beside the buttons and time passing change nothing.
- The saved text holds everything: tiles, score and best score come back when it is opened. A lost game is not opened
  again; a new one begins with the same best score.

All 40 claims, in plain English next to the exact statement, are in the source code in `SRC/LEAN/SPEC/Challenge`.

## What is tested

- Thousands of moves are played through the game's code in the finished program, without the window, while a second,
  independent set of rules checks every step. This is part of every build.
- The same random games are played in the original 2048 and in this app, and every step is compared. They include
  winning, "Keep going" and losing.
- Saving is tested on the real disk: damaged files, two running copies and a full disk.
- On Linux and Windows the finished app is played in its window with key presses and clicks, and its pictures are compared
  with the original. On the Mac, playing and saving are tested without the window.

## What is trusted

Not proved, as in any other app: the colours and what is drawn on top of what, turning the picture into drawing commands and reading what the window reports, the
window itself (made with Tcl/Tk), keyboard and mouse, the clock, the random numbers of the operating system, reading and
writing the file on the disk, the compiler and the operating system.

## Requirements

- Mac with Apple silicon, macOS 14 or later
- Linux on x86_64 with a desktop (X11, or Wayland with XWayland), such as Ubuntu 22.04 or Debian 12 and later
- Windows 10 (version 1903) or later, x86_64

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
