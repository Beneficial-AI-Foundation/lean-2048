# Lean 2048

The number puzzle 2048 as an app for your computer, with rules that are mathematically proved.

<p align="center"><img src="docs/playing.png" width="400" alt="A game in progress: numbered tiles on a board of four by four cells"></p>

## How to play

Press an **arrow key** (or W, A, S, D) and all tiles slide that way. Two tiles with the same number that meet
become one tile with their sum: 2 and 2 make 4, 4 and 4 make 8. After every move a new tile appears. Your goal is
the **2048** tile.

- **Keep going**: you made 2048 and want to play on for a higher score.
- **Try again**: start over when the game has ended.
- **New Game**: start over at any time.

Your game and your best score are saved. When you open the app again, you continue where you stopped.

| The start | You win | Game over |
|:---:|:---:|:---:|
| <img src="docs/start.png" width="250" alt="A new game with two tiles"> | <img src="docs/win.png" width="250" alt="The message You win, with the buttons Keep going and Try again"> | <img src="docs/game-over.png" width="250" alt="The message Game over, with the button Try again"> |

## Download

Coming soon on VeriApps, for Mac (Apple silicon), Linux and Windows. There is nothing to download yet.

## What is special: the rules of this game are proved

Most programs are only tested: someone tries many cases and hopes that the others work too. Here, the rules are also
proved, like a theorem in mathematics. A computer checked the proofs, and they cover every game that can be
played, not only the ones somebody tried. For example:

- **No tile vanishes or appears out of nowhere.** Sliding and merging keep the sum of all tiles. The only addition
  is the one new tile after a move.
- **A tile merges at most once per move.** A row of 2, 2, 2, 2 becomes 4, 4 and never 8.
- **A new tile never lands on another tile.** It always appears in an empty cell, and only after a move that changed
  the board or at the start of a game.
- **The score is right.** Each move adds exactly the sum of the tiles it made by merging.
- **"Game over!" is never too early and never missing.** The game shows it exactly when no move is left; the
  message takes up to two seconds to fade in.
- **Your best score never falls**, even when you start a new game.

**What is not proved:** the proofs are about the rules of the game and about what the game decides to draw. They do
not cover the parts around it: the window that puts the picture on your screen, the keyboard and mouse, the clock,
the random numbers, writing your saved game and best score to the disk, the tools that turn the code into an app,
and your operating system. These parts we test and trust, like in any other app.

## Credits

This is a remake. The original [2048](https://github.com/gabrielecirulli/2048) was made by Gabriele Cirulli and is
published under the MIT licence. He is not involved in this app, and it is not an official version. The rules, texts,
colours and layout follow his game, and his copyright notice is in [LICENSE](LICENSE).

The font is Clear Sans by Intel, under the [Apache License 2.0](assets/fonts/LICENSE-ClearSans.txt). This app is
published under the [MIT licence](LICENSE) too.

## For developers

The complete game logic is written in [Lean 4](https://lean-lang.org). The program runs the same functions that the
proofs are about.

| Folder | What is in it |
|---|---|
| `SRC/LEAN/CODE` | the game: rules, picture, keys and buttons |
| `SRC/LEAN/SPEC/Rules.lean` | the rules of 2048 written down separately, to compare the game with |
| `SRC/LEAN/SPEC/Challenge` | the 26 claims, each with an explanation in plain English |
| `SRC/LEAN/PROOF` | the proofs |
| `SRC/NATIVE` | the window, in C and Tcl/Tk, the same for all three systems |
| `SRC/TEST` | programs that play many games through the app and check every step |

To build the game logic and check all proofs, install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd SRC/LEAN
lake build
python3 ../TOOLS/claims.py check          # the list of claims matches the proofs
python3 ../TOOLS/claims.py axioms lake    # no claim is left unproved or rests on an extra assumption
```

The window has run on Linux so far. The scripts that make the app for each system are not in this repository yet.
