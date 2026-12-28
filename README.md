# Lean 2048

The number puzzle 2048 as an app for your computer, with rules that are mathematically proved.

<p align="center"><img src="docs/playing.png" width="400" alt="A game in progress: numbered tiles on a board of four by four cells"></p>

## How to play

Press an **arrow key** (or W, A, S, D, or H, J, K, L) and all tiles slide that way. Two tiles with the same number that
meet become one tile with their sum: 2 and 2 make 4, 4 and 4 make 8. After every move that changes the board a new tile
appears. Your goal is the **2048** tile.

- **Keep going**: you made 2048 and want to play on for a higher score.
- **Try again**: start over when the game has ended.
- **New Game**: start over at any time.

**R starts a new game at once**, without asking, as in the original. F1 shows the version and the credits (on the Mac: About Lean 2048
in the Lean 2048 menu; the menu bar also has Game > New Game). Keys pressed together with Shift, Control, Alt or Command
do not move the tiles or start a new game.

Your game and your best score are saved after every move. When you open the app again, you continue where you stopped.
After a lost game a new one begins, as in the original. The saved game is a small text file named game.txt:

| System | Folder |
|---|---|
| Linux | `~/.local/share/lean-2048` (or `$XDG_DATA_HOME/lean-2048`) |
| Mac | `~/Library/Application Support/Lean 2048` |
| Windows | `%APPDATA%\Lean 2048` |

Delete the folder to remove the saved game. A file that the app cannot read is kept next to it as game.bad (or game-2.bad and so on). The app does
not use the network: nothing is sent anywhere.

| The start | You win | Game over |
|:---:|:---:|:---:|
| <img src="docs/start.png" width="250" alt="A new game with two tiles"> | <img src="docs/win.png" width="250" alt="The message You win, with the buttons Keep going and Try again"> | <img src="docs/game-over.png" width="250" alt="The message Game over, with the button Try again"> |

## Download

Coming soon on VeriApps, for Mac (Apple silicon), Linux and Windows. There is nothing to download yet.

When the files are out, compare the SHA-256 of the file you downloaded with the one on the app's page, then install it:

- **Mac:** open `Lean2048-macos-arm64.dmg` and drag Lean 2048 to Applications, or unzip `Lean2048-macos-arm64.zip` and
  move Lean 2048 to Applications. The app is signed with an Apple Developer ID and notarized by Apple; the first time,
  macOS asks whether to open an app downloaded from the internet: choose Open. `Lean2048-macos-arm64-unsigned.zip` is
  the same app before signing.
- **Linux:** `sudo apt install ./Lean2048-linux-x86_64.deb`, then start Lean 2048 from the menu or with `lean-2048`;
  remove it with `sudo apt remove lean-2048`. Or unpack `Lean2048-linux-x86_64.tar.gz` anywhere and run
  `Lean2048/bin/lean-2048`.
- **Windows:** run `Lean2048-Setup.exe` (it installs for you alone and needs no administrator; remove it in Settings >
  Apps), or unpack `Lean2048-windows-x86_64.zip` and run `Lean2048\Lean2048.exe`. These files are not signed, so
  Windows may say "Windows protected your PC": choose "More info", then "Run anyway".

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
- **"Game over!" is never wrong and never missing.** It is never in the picture while a move is left, and when no move
  is left it is there after two seconds at the latest, because the message fades in slowly.
- **Your best score is exact.** After every move it is the larger of the old best score and your score, and a new
  game does not clear it.
- **Nothing happens by itself.** Only the keys and buttons of the game change it. Time passing, other keys and clicks
  beside the buttons change nothing.
- **You are never stuck.** Whenever "Game over!" or "You win!" is in the picture, so are the buttons to go on, and
  they work.

**What is not proved:** the proofs are about the rules of the game, what each key and button does, which numbers, texts
and buttons the picture contains and where they are, and what is written into the saved game. They do not cover the
colours, what is drawn on top of what, and how new and merged tiles grow. They also do not cover the parts around the
game: the window (see below for what is proved about it), the keyboard and mouse, the clock, the random numbers, reading and writing the file on the disk, the tools that turn the code into an
app, and your operating system. These parts we test and trust, like in any other app.

**The window.** On all three systems it is drawn by [lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk), a
toolkit that is itself written in Lean. Eight more claims are proved about what lean-gtk paints and what the program asks
for: for example that every pixel it paints is the one the drawing commands for the current game give, and that a strip in
each resting tile has exactly the colour of its number. They are stated for the program as it runs on Linux. On Mac and
Windows the same code makes the picture and reads the keys, but there one more step fits the window to the screen, finds the
place of a click in it and shows the text about the app over the board. No claim covers that step.
Not proved on any system: that the letters look right, the glow, the colours while something moves, lean-gtk's C code, a few lines of C that start the app on a Mac, and
its connection to the desktop, and what the desktop does with the picture. The list is in
[SRC/LEAN/Window/README.md](SRC/LEAN/Window/README.md).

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
| `SRC/LEAN/SPEC/Challenge` | the 40 claims about the game and the eight about the window, each with an explanation in plain English |
| `SRC/LEAN/PROOF` | the proofs about the game |
| `SRC/LEAN/Window` | the window, in Lean on the toolkit lean-gtk, with the proofs about it: see its [README](SRC/LEAN/Window/README.md) |
| `SRC/TEST` | programs that play many games through the app and check every step |
| `SRC/PACKAGE` | the scripts that build the app for each system |

To check all proofs, install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd SRC/LEAN
lake build
python3 ../TOOLS/claims.py check          # the list of claims matches the proofs
python3 ../TOOLS/claims.py axioms lake    # no claim is unproved or assumes more
lake build Window                         # the window and its proofs, with lean-gtk (takes longer)
python3 ../TOOLS/claims.py window lake
```

To build the app, download the source archives named in [veriapps-build.toml](veriapps-build.toml) into one folder with
`python3 SRC/PACKAGE/download.py linux-x86_64 <archives>` (or `macos-arm64`, `windows-x86_64`) and run the script for your
system. It needs no internet, checks every archive and all proofs, plays 20 games through
the finished program and tests saving:

```sh
LEAN_TOOLCHAIN=$(lean --print-prefix) WORK=/tmp/lean2048 bash SRC/PACKAGE/build_linux.sh <archives> <out>
LEAN_TOOLCHAIN=$(lean --print-prefix) bash SRC/PACKAGE/build_macos.sh <archives> <out>
powershell -ExecutionPolicy Bypass -File SRC\PACKAGE\build_windows.ps1 -Deps <archives> -Out <out>
```

Three test programs run the game's own code without its window: `SRC/TEST/play.py` plays more games and checks them with
rules of its own, `SRC/TEST/compare_original.js` plays the same games in the original 2048 and in this app and compares
every step, and `SRC/TEST/saving.py` checks the saved game on the real disk, also with damaged files, two running copies
and, if it is given a small disk of its own, a full disk (the builds do not give it one).

The proofs are only worth something if they notice mistakes. [SRC/LEAN/SPEC/README.md](SRC/LEAN/SPEC/README.md) lists
wrong versions of the game that were tried against them.
