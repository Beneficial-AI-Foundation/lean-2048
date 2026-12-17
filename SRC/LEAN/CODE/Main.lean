/-
The part of the app that touches the world: it reads the clock, the random numbers and the saved
game, and calls the pure functions of CODE/App.lean. SRC/NATIVE/window.c starts it and shows its
answers in a window.
-/
import CODE.App

namespace Lean2048

/-- The folder for the saved game. `LEAN2048_DATA` can name another one (used by the tests). -/
def dataFolder : IO System.FilePath := do
  if let some folder ← IO.getEnv "LEAN2048_DATA" then return folder
  if System.Platform.isWindows then
    return ((← IO.getEnv "APPDATA").getD ".") / "Lean 2048"
  let home := (← IO.getEnv "HOME").getD "."
  if System.Platform.isOSX then
    return home / "Library" / "Application Support" / "Lean 2048"
  match ← IO.getEnv "XDG_DATA_HOME" with
  | some folder => if folder.isEmpty then return home / ".local" / "share" / "lean-2048"
                   else return folder / "lean-2048"
  | none => return home / ".local" / "share" / "lean-2048"

/-- Random numbers from the operating system. -/
def readRolls : IO Rolls := do
  let bytes ← IO.getRandomBytes 32
  let number := fun (i : Nat) =>
    (bytes.extract (8 * i) (8 * i + 8)).foldl (fun n byte => n * 256 + byte.toNat) 0
  return { first := ⟨number 0, number 1⟩, second := ⟨number 2, number 3⟩ }

/-- At most this many bytes of the saved file are read. A saved game is about 50 bytes long, so a longer file is damaged;
reading only its beginning keeps a huge file from stopping the app, and a best score at its beginning still counts. (A
file whose first 4096 bytes are a saved game followed by spaces is opened as that game.) -/
def readLimit : Nat := 4096

/-- The text in the bytes of the saved file. If they are not valid UTF-8, every byte from 128 up becomes "?", so that the
readable rest, and with it the best score, is kept. (The app itself writes only digits and spaces.) -/
def textOf (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some text => text
  | none => String.ofList (bytes.toList.map fun b => if b < 128 then Char.ofNat b.toNat else '?')

/-- The text of the saved game; empty if there is none, and "?" if the file cannot be read in `tries` tries, 0.2 seconds
apart. (When the app starts, a file that another program holds open for a moment is tried again a few times.) -/
def readSaved (tries : Nat := 1) : IO String := do
  let file := (← dataFolder) / "game.txt"
  if !(← file.pathExists) then return ""
  let mut failed := 0
  repeat
    try
      return textOf (← IO.FS.withFile file .read fun handle => handle.read readLimit.toUSize)
    catch _ =>
      failed := failed + 1
      if failed ≥ tries then return "?"
      IO.sleep 200
  return "?"

/-- What the window shows above the board when something is wrong with the saved game; none if all is well. -/
initialize notice : IO.Ref (Option String) ← IO.mkRef none

/-- A name for a file that is kept, which does not replace one that was kept before: game.bad, game-2.bad, game-3.bad and
so on. -/
def keptName (folder : System.FilePath) : IO String := do
  for k in List.range 1000 do
    let name := if k = 0 then "game.bad" else s!"game-{k + 1}.bad"
    if !(← (folder / name).pathExists) then return name
  return "game.bad"

/-- Write all of the text to a new file and hand it to the operating system; if that fails, remove the file. This does
not wait until the operating system has put the file on the disk. -/
def writeNew (file : System.FilePath) (text : String) : IO Unit := do
  try
    IO.FS.withFile file .write fun handle => do
      handle.putStr text
      handle.flush
  catch e =>
    if ← file.pathExists then IO.FS.removeFile file
    throw e

/-- Put the new text in place of the old file: first into a file of its own, which takes the place of the old one only
when all of it is written. A file that the app cannot read is kept, under the name this returns. -/
def replaceSaved (folder new : System.FilePath) (old : String) (s : State) (keep : Bool := false) :
    IO (Option String) := do
  try
    writeNew new (saveOver old s)
    let mut kept := none
    if worthKeeping old || (keep && !old.isEmpty) then
      let name ← keptName folder
      IO.FS.rename (folder / "game.txt") (folder / name)
      kept := some name
    IO.FS.rename new (folder / "game.txt")
    return kept
  catch e =>
    -- Leave no file of our own behind, unless it is now the only copy of the game.
    if (← new.pathExists) && (← (folder / "game.txt").pathExists) then
      let _ ← (IO.FS.removeFile new).toBaseIO
    throw e

/-- The saved file could not be read when the app started, and saving the new game over it failed too (on Windows:
another program held it). The next save keeps the file, as game.bad, even if it can be read by then. -/
initialize keepNext : IO.Ref Bool ← IO.mkRef false

/-- Save the game, so that a full disk cannot destroy the old one (see `replaceSaved`). A file that the app cannot
read is kept as game.bad (or game-2.bad and so on, if that name is taken). The window says when a file was kept and
when the game cannot be saved. `known` is the old text if it was just read. -/
def writeSaved (s : State) (known : Option String := none) : IO Unit := do
  try
    let folder ← dataFolder
    IO.FS.createDirAll folder
    let old ← match known with
      | some text => pure text
      | none => readSaved
    let kept ← replaceSaved folder (folder / s!"game-{← IO.Process.getPID}.new") old s (← keepNext.get)
    keepNext.set false
    notice.set (kept.map fun name => s!"The saved game could not be opened. It was kept as {name}.")
  catch e =>
    notice.set (some "This game cannot be saved at the moment: its moves are not kept.")
    -- On Windows a program started without a console has no error output, and writing to it fails.
    let _ ← (IO.eprintln s!"Lean 2048: the game could not be saved: {e}").toBaseIO

/-- Open the saved game, or begin a new one. A game that did not come from the file is saved at once, so that it comes
back when the app is opened the next time; it is saved over the very text that was read, so that a file that could not
be read is kept, not replaced. Opening a saved game writes nothing. -/
def openGame : IO State := do
  let saved ← readSaved (tries := if System.Platform.isWindows then 5 else 1)
  let game := start saved (← readRolls)
  if saved == "?" then keepNext.set true
  if savedGame saved != some game then writeSaved game saved
  return game

/-- The running app; empty until the window is ready. -/
initialize running : IO.Ref (Option App) ← IO.mkRef none

/-- The commands that show the app, the line about the saved game if there is one, and a request to ask again while
something still moves. -/
def show_ (a : App) (now : Nat) : IO String := do
  let line := match ← notice.get with
    | some text => "\ntext notice 4000 18100 1300 w #a33a2e normal {" ++ text ++ "}"
    | none => ""
  return commands (a.screen now) ++ line ++ (if a.moving now then "\nlater" else "")

/-- The window is ready: open the saved game or begin a new one. -/
@[export lean2048_start]
def startApp : IO String := do
  let game ← openGame
  let now ← IO.monoMsNow
  let a : App := { game := game, since := now }
  running.set (some a)
  show_ a now

/-- The system this program was built for. -/
def desktop : Desktop :=
  if System.Platform.isWindows then .windows else if System.Platform.isOSX then .mac else .linux

/-- A report of the window: `key <name> <Tk's number for the keys held with it>`, `click <x> <y>` or
`tick`. -/
def parseInput (report : String) : Option Input :=
  match report.splitOn " " with
  | ["key", name, state] => do return .key name desktop (← state.toNat?)
  | ["click", x, y] => do return .click (← x.toInt?) (← y.toInt?)
  | ["tick"] => some .tick
  | _ => none

/-- Answer one report of the window with the commands that draw the new picture. -/
@[export lean2048_report]
def report (text : String) : IO String := do
  match ← running.get, parseInput text with
  | some a, some input =>
    let now ← IO.monoMsNow
    let b := a.handle input now (← readRolls)
    running.set (some b)
    if b.game ≠ a.game then writeSaved b.game
    show_ b now
  | _, _ => return ""

/-! ### Without a window

`--headless` runs the same functions on a script from standard input, for the tests
(SRC/TEST/play.py). The first line is the text of a saved game. Then one line per event:
`key <name> <state> <now> <cell> <kind> <cell> <kind>`, `click <x> <y> <now> …` and
`draw <now>`; `roll` prints random numbers of the app. For SRC/TEST/saving.py, `open` opens the saved game
from the disk and `write` saves it, with the same two functions as the app with its window, and `notice` prints the
line the window would show about the saved game. -/

def describe (a : App) : String :=
  let pair := fun (p : Nat × Nat) => s!"{p.1},{p.2}"
  let e := a.game.effects
  s!"{save a.game}|{if a.game.over then 1 else 0} {if a.game.won then 1 else 0}|{e.points}|" ++
  ";".intercalate (e.glides.map fun g => s!"{g.value}:{pair g.start}:{pair g.stop}") ++ "|" ++
  ";".intercalate (e.born.map pair)

@[export lean2048_headless]
def headless : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let next := do return (← input.getLine)
  let mut a : App := { game := start (← next) ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, since := 0 }
  output.putStrLn (describe a)
  output.flush
  repeat
    let line ← next
    if line.isEmpty then break
    match line.trimAsciiEnd.toString.splitOn " " with
    | ["draw", now] => output.putStrLn (commands (a.screen (now.toNat?.getD 0)) ++ "\nend")
    | ["open"] =>
      a := { game := ← openGame, since := 0 }
      output.putStrLn (describe a)
    | ["notice"] => output.putStrLn ((← notice.get).getD "")
    | ["write"] => writeSaved a.game
    | ["roll"] =>
      let r ← readRolls
      output.putStrLn s!"{r.first.cell} {r.first.kind} {r.second.cell} {r.second.kind}"
    | [kind, x, y, now, c₁, k₁, c₂, k₂] =>
      let n := fun (s : String) => s.toNat?.getD 0
      if let some input := parseInput s!"{kind} {x} {y}" then
        a := a.handle input (n now) ⟨⟨n c₁, n k₁⟩, ⟨n c₂, n k₂⟩⟩
        output.putStrLn (describe a)
    | _ => pure ()
    output.flush

end Lean2048
