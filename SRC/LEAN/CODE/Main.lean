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

/-- The text of the saved game; empty if there is none or it cannot be read. -/
def readSaved : IO String := do
  try IO.FS.readFile ((← dataFolder) / "game.txt") catch _ => return ""

/-- Write the saved game to a new file and then put it in the place of the old one. -/
def writeSaved (s : State) : IO Unit := do
  try
    let folder ← dataFolder
    IO.FS.createDirAll folder
    IO.FS.writeFile (folder / "game.new") (save s)
    IO.FS.rename (folder / "game.new") (folder / "game.txt")
  catch e => IO.eprintln s!"Lean 2048: the game could not be saved: {e}"

/-- Random numbers from the operating system. -/
def readRolls : IO Rolls := do
  let bytes ← IO.getRandomBytes 32
  let number := fun (i : Nat) =>
    (bytes.extract (8 * i) (8 * i + 8)).foldl (fun n byte => n * 256 + byte.toNat) 0
  return { first := ⟨number 0, number 1⟩, second := ⟨number 2, number 3⟩ }

/-- The running app; empty until the window is ready. -/
initialize running : IO.Ref (Option App) ← IO.mkRef none

/-- The commands that show the app, and a request to ask again while something still moves. -/
def show_ (a : App) (now : Nat) : String :=
  commands (a.screen now) ++ (if a.moving now then "\nlater" else "")

/-- The window is ready: open the saved game or begin a new one. -/
@[export lean2048_start]
def startApp : IO String := do
  let game := start (← readSaved) (← readRolls)
  writeSaved game
  let now ← IO.monoMsNow
  let a : App := { game := game, since := now }
  running.set (some a)
  return show_ a now

/-- A report of the window: `key <name> <modifiers>`, `click <x> <y>` or `tick`. -/
def parseInput (report : String) : Option Input :=
  match report.splitOn " " with
  | ["key", name, modifiers] => modifiers.toNat?.map (.key name)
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
    return show_ b now
  | _, _ => return ""

/-! ### Without a window

`--headless` runs the same functions on a script from standard input, for the tests
(SRC/TEST/play.py). The first line is the text of a saved game. Then one line per event:
`key <name> <modifiers> <now> <cell> <kind> <cell> <kind>`, `click <x> <y> <now> …` and
`draw <now>`; `roll` prints random numbers of the app. -/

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
  let lines := (← input.readToEnd).splitOn "\n"
  let mut a : App := { game := start (lines.headD "") ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, since := 0 }
  output.putStrLn (describe a)
  for line in lines.drop 1 do
    match line.splitOn " " with
    | ["draw", now] => output.putStrLn (commands (a.screen (now.toNat?.getD 0)) ++ "\nend")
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
