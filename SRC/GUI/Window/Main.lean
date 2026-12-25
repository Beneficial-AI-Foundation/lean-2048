/-
The part of the new window that touches the world: it reads the fonts, opens and saves the game with the functions of
CODE/Main.lean, takes random numbers from the operating system, and hands the program to lean-gtk's X11 driver.
-/
import CODE.Main
import Window.App
import Window.Screen
import LeanGtk.Driver.Run

namespace Lean2048.Window

open LeanGtk

/-- The folder with Clear Sans: `LEAN2048_FONTS`, or `fonts` next to the program, or this repository's. -/
def fontFolder : IO System.FilePath := do
  if let some folder ← IO.getEnv "LEAN2048_FONTS" then return folder
  let here := (← IO.appPath).parent.getD "."
  for folder in [here / "fonts", here / ".." / "share" / "lean-2048" / "fonts",
      here / ".." / ".." / ".." / ".." / ".." / "assets" / "fonts"] do
    if ← (folder / "ClearSans-Bold.ttf").pathExists then return folder
  return here / "fonts"

/-- One face of Clear Sans, or Inter from lean-gtk if the file is missing or damaged. -/
def readFace (folder : System.FilePath) (name : String) (other : Driver.FontAsset) : IO (Fallback .default) := do
  let bytes ← try IO.FS.readBinFile (folder / name) catch _ => pure .empty
  match Face.parse .default bytes with
  | .ok face => return ⟨face, #[]⟩
  | .error _ =>
    let _ ← (IO.eprintln s!"Lean 2048: cannot use the font {folder / name}").toBaseIO
    match Face.parse .default (Driver.FontAsset.bytes other) with
    | .ok face => return ⟨face, #[]⟩
    | .error e => throw (.userError s!"no font: {repr e}")

def readLook (zoom : Rat) : IO Look := do
  let folder ← fontFolder
  return { normal := ← readFace folder "ClearSans-Regular.ttf" .interRegular
           bold := ← readFace folder "ClearSans-Bold.ttf" .interBold
           glow := glowMask zoom }

/-- Do what the app asks for. -/
def perform : Fx → IO (Option Reply)
  | .roll input => return some (.rolled input (← readRolls))
  | .save game => do
    writeSaved game
    return some (.saved (← notice.get))

/-- lean-gtk stops when neither `$XAUTHORITY` nor `~/.Xauthority` names a file; a display without a password has none.
An empty name connects without a password, as other programs do. -/
def authority : IO (Option String) := do
  if (← IO.getEnv "XAUTHORITY").isSome then return none
  let file := (System.FilePath.mk ((← IO.getEnv "HOME").getD ".")) / ".Xauthority"
  return if ← file.pathExists then none else some ""

/-- Open the saved game, or begin a new one, and show the window until it is closed. -/
def run (stopAfter : Option Nat := none) (statistics : Bool := false) : IO UInt32 := do
  let authority ← authority
  let zoom ← askZoom authority
  let look ← readLook (zoom.getD 1)
  let first : Model := { app := { game := ← openGame, since := 0 }, now := 0, notice := ← notice.get }
  let stats ← Driver.run (program look first)
    { size := windowSize, background := rgba cream, applicationName := "Lean 2048"
      authority
      scale := zoom.bind Scale.ofRat?
      stopAfter := stopAfter.map (· * 1000000000) } perform
  if statistics then IO.println s!"{repr stats}"
  return stats.code

def usage : String :=
s!"Lean 2048 {version}: the number puzzle 2048, with rules that are proved in Lean 4.

Usage: lean-2048 [--help | -h | --version]

Without an option the game opens in a window. Arrow keys, W A S D or H J K L move the tiles,
R starts a new game at once, F1 shows the version. The game is saved
after every move.

  --help      show this text
  --version   show the version
  --headless  play a script from standard input, without a window (for SRC/TEST)"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => run
  | ["--headless"] => headless; return 0
  | ["--help"] | ["-h"] => IO.println usage; return 0
  | ["--version"] => IO.println s!"Lean 2048 {version}"; return 0
  -- Not in the help, for tests: the window for some seconds, then how many pictures were drawn.
  | ["--measure", n] => run (some (n.toNat?.getD 5)) true
  | [option] => IO.eprintln s!"Lean 2048: unknown option \"{option}\"\n\n{usage}"; return 2
  | _ => IO.eprintln s!"Lean 2048: give at most one option\n\n{usage}"; return 2

end Lean2048.Window
