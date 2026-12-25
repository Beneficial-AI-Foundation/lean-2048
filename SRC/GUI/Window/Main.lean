/-
The part of the new window that touches the world: it reads the fonts, opens and saves the game with the functions of
CODE/Main.lean, takes random numbers from the operating system, and hands the program to lean-gtk's X11 driver.
-/
import CODE.Main
import Window.App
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
  let look ← readLook 1
  let first : Model := { app := { game := ← openGame, since := 0 }, now := 0, notice := ← notice.get }
  let stats ← Driver.run (program look first)
    { size := windowSize, background := rgba cream, applicationName := "Lean 2048"
      authority := ← authority
      stopAfter := stopAfter.map (· * 1000000000) } perform
  if statistics then IO.println s!"{repr stats}"
  return stats.code

def usage : String :=
"Lean 2048, the game 2048 with its rules written and proved in Lean 4.

  lean-2048                 open the window
  lean-2048 --headless      play from standard input, for the tests
  lean-2048 --measure N     open the window for N seconds and print how many pictures were drawn

This is a remake, not the official version. The original 2048 was created by Gabriele Cirulli
(https://github.com/gabrielecirulli/2048, MIT licence), who is not involved in this remake.
Font: Clear Sans, (c) 2012 Intel Corporation, Apache License 2.0."

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => run
  | ["--headless"] => headless; return 0
  | ["--measure", n] => run (some (n.toNat?.getD 5)) true
  | ["--help"] => IO.println usage; return 0
  | _ => IO.eprintln usage; return 2

end Lean2048.Window
