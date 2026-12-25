/-
The program on Linux and Windows. It hands the app to lean-gtk's X11 driver, or on Windows to its Win32 driver.
-/
import Window.World
import Window.Screen
import LeanGtk.Driver.Run

namespace Lean2048.Window

open LeanGtk

/-- lean-gtk stops when neither `$XAUTHORITY` nor `~/.Xauthority` names a file; a display without a password has none.
An empty name connects without a password, as other programs do. -/
def authority : IO (Option String) := do
  if (← IO.getEnv "XAUTHORITY").isSome then return none
  let file := (System.FilePath.mk ((← IO.getEnv "HOME").getD ".")) / ".Xauthority"
  return if ← file.pathExists then none else some ""

/-- Show the window on an X11 display until it is closed. -/
def runX11 (stopAfter : Option Nat) (statistics : Bool) : IO UInt32 := do
  let authority ← authority
  let zoom ← askZoom authority
  let look ← readLook (zoom.getD 1)
  let stats ← Driver.run (program look (← firstModel))
    { size := windowSize, background := rgba cream, applicationName := "Lean 2048"
      authority
      scale := zoom.bind Scale.ofRat?
      stopAfter := stopAfter.map (· * 1000000000) } perform
  if statistics then IO.println s!"{repr stats}"
  return stats.code

/-- Show the window on Windows until it is closed. The monitor decides how dense the picture is. -/
def runWindows (stopAfter : Option Nat) (statistics : Bool) : IO UInt32 := do
  let fit := fittingIn (← Driver.Win.room)
  let stats ← Driver.run (fitted (← readLook 1) (glows fit) fit (← firstModel))
    { background := rgba cream, applicationName := "Lean 2048"
      stopAfter := stopAfter.map (· * 1000000000) } perform
  if statistics then IO.println s!"{repr stats}"
  return stats.code

def main : List String → IO UInt32 :=
  mainWith (if System.Platform.isWindows then runWindows else runX11)

end Lean2048.Window
