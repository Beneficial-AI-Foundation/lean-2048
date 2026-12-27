/-
The program on Linux and Windows. It hands the app to lean-gtk's X11 driver, or on Windows to its Win32 driver.
-/
import Window.World
import Window.Screen
import LeanGtk.Driver.Run
import LeanGtk.Graphics.Png.Decode

namespace Lean2048.Window

open LeanGtk

/-- The icon of the window, from the installed package or this repository. Without it the desktop shows its own. -/
def icon : IO (Array Image) := do
  let here := (← IO.appPath).parent.getD "."
  for file in [here / ".." / "share" / "icons" / "hicolor" / "512x512" / "apps" / "lean-2048.png",
      here / ".." / ".." / ".." / ".." / ".." / "assets" / "icon" / "lean-2048.png"] do
    try
      if let .ok image := Png.decode .default (← IO.FS.readBinFile file) then return #[image]
    catch _ => pure ()
  return #[]

/-- Show the window on an X11 display until it is closed. -/
def runX11 (stopAfter : Option Nat) (statistics : Bool) : IO UInt32 := do
  let zoom ← askZoom
  let look ← readLook (zoom.getD 1)
  let stats ← Driver.run (program look (← firstModel))
    { size := windowSize, background := rgba cream, applicationName := "Lean 2048"
      windowClass := "Lean2048", icons := ← icon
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
