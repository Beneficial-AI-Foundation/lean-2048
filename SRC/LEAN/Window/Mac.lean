/-
The program on macOS, with lean-gtk's AppKit driver. Only apps/Lean2048Mac.lean may import this file: the driver's C
functions are linked into that program alone (../../PACKAGE/package.py).
-/
import Window.World
import LeanGtk.Driver.Mac
import LeanGtk.Driver.Fonts

namespace Lean2048.Window

open LeanGtk

/-- The menu "Game" in the menu bar. The menu with the name of the app, with About, Hide and Quit, comes from lean-gtk. -/
def macMenu : MenuCommands.Table Msg :=
  MenuCommands.build () [
    { group := "Game", key := "new", title := "New Game", message := .input (.key "r" .linux 0) }]

/-- Show the window until it is closed. -/
def runMac (stopAfter : Option Nat) (statistics : Bool) : IO UInt32 := do
  let fit := fittingIn (← Driver.Mac.room)
  let stats ← Driver.Mac.run (lim := .default) (fitted (← readLook 1) (glows fit) fit (← firstModel))
    { backend := { fonts := ← Driver.startupFonts none, background := rgba cream, applicationName := "Lean 2048" }
      stopAfter := stopAfter.map (· * 1000000000)
      -- With --measure every picture is read back from the window and compared.
      checkFrames := statistics }
    perform (services := { menu := some fun _ => macMenu, about := some .about })
  if statistics then IO.println s!"{repr stats}"
  return stats.code

end Lean2048.Window
