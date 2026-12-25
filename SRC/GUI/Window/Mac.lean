/-
The program on macOS, with lean-gtk's AppKit driver. Only apps/Lean2048Mac.lean may import this file: the driver's C
functions are linked into that program alone (macos.sh).
-/
import Window.World
import LeanGtk.Driver.Mac
import LeanGtk.Driver.Fonts

namespace Lean2048.Window

open LeanGtk

/-- The menu "Game" in the menu bar. lean-gtk leaves the menu with the name of the app empty, so About and Quit are here
too. -/
def macMenu : MenuCommands.Table (Option Msg) :=
  MenuCommands.build () [
    { group := "Game", key := "new", title := "New Game", message := some (.input (.key "r" .linux 0)) },
    { group := "Game", key := "about", title := "About Lean 2048", message := some .about },
    { group := "Game", key := "quit", title := "Quit Lean 2048", message := none
      shortcut := some { key := .character 'q', «meta» := true } }]

/-- Show the window until it is closed. -/
def runMac (stopAfter : Option Nat) (statistics : Bool) : IO UInt32 := do
  let fit := fittingIn (← Driver.Mac.room)
  let stats ← Driver.Mac.run (lim := .default) (fitted (← readLook 1) (glows fit) fit (← firstModel))
    { backend := { fonts := ← Driver.startupFonts none, background := rgba cream, applicationName := "Lean 2048" }
      stopAfter := stopAfter.map (· * 1000000000)
      -- With --measure every picture is read back from the window and compared.
      checkFrames := statistics }
    perform (services := { menu := some fun _ => macMenu })
  if statistics then IO.println s!"{repr stats}"
  return stats.code

end Lean2048.Window
