/-
How large the window may be. lean-gtk does not tell a program the size of the screen, so the app asks the X server
itself before the window opens, over a connection of its own, with lean-gtk's own code for the X11 protocol. The answer
only chooses the zoom: the claims hold for every zoom.
-/
import LeanGtk.Driver.Run
import LeanGtk.Backend.X11.Wm

namespace Lean2048.Window

open LeanGtk LeanGtk.Driver LeanGtk.X11 LeanGtk.X11.Wire

/-- The zoom of the window: that of the screen's letters in steps of a quarter, but never less than 1, and smaller if
the window would not fit on the screen. 110 pixels stay free for the title and a panel. -/
def fittingZoom (letters : Rat) (screenHeight : Nat) : Rat :=
  let dense := max 1 ((letters * 4 + 1 / 2).floor / 4 : Rat)
  max (1 / 4) (min dense (((screenHeight : Rat) - 110) / 816))

/-- One answer of the X server. `size` finds its length from its first bytes. -/
private def receive (socket : Posix.Socket) (head : Nat) (size : ByteArray → Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  let mut patience := 100
  repeat
    let missing := (if bytes.size < head then head else size bytes) - bytes.size
    if missing = 0 then break
    if patience = 0 then throw (.userError "the X server does not answer")
    patience := patience - 1
    unless (← socket.poll false (some 100)).readable do continue
    match ← socket.read missing with
    | none => continue
    | some more =>
      if more.isEmpty then throw (.userError "the X server closed the connection")
      patience := 100
      bytes := bytes ++ more
  return bytes

private def send (socket : Posix.Socket) (bytes : ByteArray) : IO Unit := do
  let mut sent := 0
  let mut patience := 100
  while sent < bytes.size do
    if patience = 0 then throw (.userError "the X server does not listen")
    patience := patience - 1
    let ready ← socket.poll true (some 100)
    if ready.writable then sent := sent + (← socket.write bytes sent)

private def number (bytes : ByteArray) (at_ count : Nat) : Nat :=
  (List.range count).foldr (fun i n => n * 256 + (bytes.get! (at_ + i)).toNat) 0

/-- The zoom for the window on the screen of `$DISPLAY`. Nothing if the question fails: lean-gtk then decides, and
reports what is wrong with the connection. -/
def askZoom (authority : Option String) : IO (Option Rat) := do
  try
    let (display, screen) ← checked (Startup.display ((← IO.getEnv "DISPLAY").getD ""))
    let (name, token) ← credentials display authority
    let socket ← Posix.connect display
    try
      send socket (← checked (Setup.request .default name token))
      -- The length of the rest, in units of four bytes, is in the bytes 6 and 7.
      let answer ← receive socket 8 fun head => 8 + 4 * number head 6 2
      let .success info ← checked (Setup.decode .default answer) | return none
      let some shown := info.screens[screen]? | return none
      let some first := info.screens[0]? | return none
      -- The desktop's settings, with the size of letters: RESOURCE_MANAGER (23) of the type STRING (31).
      send socket (← checked ((WindowRequest.getProperty false first.root 23 31 0 65536).encode .default
        (.ofSetup info)))
      let settings ← receive socket 32 fun head => 32 + 4 * number head 4 4
      let letters := match Reply.decode .default .getProperty settings with
        | .ok reply => (Wm.scale .default reply.data).factor
        | .error _ => 1
      return some (fittingZoom letters shown.height.toNat)
    finally socket.close
  catch _ => return none

end Lean2048.Window
