/-
The same program for a window whose density lean-gtk learns only when it is open, as on macOS and Windows, and which
may have to be smaller than usual to fit on the screen. Pure. The rules, the picture and what each message does are
those of Window/App, only the text about the app lies over the board: lean-gtk has one window for each program there.
The claims in Challenge.lean are about `program` in Window/App; what is added here is only tested.
-/
import Window.App

namespace Lean2048.Window

open LeanGtk

/-- How much smaller the window must be to fit into this room: 1 if it fits as it is. -/
def fittingIn (room : Size) : Rat :=
  max (1 / 4) (min 1 (min (room.w.toRat / windowSize.w.toRat) (room.h.toRat / windowSize.h.toRat)))

/-- The glow of the tiles for the usual densities of screens. Each is blurred when it is first needed, and once. -/
def glows (fit : Rat) : List (Rat × Thunk Mask) :=
  [1, 5/4, 3/2, 7/4, 2, 9/4, 5/2, 3, 7/2, 4].map fun dense =>
    (dense * fit, Thunk.mk fun _ => glowMask (dense * fit))

/-- The glow for a zoom. For an unusual one it is blurred for every picture, which is right but slow. -/
def glowAt (known : List (Rat × Thunk Mask)) (zoom : Rat) : Mask :=
  match known.find? (·.1 = zoom) with
  | some (_, mask) => mask.get
  | none => glowMask zoom

/-- A length `fit` times as long, in whole pixels. -/
def shorter (fit : Rat) (l : Len) : Len := .ofPx (l.toRat * fit).floor

/-- A length in the smaller window, as one in the usual window. -/
def usual (fit : Rat) (hundredths : Int) : Int := ((hundredths : Rat) / fit).floor

/-- A click in the smaller window, as one in the usual window. -/
def ofPointerAt (fit : Rat) (e : Event) : Msg :=
  match ofPointer e with
  | .input (.click x y) => .input (.click (usual fit x) (usual fit y))
  | msg => msg

/-- The program in a window `fit` times as large. -/
def fitted (look : Look) (known : List (Rat × Thunk Mask)) (fit : Rat) (first : Model) : Program Model Msg Fx Reply :=
  let size : Size := ⟨shorter fit windowSize.w, shorter fit windowSize.h⟩
  { init := (first, [])
    update
    scene := fun m =>
      { title := "Lean 2048", options := fixed size
        content := sheet size "2048"
          (fun p => hand m (usual fit (hundredths p.x)) (usual fit (hundredths p.y))) fun factor =>
            let zoom := factor * fit
            paint { look with glow := glowAt known zoom } zoom (m.shapes ++ if m.about then aboutOverBoard else []) }
    subscriptions := fun m =>
      [.rawKeys ofKey, .activated fun e _ => ofPointerAt fit e] ++
        if m.app.moving m.now then [.frames fun f => .time (f.time / 1000000)] else []
    onEffect := fun _ r => some (.reply r) }

end Lean2048.Window
