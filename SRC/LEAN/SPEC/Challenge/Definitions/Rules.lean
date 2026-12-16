/-
The words the claims are written with.

Nothing here runs in the app. The rule for one line is written a second time, as simply as
possible, so that the claims can compare the app's code with it. `Reachable` says which states a
player can get to.
-/
import Challenge.Definitions.App

namespace Lean2048

/-- Four rows of four cells. -/
def IsFourByFour (b : Board) : Prop := b.length = 4 ∧ ∀ row ∈ b, row.length = 4

/-! ### The rule for one line

`line` lists the four cells of a row or a column, starting at the side the player moves to. -/

/-- Equal neighbours merge, starting at the side of the move. A merged tile does not merge again:
the rule goes on with the tiles after the pair. -/
def mergeRule : List Nat → List Nat
  | a :: b :: rest => if a = b then (a + b) :: mergeRule rest else a :: mergeRule (b :: rest)
  | rest => rest

/-- The tiles made by merging, by the same rule. -/
def mergedTiles : List Nat → List Nat
  | a :: b :: rest => if a = b then (a + b) :: mergedTiles rest else mergedTiles (b :: rest)
  | _ => []

/-- The tiles of a line, without the empty cells. -/
def tilesOf (line : List Nat) : List Nat := line.filter (· ≠ 0)

/-- The rule of 2048 for one line: take the tiles, merge equal neighbours, fill up with empty
cells. -/
def lineRule (line : List Nat) : List Nat :=
  let merged := mergeRule (tilesOf line)
  merged ++ List.replicate (4 - merged.length) 0

/-- The four cells of line `i` of the board, starting at the side the player moves to: for a move
to the left, line `i` is row `i` from left to right; for a move up, it is column `i` from top to
bottom; and so on. -/
def lineOf (d : Dir) (b : Board) (i : Nat) : List Nat :=
  match d with
  | .left => [cellAt b (i, 0), cellAt b (i, 1), cellAt b (i, 2), cellAt b (i, 3)]
  | .right => [cellAt b (i, 3), cellAt b (i, 2), cellAt b (i, 1), cellAt b (i, 0)]
  | .up => [cellAt b (0, i), cellAt b (1, i), cellAt b (2, i), cellAt b (3, i)]
  | .down => [cellAt b (3, i), cellAt b (2, i), cellAt b (1, i), cellAt b (0, i)]

/-- All tiles made by merging when the board slides in direction `d`. -/
def mergedOnBoard (d : Dir) (b : Board) : List Nat :=
  [0, 1, 2, 3].flatMap fun i => mergedTiles (tilesOf (lineOf d b i))

/-- The board after sliding in direction `d` by the rule: each of its four lines is what the rule
makes of the line before. (The new tile comes after that.) -/
def Slid (d : Dir) (b slid : Board) : Prop :=
  IsFourByFour slid ∧ ∀ i, i < 4 → lineOf d slid i = lineRule (lineOf d b i)

/-- A move in direction `d` would change the board: the rule changes at least one line. -/
def CanMove (b : Board) (d : Dir) : Prop := ∃ i, i < 4 ∧ lineRule (lineOf d b i) ≠ lineOf d b i

/-! ### The board -/

/-- The number is a power of two, from 2 up. -/
def IsPowerOfTwo (v : Nat) : Prop := ∃ k, 1 ≤ k ∧ v = 2 ^ k

/-- The sum of all tiles. -/
def tileSum (b : Board) : Nat := (b.map List.sum).sum

/-- The cell is on the board. -/
def OnBoard (cell : Nat × Nat) : Prop := cell.1 < 4 ∧ cell.2 < 4

/-- The empty cells of the board, counted. -/
def emptyCount (b : Board) : Nat := (allCells.filter fun cell => cellAt b cell == 0).length

/-- `b'` is `b` with exactly one more tile: one cell that was empty has the number `v`, every other
cell is the same. -/
def OneNewTile (b b' : Board) (v : Nat) : Prop :=
  ∃ cell, OnBoard cell ∧ cellAt b cell = 0 ∧ cellAt b' cell = v ∧
    ∀ other, OnBoard other → other ≠ cell → cellAt b' other = cellAt b other

/-! ### The states a player can get to -/

/-- `s` can be reached: start the app with any text in the saved file, then do any actions, with
any random numbers. -/
inductive Reachable : State → Prop where
  | start (saved : String) (r : Rolls) : Reachable (start saved r)
  | step (s : State) (a : Action) (r : Rolls) : Reachable s → Reachable (step s a r)

/-- The game accepts moves: it is not over, and "You win!" is not waiting for an answer. -/
def Playing (s : State) : Prop := s.over = false ∧ s.won = false

/-- Several moves one after the other, each with its random numbers. -/
def moves (s : State) (ms : List (Dir × Rolls)) : State :=
  ms.foldl (fun s m => step s (.move m.1) m.2) s

/-- The app after a list of reports from the window, each with its time and random numbers. -/
def App.run (a : App) (reports : List (Input × Nat × Rolls)) : App :=
  reports.foldl (fun a m => a.handle m.1 m.2.1 m.2.2) a

/-! ### What can be read on the screen -/

/-- The text of the pieces, put together. -/
def wholeText (pieces : List (Bool × String)) : String := String.join (pieces.map (·.2))

/-- All texts a layer shows. -/
def textsOf (layer : Layer) : List Shape → List String
  | [] => []
  | .text l _ _ _ _ _ pieces :: rest =>
    if l = layer then wholeText pieces :: textsOf layer rest else textsOf layer rest
  | _ :: rest => textsOf layer rest

/-- The point lies in the square of a cell. The first cell begins 55 pixels from the left and 217 pixels
from the top of the window, a square is 107 pixels wide and high, and the next one begins 121 pixels
further right or further down. (Lengths are in hundredths of a pixel.) -/
def InCell (cell : Nat × Nat) (x y : Int) : Bool :=
  decide (5500 + 12100 * (cell.2 : Int) ≤ x ∧ x < 5500 + 12100 * (cell.2 : Int) + 10700 ∧
    21700 + 12100 * (cell.1 : Int) ≤ y ∧ y < 21700 + 12100 * (cell.1 : Int) + 10700)

/-- The middle of a cell's square. -/
def middleOf (cell : Nat × Nat) : Int × Int :=
  (5500 + 12100 * (cell.2 : Int) + 5350, 21700 + 12100 * (cell.1 : Int) + 5350)

/-- The point is on the way from one cell to another: not further left, right, up or down than both. -/
def OnTheWay (start stop : Nat × Nat) (x y : Int) : Prop :=
  min (middleOf start).1 (middleOf stop).1 ≤ x ∧ x ≤ max (middleOf start).1 (middleOf stop).1 ∧
  min (middleOf start).2 (middleOf stop).2 ≤ y ∧ y ≤ max (middleOf start).2 (middleOf stop).2

/-- The numbers on tiles that stand in the square of a cell (their middle is there). -/
def numbersIn (cell : Nat × Nat) : List Shape → List String
  | [] => []
  | .text .tile x y _ .middle _ pieces :: rest =>
    if InCell cell x y then wholeText pieces :: numbersIn cell rest else numbersIn cell rest
  | _ :: rest => numbersIn cell rest

end Lean2048
