/-
The rules of 2048: the whole game as one state type and one step function.

This file has no input, output, clock or random numbers. `step` takes the player's action and
the random numbers as arguments and returns the next state. The app runs these very functions
(see CODE/App.lean and CODE/Main.lean); the claims in SPEC and PROOF are about them.

The rules are those of the original 2048 by Gabriele Cirulli, https://github.com/gabrielecirulli/2048
(MIT licence, see LICENSE).
-/
namespace Lean2048

/-- Four rows, from top to bottom. Each row lists its four cells from left to right. `0` is an
empty cell; any other number is a tile. -/
abbrev Board := List (List Nat)

/-- The four directions a player can move in. -/
inductive Dir where
  | up | right | down | left
deriving DecidableEq, Repr

/-- Random numbers for one new tile: `cell` selects an empty cell and `kind` selects 2 or 4. -/
structure Roll where
  cell : Nat
  kind : Nat
deriving DecidableEq, Repr

/-- Random numbers handed to one step. A move uses `first`, a new game uses both. -/
structure Rolls where
  first : Roll
  second : Roll
deriving DecidableEq, Repr

/-- What a player can do. -/
inductive Action where
  | move (d : Dir)
  | newGame
  | keepGoing
deriving DecidableEq, Repr

/-- One tile's journey during a move, for the animation: its number, the cell it was in and the
cell it ends in. Cells are (row, column), counted from 0. -/
structure Glide where
  value : Nat
  start : Nat × Nat
  stop : Nat × Nat
deriving DecidableEq, Repr

/-- What the last action did, for the animation: the journeys of the tiles, the cells that got a
new tile, and the points won. -/
structure Effects where
  glides : List Glide
  born : List (Nat × Nat)
  points : Nat
deriving DecidableEq, Repr

/-- The whole game. `keep` is true once the player has pressed "Keep going". -/
structure State where
  board : Board
  score : Nat
  best : Nat
  keep : Bool
  effects : Effects
deriving DecidableEq, Repr

/-! ### One line of four cells -/

/-- Work in progress while one line is slid. `placed` are the tiles placed so far, the last one
first; `free` says that the last placed tile has not merged in this move; `gained` adds up the
merged tiles; `stops` are the places the tiles go to, the last one first. -/
structure Sliding where
  placed : List Nat
  free : Bool
  gained : Nat
  stops : List Nat
deriving DecidableEq, Repr

/-- Take the next cell of the line: an empty cell changes nothing, a tile equal to the last placed
tile merges with it unless that one has already merged, any other tile is placed next to it. -/
def Sliding.next (s : Sliding) (v : Nat) : Sliding :=
  if v = 0 then
    { s with stops := 0 :: s.stops }
  else
    match s.placed with
    | [] => { s with placed := [v], free := true, stops := 0 :: s.stops }
    | w :: rest =>
      if s.free && w == v then
        { placed := (w + v) :: rest, free := false, gained := s.gained + (w + v),
          stops := rest.length :: s.stops }
      else
        { s with placed := v :: w :: rest, free := true, stops := (rest.length + 1) :: s.stops }

/-- Slide one line. Its first cell is the one at the side the player moves to. -/
def slide (line : List Nat) : Sliding :=
  line.foldl Sliding.next { placed := [], free := false, gained := 0, stops := [] }

/-- The line after the move: the placed tiles in order, then empty cells. -/
def slideLine (line : List Nat) : List Nat :=
  let placed := (slide line).placed.reverse
  placed ++ List.replicate (4 - placed.length) 0

/-! ### The board -/

/-- Swap rows and columns. -/
def transpose (b : Board) : Board :=
  [0, 1, 2, 3].map fun c => b.map fun row => row.getD c 0

/-- Turn the board so that the side the player moves to is on the left. -/
def turn (d : Dir) (b : Board) : Board :=
  match d with
  | .left => b
  | .right => b.map List.reverse
  | .up => transpose b
  | .down => (transpose b).map List.reverse

/-- Undo `turn`. -/
def turnBack (d : Dir) (b : Board) : Board :=
  match d with
  | .left => b
  | .right => b.map List.reverse
  | .up => transpose b
  | .down => transpose (b.map List.reverse)

/-- The board after sliding everything in direction `d`, before a new tile appears. -/
def slideBoard (d : Dir) (b : Board) : Board :=
  turnBack d ((turn d b).map slideLine)

/-- The points won by sliding in direction `d`. -/
def gained (d : Dir) (b : Board) : Nat :=
  ((turn d b).map fun line => (slide line).gained).sum

/-- The cell in place `k` of line `i`, counted from the side the player moves to. -/
def place (d : Dir) (i k : Nat) : Nat × Nat :=
  match d with
  | .left => (i, k)
  | .right => (i, 3 - k)
  | .up => (k, i)
  | .down => (3 - k, i)

/-- The number in a cell. -/
def cellAt (b : Board) (cell : Nat × Nat) : Nat :=
  (b.getD cell.1 []).getD cell.2 0

/-- The journey of every tile when the board slides in direction `d`. -/
def glides (d : Dir) (b : Board) : List Glide :=
  [0, 1, 2, 3].flatMap fun i =>
    let stops := (slide ((turn d b).getD i [])).stops.reverse
    [0, 1, 2, 3].filterMap fun k =>
      let v := cellAt b (place d i k)
      if v = 0 then none
      else some { value := v, start := place d i k, stop := place d i (stops.getD k 0) }

/-- All cells, column by column, the order in which the original draws them. -/
def allCells : List (Nat × Nat) :=
  [0, 1, 2, 3].flatMap fun c => [0, 1, 2, 3].map fun r => (r, c)

/-- The empty cells. -/
def emptyCells (b : Board) : List (Nat × Nat) :=
  allCells.filter fun cell => cellAt b cell == 0

/-- Put a number into a cell. -/
def setCell (b : Board) (cell : Nat × Nat) (v : Nat) : Board :=
  b.set cell.1 ((b.getD cell.1 []).set cell.2 v)

/-- The new tile: 2 for nine out of ten values of `kind`, 4 for the tenth. -/
def newTile (kind : Nat) : Nat :=
  if kind % 10 < 9 then 2 else 4

/-- Add one new tile in an empty cell, if there is one. Also returns the cells that were filled. -/
def addTile (b : Board) (r : Roll) : Board × List (Nat × Nat) :=
  let empty := emptyCells b
  match empty[r.cell % empty.length]? with
  | none => (b, [])
  | some cell => (setCell b cell (newTile r.kind), [cell])

/-! ### Is the game over? Is it won? -/

/-- Two equal numbers side by side in a line. -/
def hasPair : List Nat → Bool
  | a :: b :: rest => a == b || hasPair (b :: rest)
  | _ => false

/-- A move is possible: there is an empty cell, or two equal tiles touch. -/
def movesLeft (b : Board) : Bool :=
  b.any (fun row => row.contains 0) || b.any hasPair || (transpose b).any hasPair

/-- The game is over: no move is possible. -/
def State.over (s : State) : Bool := !movesLeft s.board

/-- There is a 2048 tile, or a higher one. -/
def has2048 (b : Board) : Bool := b.any fun row => row.any fun v => decide (2048 ≤ v)

/-- "You win!" is on the screen: there is a 2048 tile, the player has not pressed "Keep going", and
the game is not over. As in the original, "Game over!" goes first when both apply. -/
def State.won (s : State) : Bool := has2048 s.board && !s.keep && !s.over

/-! ### Playing -/

/-- The empty board. -/
def emptyBoard : Board := List.replicate 4 (List.replicate 4 0)

/-- A new game: score 0 and two new tiles. The best score stays. -/
def newGame (best : Nat) (r : Rolls) : State :=
  let one := addTile emptyBoard r.first
  let two := addTile one.1 r.second
  { board := two.1, score := 0, best := best, keep := false,
    effects := { glides := [], born := one.2 ++ two.2, points := 0 } }

/-- A move. It does nothing when the game is over or won, or when no tile can go that way. -/
def move (s : State) (d : Dir) (r : Roll) : State :=
  if s.over || s.won then s
  else
    let slid := slideBoard d s.board
    if slid = s.board then s
    else
      let added := addTile slid r
      let points := gained d s.board
      { board := added.1
        score := s.score + points
        best := max s.best (s.score + points)
        keep := s.keep
        effects := { glides := glides d s.board, born := added.2, points := points } }

/-- The game's only step: the player's action and the random numbers give the next state. -/
def step (s : State) (a : Action) (r : Rolls) : State :=
  match a with
  | .newGame => newGame s.best r
  | .keepGoing => if s.won then { s with keep := true } else s
  | .move d => move s d r.first

/-! ### Saving and opening a game

A saved game is one line of numbers: `2048 1 best score keep` and the sixteen cells. -/

/-- The numbers that are saved. -/
def saveNumbers (s : State) : List Nat :=
  [2048, 1, s.best, s.score, if s.keep then 1 else 0] ++ s.board.flatten

/-- Numbers as text, separated by one space. -/
def writeNumbers : List Nat → List Char
  | [] => []
  | [n] => Nat.toDigits 10 n
  | n :: rest => Nat.toDigits 10 n ++ ' ' :: writeNumbers rest

/-- The text of a saved game. -/
def save (s : State) : String := String.ofList (writeNumbers (saveNumbers s))

/-- Split text at single spaces. -/
def words : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c = ' ' then [] :: words rest
    else match words rest with
      | [] => [[c]]
      | w :: more => (c :: w) :: more

/-- Read one whole number; `none` if there is anything but digits. -/
def readNumber (w : List Char) : Option Nat :=
  if w ≠ [] ∧ w.all Char.isDigit then some (Nat.ofDigitChars 10 w 0) else none

/-- Read numbers separated by single spaces; `none` if the text is anything else. -/
def readNumbers (text : List Char) : Option (List Nat) := (words text).mapM readNumber

/-- A number a tile can have: 2, 4, 8, 16 and so on. -/
def isTile (v : Nat) : Bool := decide (2 ≤ v) && 2 ^ Nat.log2 v == v

/-- The state described by the saved numbers, if it is a position the game accepts: every cell is
empty or a tile, there is at least one tile, the score is not above the best score, and "Keep
going" was pressed only if there is a 2048 tile. -/
def openNumbers : List Nat → Option State
  | 2048 :: 1 :: best :: score :: keep :: cells =>
    let board : Board := [cells.take 4, (cells.drop 4).take 4, (cells.drop 8).take 4, cells.drop 12]
    if cells.length = 16 ∧ cells.all (fun v => v == 0 || isTile v) ∧ cells.any isTile
        ∧ score ≤ best ∧ keep ≤ 1 ∧ (keep = 1 → has2048 board) then
      some { board := board, score := score, best := best, keep := keep == 1,
             effects := { glides := [], points := 0,
                          born := allCells.filter fun cell => cellAt board cell != 0 } }
    else none
  | _ => none

/-- Text without the spaces and line ends behind it, which an editor may have added. -/
def trimEnd (text : List Char) : List Char := (text.reverse.dropWhile Char.isWhitespace).reverse

/-- The game in a saved text, if the text is one. -/
def savedGame (saved : String) : Option State :=
  (readNumbers (trimEnd saved.toList)).bind openNumbers

/-- The best score in a saved text. If the text is not a game that can be opened, but begins with
2048, a format number and a best score, that best score still counts. -/
def savedBest (saved : String) : Nat :=
  match savedGame saved with
  | some s => s.best
  | none =>
    match words saved.toList with
    | name :: _ :: best :: _ =>
      if readNumber name = some 2048 then (readNumber (trimEnd best)).getD 0 else 0
    | _ => 0

/-- Start the app from the text of the saved game, whatever it contains: continue the saved game, or
begin a new one if it was lost (as the original does) or if the text is not a saved game. -/
def start (saved : String) (r : Rolls) : State :=
  match savedGame saved with
  | some s => if s.over then newGame s.best r else s
  | none => newGame (savedBest saved) r

/-- The text that replaces the old text in the file: the game, with the higher one of the two best
scores. (A second window of the app may have saved a higher one in the meantime.) -/
def saveOver (old : String) (s : State) : String :=
  save { s with best := max s.best (savedBest old) }

/-- The old text is neither empty nor a game: keep the file instead of replacing it. -/
def worthKeeping (old : String) : Bool :=
  !(trimEnd old.toList).isEmpty && (savedGame old).isNone

end Lean2048
