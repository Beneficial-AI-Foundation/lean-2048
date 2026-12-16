import Challenge.Definitions.Rules

namespace Lean2048

/-- The screen always follows the game. When the board changes or a new game begins, the screen is from that
moment on the picture of the new board, with its animation from the beginning. Any other key or click leaves
the animation and the messages running as they were. -/
theorem screen_follows_the_game (a : App) (i : Input) (now later : Nat) (r : Rolls) :
    ((a.handle i now r).game.board ≠ a.game.board ∨ a.actionOf i now = some .newGame →
      (a.handle i now r).screen later = draw (a.handle i now r).game (later - now)) ∧
    ((a.handle i now r).game.board = a.game.board ∧ a.actionOf i now ≠ some .newGame →
      (a.handle i now r).screen later = draw (a.handle i now r).game (later - a.since)) := sorry

/-- The app asks for new pictures until two seconds after the last change, and then rightly stops: as long as
the player does nothing more, the picture stays the same. -/
theorem picture_comes_to_rest (a : App) (now : Nat) :
    (a.moving now = true ↔ now - a.since < 2000) ∧
    (a.moving now = false → ∀ later, now ≤ later → a.screen later = a.screen now) := sorry

end Lean2048
