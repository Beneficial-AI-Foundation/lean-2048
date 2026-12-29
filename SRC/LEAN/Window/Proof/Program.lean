/-
The program as lean-gtk runs it: what the player does, what the program asks for, and which states it can reach.
-/
import Window.Rules
import PROOF.All
import LeanGtk.Proofs.Correctness.WindowRuntime

namespace Lean2048.Window

open LeanGtk

variable {lim : Limits}

/-! ### Keys and clicks -/

theorem click_finds (a : App) (now : Nat) {b : Button} (there : b ∈ buttons a.game (now - a.since)) {x y : Int}
    (on : b.covers x y = true) : a.actionOf (.click x y) now = some b.action := by
  have only : ∀ c ∈ buttons a.game (now - a.since), c.covers x y = true → c = b := by
    have three : ∀ c ∈ [newGameButton, keepGoingButton, tryAgainButton], ∀ d ∈ [newGameButton, keepGoingButton,
        tryAgainButton], c = d ∨ c.x + c.w ≤ d.x ∨ d.x + d.w ≤ c.x ∨ c.y + c.h ≤ d.y ∨ d.y + d.h ≤ c.y := by decide
    have two : ∀ c ∈ [newGameButton, tryAgainAlone], ∀ d ∈ [newGameButton, tryAgainAlone],
        c = d ∨ c.x + c.w ≤ d.x ∨ d.x + d.w ≤ c.x ∨ c.y + c.h ≤ d.y ∨ d.y + d.h ≤ c.y := by decide
    have same : ∀ c d : Button, (c = d ∨ c.x + c.w ≤ d.x ∨ d.x + d.w ≤ c.x ∨ c.y + c.h ≤ d.y ∨ d.y + d.h ≤ c.y) →
        c.covers x y = true → d.covers x y = true → c = d := by
      intro c d h hc hd
      simp only [Button.covers, decide_eq_true_eq] at hc hd
      rcases h with h | h
      · exact h
      · omega
    intro c hc hx
    refine same c b ?_ hx on
    simp only [buttons] at hc there
    split at hc <;> rename_i h₁ <;> simp only [h₁, ↓reduceIte] at there
    · simp only [List.mem_singleton] at hc there; exact .inl (hc.trans there.symm)
    · split at hc <;> rename_i h₂ <;> simp only [h₂, ↓reduceIte] at there
      · exact two c hc b there
      · split at hc <;> rename_i h₃ <;> simp only [h₃, ↓reduceIte] at there
        · exact three c hc b there
        · simp at hc there; exact .inl (hc.trans there.symm)
  cases h : (buttons a.game (now - a.since)).find? (·.covers x y) with
  | none => exact absurd on (by simpa using List.find?_eq_none.1 h b there)
  | some c =>
    simp only [App.actionOf, h, Option.map_some]
    rw [only c (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)]

/-- A click on a button that is on the screen does what the button says, all the way from lean-gtk's report of the
mouse: the program asks for random numbers, and when they come, the game takes the step of that button. (While the text
about the app is open, a click only closes it.) This is stated for the program as it runs on Linux. On Mac and Windows
one more step fits the window to the screen, and no claim covers it. -/
theorem click_on_a_button_works (m : Model) (closed : m.about = false) (e : Event) (x y : Len)
    (up : ∃ click : PointerEvent, e.raw = .pointer click ∧ click.action = .up 1 ∧ click.position = ⟨x, y⟩)
    {b : Button} (there : b ∈ buttons m.app.game (m.now - m.app.since))
    (on : b.covers (hundredths x) (hundredths y) = true) :
    ∃ i, update (ofPointer e) m = (m, [.app (.roll i)]) ∧
      ∀ r, (update (.reply (.rolled i r)) m).1.app.game = step m.app.game b.action r := by
  obtain ⟨click, h₁, h₂, h₃⟩ := up
  have msg : ofPointer e = .input (.click (hundredths x) (hundredths y)) := by
    cases click
    simp only at h₂ h₃
    subst h₂ h₃
    simp only [ofPointer, h₁]
  have act := click_finds m.app m.now there on
  refine ⟨.click (hundredths x) (hundredths y), ?_, fun r => ?_⟩
  · simp [msg, update, act, closed]
  · simp [update, App.handle, act]

/-- The arrow keys move the tiles, all the way from lean-gtk's report of the key, if Shift, Control, Alt and the Windows
key are not held down. (While the text about the app is open, a key only closes it.) -/
theorem arrow_keys_work (m : Model) (closed : m.about = false) (e : KeyEvent) (down : e.down = true)
    (free : e.modifiers.shift = false ∧ e.modifiers.control = false ∧ e.modifiers.alt = false ∧
      e.modifiers.meta = false)
    {d : Dir} (pressed : (e.logical, d) ∈ [(LogicalKey.up, Dir.up), (.down, .down), (.left, .left), (.right, .right)]) :
    ∃ i, update (ofKey e) m = (m, [.app (.roll i)]) ∧
      ∀ r, (update (.reply (.rolled i r)) m).1.app.game = step m.app.game (.move d) r := by
  have held : held .linux (heldNumber e.modifiers) = false := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := free
    simp only [heldNumber, h₁, h₂, h₃, h₄]
    cases e.modifiers.capsLock <;> cases e.modifiers.numLock <;> decide
  have act : m.app.actionOf (.key (keyName e.logical) .linux (heldNumber e.modifiers)) m.now = some (.move d) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pressed
    rcases pressed with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [App.actionOf, held, h, keyName, keyAction]
  refine ⟨.key (keyName e.logical) .linux (heldNumber e.modifiers), ?_, fun r => ?_⟩
  · have other : e.logical ≠ .function 1 := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pressed
      rcases pressed with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    simp [ofKey, down, other, update, act, closed]
  · simp [update, App.handle, act]

/-! ### What the program asks for -/

theorem update_asks (msg : Msg) (m : Model) :
    ∀ c ∈ (update msg m).2, (∃ i, c = .app (.roll i)) ∨
      (c = .app (.save (update msg m).1.app.game) ∧ (update msg m).1.app.game ≠ m.app.game) := by
  intro c hc
  cases msg with
  | input i =>
    simp only [update] at hc
    split at hc
    · simp at hc
    · split at hc
      · exact .inl ⟨i, List.mem_singleton.1 hc⟩
      · simp at hc
  | reply r =>
    cases r with
    | rolled i r =>
      simp only [update] at hc ⊢
      split at hc
      · simp at hc
      · rename_i h
        exact .inr ⟨List.mem_singleton.1 hc, h⟩
    | saved notice => simp [update] at hc
  | time now => simp [update] at hc
  | about => simp [update] at hc
  | closeAbout => simp [update] at hc
  | nothing => simp [update] at hc

/-- The program asks to save every change of the game at once: when a message changes the game, it asks to save exactly
the new game, and nothing else. (Writing the file is not part of the proof.) -/
theorem every_change_is_saved (msg : Msg) (m : Model) (changed : (update msg m).1.app.game ≠ m.app.game) :
    (update msg m).2 = [.app (.save (update msg m).1.app.game)] := by
  cases msg with
  | reply r =>
    cases r with
    | rolled i r =>
      simp only [update] at changed ⊢
      simp [changed]
    | saved notice => simp [update] at changed
  | input i => simp only [update] at changed; split at changed <;> simp at changed
  | time now => simp [update] at changed
  | about => simp [update] at changed
  | closeAbout => simp [update] at changed
  | nothing => simp [update] at changed

/-! ### Every use of the program -/

theorem folded_model (look : Look) (first m : Model) (cs : List (Cmd Msg Fx)) (messages : List Msg) :
    (messages.foldl (Snapshot.update (program look first)) ⟨m, cs⟩).model = m.after messages := by
  induction messages generalizing m cs with
  | nil => rfl
  | cons msg messages ih => exact ih ..

theorem folded_asks (look : Look) (first m : Model) (cs : List (Cmd Msg Fx)) (messages : List Msg) :
    ∀ c ∈ (messages.foldl (Snapshot.update (program look first)) ⟨m, cs⟩).commands, c ∈ cs ∨
      (∃ i, c = .app (.roll i)) ∨ ∃ past, past <+: messages ∧ c = .app (.save (m.after past).app.game) := by
  induction messages generalizing m cs with
  | nil => intro c hc; exact .inl hc
  | cons msg messages ih =>
    intro c hc
    rcases ih _ _ c hc with h | h | ⟨past, hp, h⟩
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · rcases update_asks msg m c h with h | ⟨h, _⟩
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨[msg], by simp, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨msg :: past, by simpa using hp, h⟩)

/-- Besides drawing its window, the program asks lean-gtk for only two things: random numbers, and to save the game that
is being played. In every use, everything it asks lean-gtk to do is one of these two. It never asks for a file dialog,
the clipboard, a web address, a notification or anything else that lean-gtk offers. (Opening the saved game at the start
is not part of this claim.) This is stated for the program as it runs on Linux. On Mac and Windows one more step fits
the window to the screen, and no claim covers it. -/
theorem program_only_asks_for_random_numbers_and_saving {look : Look} {first : Model}
    {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg} {asked : List (Cmd Msg Fx)}
    (used : Used look first machine messages asked) :
    ∀ c ∈ asked, (∃ i, c = .app (.roll i)) ∨
      ∃ past, past <+: messages ∧ c = .app (.save (first.after past).app.game) := by
  obtain ⟨seen, records, slots, run, rfl, rfl⟩ := used
  obtain ⟨_, issued, all, hr, hs, _⟩ := Proofs.window_runtime_run _ _ _ _ _ _ _ _ _ _ _ run
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  have hi : x ∈ issued := (List.mem_append.1 hx).elim (hr.subset ·) (hs.subset ·)
  have : x.2.command ∈ (program look first).init.2 ++
      (Windows.folded .ordinary (program look first) (program look first).init.1 seen).commands := by
    rw [← all]; exact List.mem_append_left _ (List.mem_map_of_mem hi)
  have this := (List.mem_append.1 this).resolve_left (by simp [program])
  rcases folded_asks look first first [] (seen.map (·.2)) _ this with h | h | h
  · simp at h
  · exact .inl h
  · exact .inr h

theorem update_run (msg : Msg) (m : Model) : ∃ reports, (update msg m).1.app = m.app.run reports := by
  cases msg with
  | reply r =>
    cases r with
    | rolled i r => exact ⟨[(i, m.now, r)], rfl⟩
    | saved notice => exact ⟨[], rfl⟩
  | input i => exact ⟨[], by simp only [update]; split <;> rfl⟩
  | time now => exact ⟨[], rfl⟩
  | about => exact ⟨[], rfl⟩
  | closeAbout => exact ⟨[], rfl⟩
  | nothing => exact ⟨[], rfl⟩

theorem after_run (messages : List Msg) (m : Model) : ∃ reports, (m.after messages).app = m.app.run reports := by
  induction messages generalizing m with
  | nil => exact ⟨[], rfl⟩
  | cons msg messages ih =>
    obtain ⟨one, h₁⟩ := update_run msg m
    obtain ⟨rest, h₂⟩ := ih (update msg m).1
    refine ⟨one ++ rest, ?_⟩
    change ((update msg m).1.after messages).app = _
    rw [h₂, h₁]; simp [App.run]

/-- In every use of the program, whatever lean-gtk reports to it and in whatever order, the game follows the rules: from
any saved text it only reaches states that a player can get to by allowed steps. The windows that lean-gtk draws from
are always those the program made for such a state, never for a half-finished one. This is stated for the program as it
runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim covers it. -/
theorem window_always_plays_by_the_rules {look : Look} {saved : String} {r : Rolls} {now : Nat}
    {notice : Option String} {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg}
    {asked : List (Cmd Msg Fx)}
    (used : Used look { app := { game := start saved r, since := now }, now, notice } machine messages asked) :
    Reachable machine.state.model.app.game ∧
    ∃ shown : Model, Reachable shown.app.game ∧ ∀ first, (program look first).windows shown lim
      machine.state.cfg.context.scale = .ok machine.state.declared := by
  obtain ⟨seen, records, slots, run, rfl, rfl⟩ := used
  have reach : ∀ messages, Reachable
      (Model.after { app := { game := start saved r, since := now }, now, notice } messages).app.game := by
    intro messages
    obtain ⟨reports, h⟩ := after_run messages { app := { game := start saved r, since := now }, now, notice }
    rw [h]; exact app_always_plays_by_the_rules saved r now reports
  constructor
  · rw [(Proofs.window_runtime_run _ _ _ _ _ _ _ _ _ _ _ run).1]
    change Reachable (List.foldl (Snapshot.update (program look _)) ⟨_, []⟩ (seen.map (·.2))).model.app.game
    rw [folded_model]; exact reach _
  · obtain ⟨past, _, h⟩ := Proofs.window_runtime_source _ _ _ _ _ _ _ _ _ _ _ run
    refine ⟨_, ?_, fun _ => h⟩
    change Reachable (List.foldl (Snapshot.update (program look _)) ⟨_, []⟩ (past.map (·.2))).model.app.game
    rw [folded_model]; exact reach _

end Lean2048.Window
