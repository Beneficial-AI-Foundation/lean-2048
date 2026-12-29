/-
From the program to the pixels: what lean-gtk paints for the game's view is the drawing of the current state.
-/
import Window.Proof.Tiles
import LeanGtk.Tree.Fast.PaintFrame
import LeanGtk.Proofs.Correctness.LayoutCore

namespace Lean2048.Window

open LeanGtk

variable {lim : Limits}

/-- What `Snapshot.buildWith` hands over from the view to the painter: the only node of the view, unchanged. -/
theorem frame_shows_the_sheet {look : Look} {first : Model} {cfg : Snapshot.Context lim}
    {old : Option (Retained Msg)} {b : Snapshot.Batch Model Msg Fx} {f : Snapshot.Frame Model Msg Fx lim}
    (built : Snapshot.buildWith Snapshot.keyed cfg (program look first) old b = .ok f) :
    ∃ pointer, f.tree.shape = (sheet windowSize "2048" pointer fun zoom => paint look zoom b.model.shapes).one := by
  refine ⟨fun p => hand b.model (hundredths p.x) (hundredths p.y), ?_⟩
  obtain ⟨_, _, h, _⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ built
  simp only [Snapshot.keyed, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · rename_i n checked
    have h := Except.ok.inj h
    rw [← h, Reconcile.withResolver, Reconcile.atPath_shape]
    simp only [ViewM.checked, bind, Except.bind, pure, Except.pure] at checked
    split at checked
    · contradiction
    · cases checked
      simp only [program]
      split <;> rfl

theorem attach_keeps {t : MeasuredTree Msg lim} {box : Box} {origin : Point} {clip : Option Rect}
    {out : LaidOut Msg lim} (h : t.attach box origin clip = .ok out) :
    out.source = t.source ∧ out.style = t.style ∧ (t.text = none → out.paragraph = none) := by
  rw [MeasuredTree.attach] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, rfl, fun none => by simp [none]⟩

theorem no_children {t : LaidOut Msg lim} {r : Retained Msg} (h : t.matchesTree r = true) (none : r.children = #[]) :
    t.children = #[] := by
  rw [LaidOut.matchesTree] at h
  simp only [none] at h
  apply Array.eq_empty_of_size_eq_zero
  apply Classical.byContradiction
  intro size
  simp [Id.run, size] at h

theorem measured_keeps {r : Retained Msg} {name : String} (kind : r.kind = .custom name) {fonts : LayoutFonts lim}
    {env : Env} {measured : MeasuredTree Msg lim} (h : r.toLayout fonts env = .ok measured) :
    measured.source = r ∧ measured.text = none ∧ measured.style = ({} : TreeStyle).enter r.props := by
  obtain ⟨⟨path, k, tag⟩, props, handlers, key, initial, state, children⟩ := r
  cases kind
  rw [Retained.toLayout, MeasuredTree.prepare] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · rename_i done prepared
    have h := Except.ok.inj h
    subst h
    repeat' split at prepared
    all_goals try contradiction
    all_goals
      cases prepared
      exact ⟨rfl, (Except.ok.inj (ε := Error) (by assumption)).symm, rfl⟩

/-- The view of the game is laid out as itself, over the whole window. -/
theorem sheet_is_placed {r : Retained Msg} {name : String} (kind : r.kind = .custom name) (plain : r.children = #[])
    {fonts : LayoutFonts lim} {env : Env} {measured : MeasuredTree Msg lim} {size origin : _}
    {clip : Option Rect} {out : LayoutResult Msg lim} (h₁ : r.toLayout fonts env = .ok measured)
    (h₂ : measured.place (.tight size) origin clip = .ok out) :
    out.root.source = r ∧ out.root.paragraph = none ∧ out.root.children = #[] ∧
    out.root.style = ({} : TreeStyle).enter r.props ∧ out.root.box.size = ⟨max 0 size.w, max 0 size.h⟩ ∧
    out.root.origin = origin + r.props.offset.getD ⟨0, 0⟩ ∧
    out.root.clip = (if out.root.box.clip then some ((clip.getD out.root.frame) ∩ out.root.frame) else clip) := by
  obtain ⟨source, text, style⟩ := measured_keeps kind h₁
  have tree := measured.place_matches _ _ _ _ h₂
  obtain ⟨pass, box, place⟩ := measured.place_geometry _ _ _ _ h₂
  have fits := Proofs.layout_size measured.node measured.layoutEnv (.tight size)
  simp only [MeasuredTree.place, bind, Except.bind, pure, Except.pure] at h₂
  split at h₂
  · contradiction
  · rename_i root attached
    split at h₂
    · contradiction
    · cases h₂
      obtain ⟨e₁, e₂, e₃⟩ := attach_keeps attached
      refine ⟨e₁.trans source, e₃ text, no_children tree (by rw [source]; exact plain), e₂.trans style, ?_, ?_, ?_⟩
      · rw [box, pass]
        change (layout measured.node measured.layoutEnv (.tight size)).size = _
        generalize (layout measured.node measured.layoutEnv (.tight size)).size = given at fits
        obtain ⟨w, h⟩ := given
        simp only [Constraints.Fits, Constraints.tight, MaxLen.admits] at fits
        simp only [GSize.mk.injEq]
        coord_omega Len
      · rw [place, MeasuredTree.displace, source]
      · obtain ⟨g₁, _, g₃⟩ := measured.attach_geometry _ _ _ _ attached
        rw [g₃, g₁]

/-- What the painter makes of the view: its own drawing commands, cut to its frame. -/
theorem sheet_is_painted {t : LaidOut Msg lim} {name : String} (kind : t.source.kind = .custom name)
    {commands : Rat → DisplayList}
    (draw : t.source.props.draw = some fun _ scale _ => commands scale.factor)
    (editor : t.source.props.editor = none) (background : t.source.props.background = none)
    (token : t.source.props.backgroundToken = none) (adjust : t.source.handlers.onAdjust = none)
    (visible : t.style.hidden = false) (solid : t.source.props.opacity = 255)
    (text : t.paragraph = none) (alone : t.children = #[]) (cut : ∀ c, t.clip = some c → c = t.frame)
    {scale : Scale} {input : ControlInput} {out : PaintedTree} (h : t.paint scale input = .ok out) :
    out.displayList = .clip (.rect out.visualBounds)
      (.container [.clip (.rect (scale.snapRectAt ⟨0, 0⟩ t.frame)) (commands scale.factor)]) ∧
    ∀ p, In (scale.snapRectAt ⟨0, 0⟩ t.frame) p → In out.visualBounds p := by
  have k₁ : (t.source.kind == .button) = false := by rw [kind]; rfl
  have k₂ : (t.source.kind == .textField) = false := by rw [kind]; rfl
  have k₃ : (t.source.kind == .image) = false := by rw [kind]; rfl
  have k₄ : (t.source.kind == .scrollView) = false := by rw [kind]; rfl
  obtain ⟨source, env, style, box, origin, clip, paragraph, textOrigin, children⟩ := t
  simp only at *
  subst text alone
  simp only [LaidOut.paint, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · rename_i root built
    split at h
    · contradiction
    · cases h
      rw [LaidOut.buildPaint] at built
      simp only [bind, Except.bind, pure, Except.pure] at built
      split at built
      · contradiction
      · rename_i base decorated
        have bare : base.1 = [] := by
          conv at decorated => lhs; whnf
          split at decorated
          · contradiction
          · simp only [bind, Except.bind, pure, Except.pure, k₁, k₂, background, token] at decorated
            split at decorated
            · contradiction
            · simp at decorated
              rw [← decorated]
        simp only [k₃, k₄, editor, draw, adjust, visible, solid, bare] at built
        simp at built
        simp only [pure, Except.pure] at built
        split at built <;> cases built <;> refine ⟨?_, fun p hp => ?_⟩
        all_goals first
          | rw [PaintedTree.displayList_eq]; simp [PaintedTree.group]; rfl
          | have hull := GRect.subset_hull_right GRect.empty _ _ hp
            have own : ∀ r : IRect, r.contains ⟨p.1, p.2⟩ →
                (r ∩ scale.snapRectAt ⟨0, 0⟩ (GRect.ofOriginSize origin box.size)).contains ⟨p.1, p.2⟩ :=
              fun r h => (GRect.contains_inter _ _ _).2 ⟨h, hp⟩
            cases clip with
            | none =>
              simp only [In, PaintedTree.visualBounds, Option.map_none]
              split
              · exact own _ hull
              · exact hull
            | some c =>
              have e := cut c rfl
              rw [e]
              simp only [In, PaintedTree.visualBounds, Option.map_some]
              split
              · exact own _ (own _ hull)
              · exact own _ hull

theorem place_is_the_window (scale : Scale) :
    scale.snapRectAt ⟨0, 0⟩ (.ofOriginSize (⟨0, 0⟩ + ⟨0, 0⟩) ⟨max 0 windowSize.w, max 0 windowSize.h⟩) =
      windowAt scale := rfl

theorem windowAt_one : windowAt .one = wholeWindow := by decide +kernel

/-- What lean-gtk paints is exactly the drawing of the current state. When its painter makes the picture of the window,
every pixel of the window gets the colour that the app's drawing commands for the state of the game give it, and no
pixel outside the window changes. This holds for every zoom, for every part of the window that is painted (`region`),
and whatever was there before. How the picture gets from lean-gtk to the screen is not part of this claim. This is
stated for the program as it runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim
covers it. -/
theorem picture_is_the_drawing_of_the_state {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame) (region : IRegion)
    (before : Surface) (p : Px) (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    (In (windowAt settings.scale) p → (frame.painted.render region before).get p.1 p.2 =
      colour (paint look settings.scale.factor m.shapes) p (before.get p.1 p.2)) ∧
    (¬ In (windowAt settings.scale) p →
      (frame.painted.render region before).get p.1 p.2 = before.get p.1 p.2) := by
  obtain ⟨size, origin, clip, first, old, asked, built⟩ := pictured
  obtain ⟨_, shape⟩ := frame_shows_the_sheet built
  obtain ⟨_, _, _, _, measured, h₁, h₂, h₃, _⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ built
  rw [sheet, ViewM.one_emit] at shape
  have hk : frame.tree.kind = .custom "Lean 2048" := by
    have := congrArg Node.kind shape; rwa [Retained.shape] at this
  have hp := congrArg Node.props shape
  rw [Retained.shape] at hp
  have hh := congrArg Node.handlers shape
  rw [Retained.shape] at hh
  have hc : frame.tree.children = #[] := by
    have := congrArg Node.children shape
    rw [Retained.shape_children] at this
    simpa using this
  simp only at hp hh
  rw [size, origin, clip] at h₂
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := sheet_is_placed hk hc h₁ h₂
  have cut : ∀ c, frame.layout.root.clip = some c → c = frame.layout.root.frame := by
    intro c h
    rw [e₇] at h
    split at h
    · have normal : frame.layout.root.frame.IsNormal := by
        rw [LaidOut.frame, e₅, e₆, hp]
        exact (by unfold GRect.IsNormal; decide +kernel : GRect.IsNormal (.ofOriginSize ((⟨0, 0⟩ : Point) + ⟨0, 0⟩)
          (⟨max 0 windowSize.w, max 0 windowSize.h⟩ : Size)))
      rw [← Option.some.inj h]
      exact GRect.inter_self_of_isNormal normal
    · contradiction
  obtain ⟨list, inside⟩ := sheet_is_painted (t := frame.layout.root) (by rw [e₁]; exact hk)
    (commands := fun zoom => paint look zoom m.shapes) (by rw [e₁, hp]) (by rw [e₁, hp]) (by rw [e₁, hp])
    (by rw [e₁, hp]) (by rw [e₁, hh]) (by rw [e₄, hp]; rfl) (by rw [e₁, hp]) e₂ e₃ cut h₃
  have place : settings.scale.snapRectAt ⟨0, 0⟩ frame.layout.root.frame = windowAt settings.scale := by
    rw [LaidOut.frame, e₅, e₆, hp]; exact place_is_the_window _
  rw [place] at list inside
  rw [PaintedTree.render_eq, render_eq_denote, ite_eq_left there, list, DisplayList.denote_clip_rect,
    DisplayList.denote_cons, DisplayList.denote_empty, DisplayList.denote_clip_rect]
  constructor
  · intro h
    rw [ite_eq_left (show frame.painted.visualBounds.contains _ from inside p h),
      ite_eq_left (show (windowAt settings.scale).contains _ from h)]; rfl
  · intro h
    rw [ite_eq_right (show ¬ (windowAt settings.scale).contains _ from h)]; split <;> rfl

/-- The picture is complete: at normal size (zoom 1) every pixel of the window that is painted gets a new colour that
does not depend on the old one, so nothing of an older picture shines through. This is stated for the program as it runs
on Linux. On Mac and Windows one more step fits the window to the screen, and no claim covers it. -/
theorem picture_covers_the_window {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (region : IRegion) (before other : Surface) {p : Px} (hp : In wholeWindow p)
    (painted : region.contains ⟨p.1, p.2⟩) (h₁ : before.InB p.1 p.2) (h₂ : other.InB p.1 p.2) :
    (frame.painted.render region before).get p.1 p.2 = (frame.painted.render region other).get p.1 p.2 := by
  have inside : In (windowAt settings.scale) p := by rw [normal, windowAt_one]; exact hp
  rw [(picture_is_the_drawing_of_the_state pictured region before p ⟨painted, h₁⟩).1 inside,
    (picture_is_the_drawing_of_the_state pictured region other p ⟨painted, h₂⟩).1 inside, normal]
  exact page_covers look m hp _ _

theorem strips_are_inside : ∀ cell ∈ allCells, (strip cell).x0 ≥ 0 ∧ (strip cell).x1 ≤ 580 ∧ (strip cell).y0 ≥ 0 ∧
    (strip cell).y1 ≤ 816 := by decide

/-- A resting tile has the colour that belongs to its number. This is about the pixels that lean-gtk paints: every pixel
of a strip in the upper left part of the tile (60 pixels wide and 11 high, above the number) gets exactly this colour,
whatever the letters look like and whatever was there before. This is for a window at normal size (zoom 1), from 0.6
seconds after the last action, as long as neither a message nor the text about the app lies over the board. This is
stated for the program as it runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim
covers it. -/
theorem tiles_have_the_colour_of_their_number {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (still : 600 ≤ m.now - m.app.since)
    (clear : m.now - m.app.since ≤ messageStart ∨ (m.app.game.over = false ∧ m.app.game.won = false))
    (closed : m.about = false) {cell : Nat × Nat} (on : OnBoard cell) (tile : cellAt m.app.game.board cell ≠ 0) {p : Px}
    (hp : In (strip cell) p) (region : IRegion) (before : Surface)
    (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    Shows ((frame.painted.render region before).get p.1 p.2) (tileColor (cellAt m.app.game.board cell)) := by
  -- Not needed since that text has a window of its own.
  have _ := closed
  have inside : In (windowAt settings.scale) p := by
    rw [normal, windowAt_one]
    have h := strips_are_inside cell (mem_allCells on)
    simp only [In, GRect.contains, wholeWindow] at hp ⊢
    omega
  rw [(picture_is_the_drawing_of_the_state pictured region before p there).1 inside, normal]
  have e := tile_colour look m still clear on tile hp (before.get p.1 p.2)
  exact e ▸ ⟨rfl, rfl, rfl, rfl⟩

end Lean2048.Window
