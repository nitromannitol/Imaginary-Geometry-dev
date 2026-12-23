import IGBlueprint.Lib.N77_5FinPrdFlwEnd

/-!
# 77.5, the law given the first path: the lenses on another sheet, and `EndStep`

`shift_ordered`, `shift_inc`, `Walls.shift`: the pair of lifts, a lens and its walls on another sheet. `endStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_5Second (Span exists_span line_translate)

local notation "𝕀" => unitInterval

variable {a b a' b' : Passage} {A D X Y X' Y' : Curve} {l l' : Lens} {α β α' β' s t s' t' p q : ℝ}

theorem next_shift (a : Passage) (n : ℤ) : ((a.translate n).translate 1).pos = deck n ∘ (a.translate 1).pos := by
  show deck 1 ∘ deck n ∘ a.pos = deck n ∘ deck 1 ∘ a.pos
  rw [N77_2Fin.deck_comp, N77_2Fin.deck_comp, add_comm]

theorem shift_ordered (h : orderedLifts a b (X, Y)) (n : ℤ) : orderedLifts (a.translate n) (b.translate n) (X, Y) :=
  N77_2Fin.ordered_of_core (N77_2Fin.trans_lifts h.1 n) (N77_2Fin.trans_lifts h.2.1 n) ((N77_2Fin.core_of_ordered h).trans n)

theorem shift_inc (ha : a.line) (hl : l.incident a (a.translate 1)) (n : ℤ) :
    N29_7Fin.LiftOK l ∧ (N36_2Fin.dl l n).incident (a.translate n) ((a.translate n).translate 1) :=
  N36_2Fin.incident_dl (pl' ha) (pl' (line_translate ha n)) (pl' (line_translate ha 1)) (pl' (line_translate (line_translate ha n) 1))
    rfl (next_shift a n) hl

theorem span_shift {c c' : Passage} {n : ℤ} (e : c'.pos = deck n ∘ c.pos) (S : Span l c s t) : Span (N36_2Fin.dl l n) c' s t where
  s0 := S.s0
  t1 := S.t1
  lt := S.lt
  entry := by rw [N36_2Fin.arc_deck e, ← S.entry]; rfl
  exit := by rw [N36_2Fin.arc_deck e, ← S.exit]; rfl

theorem Walls.shift (w : Walls a l s t s' t') (n : ℤ) : Walls (a.translate n) (N36_2Fin.dl l n) s t s' t' :=
  ⟨span_shift rfl w.one, span_shift (next_shift a n) w.two⟩

theorem Same.gg {κ : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (S : Same a a' κ u₀ u₁ v₀ v₁) {u : ℝ} (hu : u ∈ Icc u₀ u₁) :
    Flw.gg a' (κ u) = Flw.gg a u := by
  unfold Flw.gg; rw [S.arc u hu]

/-- **1. Ends.** -/
theorem endStep : EndStep := by
  intro A D X X' l l' hd hh hh' hl hl'
  obtain ⟨-, j, Y, hk⟩ := id hh
  obtain ⟨-, j', Y', hk'⟩ := id hh'
  have h := hk.2.2.2.2.2.2.2
  have h' := hk'.2.2.2.2.2.2.2
  obtain ⟨α, β, W⟩ := win_exists hd hh h.1
  obtain ⟨α', β', W'⟩ := win_exists hd hh' h'.1
  dsimp only at h h'
  obtain ⟨s, t, s', t', w⟩ := walls_exist h.1.1 hl.1
  obtain ⟨u, v, u', v', w'⟩ := walls_exist h'.1.1 hl'.1
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := big_spans W h hl.1 hl.2 w
  obtain ⟨c1, c3, c4⟩ := big_spans W' h' hl'.1 hl'.2 w'
  have es : lensMap l (pt 0) = gg (heldLift X) s := congrArg expPacked w.one.entry
  have et : lensMap l pole = gg (heldLift X) t := congrArg expPacked w.one.exit
  have es' : lensMap l' (pt 0) = gg (heldLift X') u := congrArg expPacked w'.one.entry
  have et' : lensMap l' pole = gg (heldLift X') v := congrArg expPacked w'.one.exit
  constructor
  · obtain ⟨n, κ, S⟩ := inner_same W W' hk.1 hk'.1
    have e := entry_same (shift_ordered h n) h' (shift_inc h.1.1 hl.1 n).2 hl'.1 W.hα.2.le W'.hα.2.le (w.shift n) w' ⟨b1, b3, W.lt.trans b2⟩
      ⟨c1.1, c3, W'.lt.trans c1.2⟩ S
    rw [es, es', ← e, S.gg ⟨w.one.s0.1, b1.le⟩, gg_deck n w.one.s0]
  · obtain ⟨n, κ, S⟩ := outer_same W W' hk.2.1 hk'.2.1
    have e := exit_same (shift_ordered h n) h' (shift_inc h.1.1 hl.1 n).2 hl'.1 W.hβ.1.le W'.hβ.1.le (w.shift n) w' ⟨b2, b4, b1.trans W.lt⟩
      ⟨c1.2, c4, c1.1.trans W'.lt⟩ S
    rw [et, et', ← e, S.gg ⟨b2.le, w.one.t1.2⟩, gg_deck n w.one.t1]

end IGBlueprint.Lib.N77_5FinPrd.Flw
