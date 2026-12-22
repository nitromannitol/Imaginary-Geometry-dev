import IGBlueprint.Lib.N8_1FinWords
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N8_1FinCoup
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N25_2

/-!
# Node 8.1, comparison of chords that miss small boxes

* `tv_step`: node 6.1 on the chords missing the boxes;
* `fac`, `shiftC`: the dilation factor read off the end point of a chord, and the dilated chord;
* `Moving` facts: uniform closeness of the finitely many positions, the factor tends to `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3Fin

theorem isClosed_box (S : Finset ℝ) (δ : ℝ) : IsClosed (boxOf S δ).union :=
  N6_1.isClosed_union _

/-- **Node 6.1 on the chords missing the boxes.** -/
theorem tv_step {q : ℝ} (hq : 0 < q) (n : ℕ) (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
      ∀ A, MeasurableSet A → A ⊆ Miss L.union →
        chordal q w A ≤ chordal q v A + ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, h⟩ := (n6_1 q hq).2 n B hB
  refine ⟨C, hC, fun L w v δ hL hw hv A hA hAm => ?_⟩
  have hU := N6_1.isClosed_union L
  have hm := N6_1C.measurable_through hU
  have : IsProbabilityMeasure (chordal q w) := StageLaw.isProbabilityMeasure_chordal hq hL.2.2.2.1.1
  have : IsProbabilityMeasure (chordal q v) := StageLaw.isProbabilityMeasure_chordal hq hL.2.2.2.2.1.1
  have hpre : (fun c : Curve => c.through L.union) ⁻¹' A = A := by
    ext c
    by_cases hc : c ∈ Miss L.union
    · rw [mem_preimage, through_miss hc]
    · exact ⟨fun h1 => absurd (hAm h1) (through_hit hU hc), fun h1 => absurd (hAm h1) hc⟩
  have e : ∀ u, L.stopped q u A = chordal q u A := fun u => by
    rw [Boxes.stopped, Measure.map_apply hm hA, hpre]
  have : IsFiniteMeasure (L.stopped q w) := by unfold Boxes.stopped; infer_instance
  have : IsFiniteMeasure (L.stopped q v) := by unfold Boxes.stopped; infer_instance
  have h1 := (N25_2.le_tv (μ := L.stopped q w) (ν := L.stopped q v) hA).trans (h L w v δ hL hw hv)
  rw [e, e] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 : (chordal q w A).toReal ≤ (chordal q v A).toReal + C * δ := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal q w) A),
    ← ENNReal.ofReal_toReal (measure_ne_top (chordal q v) A),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hC.le hL.2.1)]
  exact ENNReal.ofReal_le_ofReal h3

/-! ### The factor -/

/-- The point is a mark different from `0`. -/
def atSite (w : Word) (p : Sph) : Prop :=
  ∃ q : Side × ℕ, position w q.1 q.2 ≠ 0 ∧ realPt (position w q.1 q.2) = p

/-- A mark at the point. -/
def siteOf (w : Word) (p : Sph) : Side × ℕ :=
  Classical.epsilon fun q : Side × ℕ => position w q.1 q.2 ≠ 0 ∧ realPt (position w q.1 q.2) = p

theorem siteOf_spec {w : Word} {p : Sph} (h : atSite w p) :
    position w (siteOf w p).1 (siteOf w p).2 ≠ 0 ∧
      realPt (position w (siteOf w p).1 (siteOf w p).2) = p := Classical.epsilon_spec h

open Classical in
/-- The factor by which the mark at `p` moves; `1` away from the marks. -/
def fac (w v : Word) (p : Sph) : ℝ :=
  if atSite w p then
    position v (siteOf w p).1 (siteOf w p).2 / position w (siteOf w p).1 (siteOf w p).2 else 1

/-- The chord dilated so that its end follows the motion of the marks. -/
def shiftC (w v : Word) (c : Curve) : Curve := c.map (dilation (fac w v c.finish))

theorem realPt_inj : Function.Injective realPt := fun x y h => by
  have := N9_2Path.pt_injective h
  exact_mod_cast this

theorem same_side {w : Word} (hw : w.ordered) {s s' : Side} {i j : ℕ}
    (h : position w s i ≠ 0) (he : position w s i = position w s' j) : s = s' :=
  mem_ray_unique (position_ray hw h) (he ▸ position_ray hw (he ▸ h))

theorem fac_of {w v : Word} {p : Sph} (h : atSite w p) : fac w v p =
    position v (siteOf w p).1 (siteOf w p).2 / position w (siteOf w p).1 (siteOf w p).2 :=
  ite_eq_left h

theorem fac_of_not {w v : Word} {p : Sph} (h : ¬ atSite w p) : fac w v p = 1 := ite_eq_right h

/-- The factor at a mark that is not split. -/
theorem fac_mul {w v : Word} (hw : w.ordered) {s : Side} {i : ℕ} (h : position w s i ≠ 0)
    (hns : ∀ j, position w s j = position w s i → position v s j = position v s i) :
    position v s i = fac w v (realPt (position w s i)) * position w s i := by
  have ha : atSite w (realPt (position w s i)) := ⟨(s, i), h, rfl⟩
  have h2 := siteOf_spec ha
  rw [fac_of ha]
  generalize siteOf w (realPt (position w s i)) = q at h2
  obtain ⟨s', j⟩ := q
  have he := realPt_inj h2.2
  have h3 : s = s' := same_side hw h he.symm
  subst h3
  simp only at h2 he ⊢
  rw [← hns j he, he, div_mul_cancel₀ _ h]

theorem fac_pos {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h0 : ∀ s i, position w s i = 0 ↔ position v s i = 0) (p : Sph) : 0 < fac w v p := by
  by_cases h : atSite w p
  · rw [fac_of h]
    have h1 := (siteOf_spec h).1
    generalize siteOf w p = q at h1
    obtain ⟨s, i⟩ := q
    have h2 := (h0 _ _).not.1 h1
    have h3 : 0 < s.sign * position w s i := position_ray hw h1
    have h4 : 0 < s.sign * position v s i := position_ray hv h2
    have := div_pos h4 h3
    rwa [mul_div_mul_left] at this
    cases s <;> simp [Side.sign]
  · rw [fac_of_not h]; exact one_pos

theorem fac_tendsto {w : Word} {v : ℕ → Word}
    (h : ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i))) (p : Sph) :
    Tendsto (fun n => fac w (v n) p) atTop (𝓝 1) := by
  by_cases ha : atSite w p
  · simp only [fac_of ha]
    have := (h (siteOf w p).1 (siteOf w p).2).div_const (position w (siteOf w p).1 (siteOf w p).2)
    rwa [div_self (siteOf_spec ha).1] at this
  · simp only [fac_of_not ha]
    exact tendsto_const_nhds

/-- All positions converge uniformly. -/
theorem unif_position {w : Word} {v : ℕ → Word}
    (hsnd : ∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd)
    (h : ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s i, |position (v n) s i - position w s i| < ε := by
  have h1 : ∀ s, ∀ᶠ n in atTop, ∀ i ∈ Finset.range (w.atSide s).length,
      |position (v n) s i - position w s i| < ε := fun s => by
    rw [Filter.eventually_all_finset]
    intro i _
    have := Metric.tendsto_nhds.1 (h s i) ε hε
    simpa [Real.dist_eq] using this
  filter_upwards [h1 .left, h1 .right] with n hl hr s i
  have hlen : ((v n).atSide s).length = (w.atSide s).length := by
    have := congrArg List.length (hsnd n s)
    simpa using this
  by_cases hi : i < (w.atSide s).length
  · cases s
    · exact hl i (Finset.mem_range.2 hi)
    · exact hr i (Finset.mem_range.2 hi)
  · rw [position_ge w s (not_lt.1 hi), position_ge (v n) s (hlen ▸ not_lt.1 hi)]
    simpa using hε

theorem position_wdil (a : ℝ) (w : Word) (s : Side) (i : ℕ) :
    position (N61_1.wdil a w) s i = a * position w s i := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map fun p => (a * p.1, p.2) := by
    cases s <;> rfl
  unfold position
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (w.atSide s)[i]? <;> simp

theorem snd_wdil (a : ℝ) (w : Word) (s : Side) :
    ((N61_1.wdil a w).atSide s).map Prod.snd = (w.atSide s).map Prod.snd := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map fun p => (a * p.1, p.2) := by
    cases s <;> rfl
  rw [e, List.map_map]; rfl

theorem cum_of_ready {w : Word} (hw : w.ready) (s : Side) : -2 < w.cum s 0 := by
  have h := hw.2
  simp only [InteractingSLE.ForceWord.ThresholdCondition, not_or, not_le] at h
  cases s
  · refine h.1.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.atSide, abs_nonpos_iff]
    rfl
  · refine h.2.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.atSide, abs_nonpos_iff]
    rfl

theorem ready_wdil {a : ℝ} (ha : 0 < a) {w : Word} (hw : w.ready) : (N61_1.wdil a w).ready :=
  N61_1.ready_of (N61_1.ordered_wdil ha hw.1) fun s => by
    rw [N61_1.cum_wdil_zero ha]
    exact cum_of_ready hw s

theorem limited_of {w : Word} : ∃ B, 0 < B ∧ ∀ v : Word,
    (∀ s, (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd) →
      v.limited (w.left.length + w.right.length) B := by
  refine ⟨((w.left ++ w.right).map fun p => |p.2|).sum + 1, ?_, fun v hv => ⟨?_, ?_⟩⟩
  · have : 0 ≤ ((w.left ++ w.right).map fun p => |p.2|).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    linarith
  · have h1 := congrArg List.length (hv .left)
    have h2 := congrArg List.length (hv .right)
    simp only [List.length_map] at h1 h2
    exact (by rw [show v.left.length = w.left.length from h1,
      show v.right.length = w.right.length from h2])
  · intro s m hm
    have h1 : m.2 ∈ (w.atSide s).map Prod.snd := by
      rw [← hv s]; exact List.mem_map.2 ⟨m, hm, rfl⟩
    obtain ⟨p, hp, hpm⟩ := List.mem_map.1 h1
    have hp' : p ∈ w.left ++ w.right := by
      cases s
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ hp
    have h2 : |p.2| ≤ ((w.left ++ w.right).map fun p => |p.2|).sum := by
      refine List.single_le_sum ?_ _ (List.mem_map.2 ⟨p, hp', rfl⟩)
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    rw [← hpm]; linarith

end IGBlueprint.Lib.N8_1Fin
