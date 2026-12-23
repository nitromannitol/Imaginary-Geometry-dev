import IGBlueprint.Lib.N51_2FinGpc
import IGBlueprint.Lib.N51_2FinMap

/-!
# Node 51.2: the exit of a branch after its first visit of a closed part of an arc

`exit_core`: let `E` be a closed part of the arc between `l` and `u`, `A` a measurable set of curves which have met both sides of the
target.  Given that the cut of the branch at its first visit of `E` is in `A`, the branch leaves the disc of radius `M r` afterwards with
probability at most `1/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

/-- The points with a coordinate in `[x, y]`. -/
def arc (χ : SphereMap) (x y : ℝ) : Set Sph := χ ⁻¹' (realPt '' Icc x y)

theorem isClosed_arc {χ : SphereMap} (h : Continuous χ) (x y : ℝ) : IsClosed (arc χ x y) :=
  ((isCompact_Icc.image continuous_realPt).isClosed).preimage h

theorem arc_mono {χ : SphereMap} {x y x' y' : ℝ} (h : x' ≤ x) (h' : y ≤ y') : arc χ x y ⊆ arc χ x' y' :=
  preimage_mono (image_mono (Icc_subset_Icc h h'))

/-- A part of the arc on one side of the target. -/
theorem exit_side (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (w : Word) (χ : SphereMap) (l u r p x₀ : ℝ) (E : Set Sph)
    (A : Set Curve), w.branching K → Coord χ → 0 < r → -r ≤ l → u ≤ r → p ∈ Ioo l u → χ (realPt x₀) = realPt p →
    (∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) → IsClosed E → pt 0 ∉ E → realPt x₀ ∉ E → MeasurableSet A →
    ((E ⊆ arc χ p u ∧ ∀ q ∈ A, ¬ Disjoint q.trace (arc χ l p)) ∨ (E ⊆ arc χ l p ∧ ∀ q ∈ A, ¬ Disjoint q.trace (arc χ p u))) →
    (∀ q ∈ A, realPt x₀ ∉ q.trace) →
    w.field K {g | targetBranch K w (realPt x₀) g ∈ exitIn E A (exitSet χ (M * r))} ≤
      ENNReal.ofReal (1 / 4) * w.field K {g | targetBranch K w (realPt x₀) g ∈ cutIn E A} := by
  obtain ⟨M₁, h1M, hM1⟩ := chart_left h35 hK
  obtain ⟨M₂, h2M, hM2⟩ := chart_right h35 hK
  have hK0 : 0 < K := by linarith [hK.1]
  refine ⟨max M₁ M₂, h1M.trans_le (le_max_left _ _), ?_⟩
  intro w χ l u r p x₀ E A hw hχ hr hl hu hp hxp hsp hE h0 hxE hA hside hAx
  have hreal : realPt p ∈ realPt '' Ioo l u := ⟨p, hp, rfl⟩
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    refine hsp (pt 0) (Or.inl (Or.inl rfl)) ?_
    have : pt 0 = realPt 0 := by simp [realPt]
    rw [this, hxp]; exact hreal
  have hxm : x₀ ∉ w.marks := fun h => hsp _ (Or.inr ⟨x₀, h, rfl⟩) (by rw [hxp]; exact hreal)
  obtain ⟨d₁, d₂, hG, hC, hL, hR⟩ := gap_of hχ hl hu hp hx0 hxp (hsp (pt 0) (Or.inl (Or.inl rfl)))
  set τ := targetMap x₀ with hτ
  have hmτ : Mob τ := N33_1FinBd.mob_target hx0
  set v := w.retarget K x₀ with hv
  have hvl : v.legal := N35_3.sums35 K w hK.1 hw x₀ hx0
  have hsum := tgt_total w K hxm
  have hmarks : ∀ m ∈ v.marks, -d₁ ≤ m ∧ m ≤ d₂ := fun m hm => hC m (hsp _ (tgt_mark w K hw.1.1 hx0 hm))
  have hvL : ∀ i, -d₁ ≤ v.xL i := fun i => (hmarks _ (Or.inr (Or.inl ⟨i, rfl⟩))).1
  have hvR : ∀ i, v.xR i ≤ d₂ := fun i => (hmarks _ (Or.inr (Or.inr ⟨i, rfl⟩))).2
  have hE' : IsClosed (τ ⁻¹' E) := hE.preimage hmτ.cont
  have hτ0 : τ (pt 0) = pt 0 := by
    have h1 : pt 0 = realPt 0 := by simp [realPt]
    rw [h1, hτ, target_real (by simpa using hx0)]
    simp [realPt]
  have h0' : pt 0 ∉ τ ⁻¹' E := by rw [mem_preimage, hτ0]; exact h0
  have hmm : Measurable fun q : Curve => q.map τ := N61_1.measurable_cmap hmτ.cont
  have hA' : MeasurableSet ((fun q : Curve => q.map τ) ⁻¹' A) := hmm hA
  -- a point of the arc is a real point of the chart
  have hreal' : ∀ q, ∀ y ∈ Icc l u, χ (τ q) = realPt y → y ≠ p → ∃ s, q = realPt s := by
    intro q y hy hq hyp
    have h1 := gap_of (l := l) hχ hl hu hp hx0 hxp (hsp (pt 0) (Or.inl (Or.inl rfl)))
    obtain ⟨p', c, s₀, hc, h2, h3⟩ := chart_form hχ hx0
    obtain rfl : p = p' := Complex.ofReal_injective (OnePoint.coe_injective (hxp.symm.trans h2))
    refine ⟨s₀ + c / (p - y), (hχ.mob.comp hmτ).bij.1 ?_⟩
    have hne : p - y ≠ 0 := sub_ne_zero.2 hyp.symm
    show χ (τ q) = χ (τ (realPt _))
    rw [hq, h3 _ (by have : c / (p - y) ≠ 0 := div_ne_zero hc.ne' hne
                     intro h; exact this (by linarith))]
    congr 1
    rw [add_sub_cancel_left]
    field_simp; ring
  have hEp : ∀ q ∈ τ ⁻¹' E, χ (τ q) ≠ realPt p := fun q hq h => hxE (by
    have : τ q = realPt x₀ := hχ.mob.bij.1 (h.trans hxp.symm)
    rw [← this]; exact hq)
  have hmt : ∀ q : Curve, ∀ z ∈ (q.map τ).trace, ∃ z' ∈ q.trace, τ z' = z := fun q z hz => by
    rw [N54_1Fin.trace_map_on hmτ.cont.continuousOn] at hz; exact hz
  -- the estimate in the chart
  have key : chordal K v (exitIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A) (exitSet (χ ∘ τ) (max M₁ M₂ * r))) ≤
      ENNReal.ofReal (1 / 4) * chordal K v (cutIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A)) := by
    have hmono : ∀ M ≤ max M₁ M₂, exitIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A) (exitSet (χ ∘ τ) (max M₁ M₂ * r)) ⊆
        exitIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A) (exitSet (χ ∘ τ) (M * r)) := by
      rintro M hM c ⟨h1, t, ht, h2⟩
      exact ⟨h1, t, ht, fun h3 => h2 (image_mono (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hM hr.le)) h3)⟩
    rcases hside with ⟨hEs, hAs⟩ | ⟨hEs, hAs⟩
    · refine (measure_mono (hmono M₁ (le_max_left _ _))).trans
        (hM1 v (χ ∘ τ) d₁ d₂ r p _ _ hvl hsum (N6_3.total_gt hvl _) (N6_3.total_gt hvl _) hr hG hvL hvR hE' ?_ h0' hA' ?_)
      · intro q hq
        obtain ⟨y, hy, h1⟩ := hEs hq
        have hyp : y ≠ p := fun h => hEp q hq (by rw [← h1, h])
        obtain ⟨s, rfl⟩ := hreal' q y ⟨hp.1.le.trans hy.1, hy.2⟩ h1.symm hyp
        exact ⟨s, hL s y ⟨lt_of_le_of_ne hy.1 hyp.symm, hy.2⟩ h1.symm, rfl⟩
      · intro q hq
        obtain ⟨z, hz, y, hy, h1⟩ := not_disjoint_iff.1 (hAs _ hq)
        obtain ⟨z', hz', rfl⟩ := hmt q z hz
        have hyp : y ≠ p := fun h => hAx _ hq (by
          have : τ z' = realPt x₀ := hχ.mob.bij.1 (by rw [← h1, h, hxp])
          rw [← this]; exact hz)
        obtain ⟨s, rfl⟩ := hreal' z' y ⟨hy.1, hy.2.trans hp.2.le⟩ h1.symm hyp
        exact ⟨s, hR s y ⟨hy.1, lt_of_le_of_ne hy.2 hyp⟩ h1.symm, hz'⟩
    · refine (measure_mono (hmono M₂ (le_max_right _ _))).trans
        (hM2 v (χ ∘ τ) d₁ d₂ r p _ _ hvl hsum (N6_3.total_gt hvl _) (N6_3.total_gt hvl _) hr hG hvL hvR hE' ?_ h0' hA' ?_)
      · intro q hq
        obtain ⟨y, hy, h1⟩ := hEs hq
        have hyp : y ≠ p := fun h => hEp q hq (by rw [← h1, h])
        obtain ⟨s, rfl⟩ := hreal' q y ⟨hy.1, hy.2.trans hp.2.le⟩ h1.symm hyp
        exact ⟨s, hR s y ⟨hy.1, lt_of_le_of_ne hy.2 hyp⟩ h1.symm, rfl⟩
      · intro q hq
        obtain ⟨z, hz, y, hy, h1⟩ := not_disjoint_iff.1 (hAs _ hq)
        obtain ⟨z', hz', rfl⟩ := hmt q z hz
        have hyp : y ≠ p := fun h => hAx _ hq (by
          have : τ z' = realPt x₀ := hχ.mob.bij.1 (by rw [← h1, h, hxp])
          rw [← this]; exact hz)
        obtain ⟨s, rfl⟩ := hreal' z' y ⟨hp.1.le.trans hy.1, hy.2⟩ h1.symm hyp
        exact ⟨s, hL s y ⟨lt_of_le_of_ne hy.1 hyp.symm, hy.2⟩ h1.symm, hz'⟩
  -- back to the field
  have hG0 := N7_4Fin.meas_graph hK0 hvl.1
  have hTF := N33_1FinBd.measurable_targetField (K := K) hx0
  have hcm : MeasurableSet (cutIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A)) :=
    (setStop_valid hE').1.inter ((setStop_valid hE').2.1 hA')
  have hlaw : chordal K v = (w.field K).map fun g => graphPath K v (targetField K x₀ g) := by
    rw [← N7_4Fin.chordal_map hK0 hvl.1, ← N49_3Fin.target_law hK0 hw.1.1 hx0, Measure.map_map hG0 hTF]
    rfl
  have hGm : Measurable fun g => graphPath K v (targetField K x₀ g) := hG0.comp hTF
  rw [hlaw, Measure.map_apply hGm hcm] at key
  have e1 : {g | targetBranch K w (realPt x₀) g ∈ cutIn E A} =
      (fun g => graphPath K v (targetField K x₀ g)) ⁻¹' (cutIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A)) := by
    ext g
    show targetBranch K w (realPt x₀) g ∈ cutIn E A ↔
      graphPath K v (targetField K x₀ g) ∈ cutIn (τ ⁻¹' E) ((fun q : Curve => q.map τ) ⁻¹' A)
    rw [branch_real K w hx0]
    exact cutIn_map hmτ.cont hE A
  rw [e1]
  refine le_trans (le_trans (measure_mono ?_) (Measure.le_map_apply hGm.aemeasurable _)) key
  intro g hg
  have h2 : targetBranch K w (realPt x₀) g ∈ exitIn E A (exitSet χ (max M₁ M₂ * r)) := hg
  rw [branch_real K w hx0] at h2
  exact exitIn_map hmτ.cont hE A _ h2

end IGBlueprint.Lib.N51_2Fin
