import IGBlueprint.Lib.N4_5X
import InteractingSLE.Frozen.Spec.IsFilling
import InteractingSLE.Spec.Supplement.BHMeanReal

/-!
# Node 4.5, the frozen value: the pocket stays off the hull before closing

Conditions (F3) and (F4) of the flow data, reduced to one geometric fact: a real ray `Q` from a point
`x` of the gap misses the trace up to time `s`.

* `isPreconnected_out`: `{z ∈ ℍ : ‖z‖ > R}` is preconnected.
* `subset_compl_filling`: an unbounded preconnected subset of `ℍ` off a bounded set `A` lies
  off the filling of `A`.
* `notMem_closure_filling`: if a closed convex unbounded real set `Q ∋ x` misses the compact set
  `A`, then `x` is not in the closure of the filling of `A` (if the filling lies in `ℍ`).
* `pocket_off_hull`: a preconnected set off `A` with a point near `x` lies off the filling (F3).
* `base_tendsto`: the argument of `g_s'` vanishes at a real point whose image is off the closed
  hull (F4), from Leo's `tendsto_im_logDerivFwd_of_notMem_closure`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex Bornology

namespace IGBlueprint.Lib.N4_5ZA

local notation "QH" => QuantumZipper.H

theorem isPreconnected_out (R : ℝ) : IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  set R' := max R 0
  have himg : {z : ℂ | 0 < z.im ∧ R < ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) ''
        (Ioi R' ×ˢ Ioo 0 Real.pi) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz0 : z ≠ 0 := fun h => by simp [h] at h1
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      refine ⟨(‖z‖, Complex.arg z), ⟨max_lt h2 hpos, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
      · exact lt_of_le_of_ne (Complex.arg_le_pi z) fun h =>
          (Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')).ne h
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθ1⟩, rfl⟩
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
      refine ⟨?_, ?_⟩
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1)
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0]
        exact lt_of_le_of_lt (le_max_left _ _) hr
  rw [himg]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by fun_prop)

theorem exists_large {T : Set ℂ} (hT : ¬ IsBounded T) (R : ℝ) : ∃ t ∈ T, R < ‖t‖ := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  exact hT (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)

/-- **An unbounded preconnected set off `A` lies off the filling of `A`.** -/
theorem subset_compl_filling {K A T : Set ℂ} (hA : IsBounded A) (hK : InteractingSLE.IsFilling K A)
    (hT : IsPreconnected T) (hTH : T ⊆ QH) (hTA : Disjoint T A) (hTu : ¬ IsBounded T) :
    T ⊆ QH \ K := by
  obtain ⟨⟨z₀, hz₀, hC⟩, hCu⟩ := hK
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.1 hA)
  set O := {z : ℂ | 0 < z.im ∧ R < ‖z‖}
  have hO : O ⊆ QH \ A := fun z hz => ⟨hz.1, fun hzA => by linarith [hR z hzA, hz.2]⟩
  obtain ⟨t, htT, ht⟩ := exists_large hTu R
  obtain ⟨c, hcC, hc⟩ := exists_large hCu R
  have hcO : c ∈ O := ⟨(hC ▸ hcC : c ∈ connectedComponentIn (QH \ A) z₀) |>
    fun h => (connectedComponentIn_subset _ _ h).1, hc⟩
  have htO : t ∈ O := ⟨hTH htT, ht⟩
  have hc' : connectedComponentIn (QH \ A) c = QH \ K := by
    rw [← hC]; exact (connectedComponentIn_eq (hC ▸ hcC)).symm
  have hOC : O ⊆ QH \ K := hc' ▸ (isPreconnected_out R).subset_connectedComponentIn hcO hO
  have hTsub : T ⊆ QH \ A := fun z hz => ⟨hTH hz, fun hzA => hTA.ne_of_mem hz hzA rfl⟩
  have ht' : connectedComponentIn (QH \ A) t = QH \ K := by
    rw [← hc']
    exact (connectedComponentIn_eq (hc'.symm ▸ hOC htO)).symm
  exact ht' ▸ hT.subset_connectedComponentIn htT hTsub

/-- **A real point on a ray missing `A` is off the closure of the filling.** -/
theorem notMem_closure_filling {K A Q : Set ℂ} (hA : IsCompact A)
    (hK : InteractingSLE.IsFilling K A) (hKH : K ⊆ QH) (hQc : Convex ℝ Q) (hQcl : IsClosed Q)
    (hQu : ¬ IsBounded Q) (hQR : ∀ q ∈ Q, q.im = 0) (hAQ : Disjoint A Q) {x : ℂ} (hx : x ∈ Q) :
    ∃ δ > 0, ball x δ ∩ K = ∅ := by
  obtain ⟨δ, hδ, hdis⟩ := hAQ.exists_thickenings hA hQcl
  set T := thickening δ Q ∩ QH
  have hTA : Disjoint T A := by
    refine Disjoint.mono_left inter_subset_left ?_
    exact (hdis.mono_left (self_subset_thickening hδ A)).symm
  have hTu : ¬ IsBounded T := by
    intro hb
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
    refine hQu (isBounded_iff_forall_norm_le.2 ⟨M + δ / 2, fun q hq => ?_⟩)
    have hmem : q + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ T := by
      refine ⟨mem_thickening_iff.2 ⟨q, hq, ?_⟩, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · show 0 < (q + ((δ / 2 : ℝ) : ℂ) * Complex.I).im
        simp [hQR q hq]; linarith
    have h1 := hM _ hmem
    have h2 : ‖q‖ ≤ ‖q + ((δ / 2 : ℝ) : ℂ) * Complex.I‖ + δ / 2 := by
      calc ‖q‖ = ‖(q + ((δ / 2 : ℝ) : ℂ) * Complex.I) - ((δ / 2 : ℝ) : ℂ) * Complex.I‖ := by
            ring_nf
        _ ≤ ‖q + ((δ / 2 : ℝ) : ℂ) * Complex.I‖ + ‖((δ / 2 : ℝ) : ℂ) * Complex.I‖ :=
            norm_sub_le _ _
        _ = ‖q + ((δ / 2 : ℝ) : ℂ) * Complex.I‖ + δ / 2 := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith)]
    linarith
  have hTsub := subset_compl_filling hA.isBounded hK
    ((hQc.thickening δ).inter (convex_halfSpace_im_gt 0)).isPreconnected inter_subset_right hTA hTu
  refine ⟨δ, hδ, eq_empty_iff_forall_notMem.2 fun z hz => ?_⟩
  have hzT : z ∈ T := ⟨mem_thickening_iff.2 ⟨x, hx, hz.1⟩, hKH hz.2⟩
  exact (hTsub hzT).2 hz.2

theorem notMem_closure_of_ball {K : Set ℂ} {x : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : ball x δ ∩ K = ∅) :
    x ∉ closure K := fun hx => by
  obtain ⟨y, hy, hyK⟩ := Metric.mem_closure_iff.1 hx δ hδ
  exact (eq_empty_iff_forall_notMem.1 h) y ⟨by rw [mem_ball, dist_comm]; exact hyK, hy⟩

/-- **(F3): the pocket off the filling.** A preconnected set `D ⊆ ℍ` off `A`, with points tending
to a point `x` whose small balls miss the filling `K`, lies off `K`. -/
theorem pocket_off_hull {K A D : Set ℂ} (hK : InteractingSLE.IsFilling K A) (hD : IsPreconnected D)
    (hDH : D ⊆ QH) (hDA : Disjoint D A) {x : ℂ} {δ : ℝ} (hδ : 0 < δ) (hball : ball x δ ∩ K = ∅)
    (hxD : x ∈ closure D) : D ⊆ QH \ K := by
  obtain ⟨⟨z₀, hz₀, hC⟩, -⟩ := hK
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 hxD δ hδ
  have hdK : d ∉ K := fun h => (eq_empty_iff_forall_notMem.1 hball) d
    ⟨by rw [mem_ball, dist_comm]; exact hd, h⟩
  have hdC : d ∈ connectedComponentIn (QH \ A) z₀ := hC ▸ ⟨hDH hdD, hdK⟩
  have hDsub : D ⊆ QH \ A := fun z hz => ⟨hDH hz, fun hzA => hDA.ne_of_mem hz hzA rfl⟩
  rw [← hC, connectedComponentIn_eq hdC]
  exact hD.subset_connectedComponentIn hdD hDsub

/-- **(F4): the base point.** -/
theorem base_tendsto {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    {φ : ℂ → ℂ} (hφH : MapsTo φ QH QH) {x₀ y : ℝ} (hφ : Tendsto φ (𝓝[QH] (x₀ : ℂ)) (𝓝 (y : ℂ)))
    (hy : (y : ℂ) ∉ closure (QuantumZipper.fwdHull W s)) :
    Tendsto (fun z => (QuantumZipper.logDerivFwd W s (φ z)).im) (𝓝[QH] (x₀ : ℂ)) (𝓝 0) := by
  have h1 := InteractingSLE.Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0 hs hy
  have h2 : Tendsto φ (𝓝[QH] (x₀ : ℂ)) (𝓝[QH] (y : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hφ, eventually_nhdsWithin_of_forall fun z hz => hφH hz⟩
  exact h1.comp h2

end IGBlueprint.Lib.N4_5ZA
