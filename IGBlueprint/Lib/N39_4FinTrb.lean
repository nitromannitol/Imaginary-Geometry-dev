import IGBlueprint.Lib.N39_4FinTra

/-!
# Node 39.4: the trace of the harmonic part, conclusion

`trc0`: the operator of the deviation has a bounded Hilbert and Schmidt norm on the harmonic vectors of mean zero. `trc`: the same on all
harmonic vectors, for the projections of the adjoint vectors. `adj_total`: the adjoint operators of disjoint rings add up to a bounded one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace InnerProduct

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin
open IGBlueprint.Lib.N25_2 (integrable_norm_fderiv_sq)

variable {U W : Window}

namespace Cut

variable {V A : RingDomain} (C : Cut V A) {x : ℂ} {r : ℝ}

theorem trc0 (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) (hr : 0 < r)
    (hO : points (A.atScale x r) ∩ points U ⊆ points W) {T : EH U →L[ℝ] EH (A.atScale x r)} (hT : C.IsDev hr T) {v : EH U}
    (hv : ∀ u : zsSub (U : Set ℂ), ⟪v, gradLin U u⟫ = C.mn x r u.1) {n : ℕ} {e : Fin n → EH U} (he : Orthonormal ℝ e)
    (heM : ∀ l, e l ∈ (sub hW)ᗮ) (hev : ∀ l, ⟪v, e l⟫ = 0) : ∑ l, ‖T (e l)‖ ^ 2 ≤ C.c₄ := by
  have hχ := C.at_smooth x r
  have hχc := C.at_compact (x := x) hr
  have hDχ : Continuous (fderiv ℝ (C.at' x r)) := hχ.continuous_fderiv (by simp)
  have hχ2 : smooth fun z => C.at' x r z ^ 2 := hχ.pow 2
  have hs2 : (tsupport fun z => C.at' x r z ^ 2) ⊆ points (A.atScale x r) := (closure_mono fun z (hz : C.at' x r z ^ 2 ≠ 0) (h : C.at' x r z = 0) => hz (by
    rw [h, zero_pow two_ne_zero])).trans (C.at_tsupport hr)
  have hχ2c : HasCompactSupport fun z => C.at' x r z ^ 2 := hχc.mono fun z hz h => hz (by
    change C.at' x r z ^ 2 = 0
    rw [h, zero_pow two_ne_zero])
  obtain ⟨K, hK, hKu⟩ := cut_bd hU hχ2 hχ2c
  set b := r⁻¹ * C.B with hb
  have hgrad := fun z => C.at_grad (x := x) hr z
  have hi : Integrable fun z => ‖fderiv ℝ (C.at' x r) z‖ ^ 2 := integrable_norm_fderiv_sq (hχ.of_le (by simp)) hχc
  set I₀ := ∫ z, ‖fderiv ℝ (C.at' x r) z‖ ^ 2 with hI₀
  have hex : ∀ l, ∃ u : ℕ → zsSub (U : Set ℂ), Tendsto (fun k => gradLin U (u k)) atTop (𝓝 (e l)) := by
    intro l
    obtain ⟨y, hy, hyl⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin U (e l))
    choose u hu using hy
    exact ⟨u, by simpa only [hu] using hyl⟩
  choose u hu using hex
  choose w gh h1 h2 h3 h4 h5 h6 using fun l => lim_rep hU hne hW (heM l) (hu l)
  have hm : ∀ l, Tendsto (fun k => C.mn x r (u l k).1) atTop (𝓝 0) := fun l => by
    have : Tendsto (fun k => ⟪v, gradLin U (u l k)⟫) atTop (𝓝 ⟪v, e l⟫) := tendsto_const_nhds.inner (hu l)
    simpa only [hv, hev] using this
  have hwi : ∀ l, Integrable fun z => w l z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2 := fun l => by
    refine ((h1 l).integrable_sq.mul_const (b ^ 2)).mono' (((h1 l).1.pow 2).mul (hDχ.norm.pow 2).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hgrad z) 2) (sq_nonneg _)
  have hTT : ∑ l, ∫ z, w l z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2 ≤ C.c₃ * I₀ := by
    rw [← integral_finsetSum _ fun l _ => hwi l, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun l _ => hwi l) (hi.const_mul _) ?_
    filter_upwards [ae_all_iff.2 h4, ae_all_iff.2 h5] with y hy hy'
    change ∑ l, w l y ^ 2 * ‖fderiv ℝ (C.at' x r) y‖ ^ 2 ≤ C.c₃ * ‖fderiv ℝ (C.at' x r) y‖ ^ 2
    by_cases hyc : y ∈ tsupport (C.at' x r)
    · rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hyU : y ∈ points U
      · have hyW : y ∈ points W := hO ⟨C.at_tsupport hr hyc, hyU⟩
        have h8 : ∑ l, w l y ^ 2 = ∑ l, gh l y ^ 2 := Finset.sum_congr rfl fun l _ => by rw [hy l hyW]
        rw [h8]
        exact C.vals hU hW hr hO he heM hu hm h1 h2 (fun l => N25_2.continuousOn_of_harmonic (h3 l)) h4 hyU (C.at_closed hr hyc)
      · have h8 : ∑ l, w l y ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by rw [hy' l hyU, zero_pow two_ne_zero]
        rw [h8]; exact C.c₃_nonneg
    · have h9 : ‖fderiv ℝ (C.at' x r) y‖ ^ 2 = 0 := by rw [fderiv_of_notMem_tsupport ℝ hyc, norm_zero, zero_pow two_ne_zero]
      simp only [h9, mul_zero, Finset.sum_const_zero, le_refl]
  have g1 : Tendsto (fun k => ∑ l, ‖T (gradLin U (u l k))‖ ^ 2) atTop (𝓝 (∑ l, ‖T (e l)‖ ^ 2)) :=
    tendsto_finsetSum _ fun l _ => (((T.continuous.tendsto _).comp (hu l)).norm).pow 2
  let E : Fin n → ℕ → ℝ := fun l k => ‖gradLin U (u l k) - e l‖ * (√K * ‖gradLin U (u l k)‖)
  have hE : ∀ l, Tendsto (E l) atTop (𝓝 0) := fun l => by
    have h7 := (tendsto_iff_norm_sub_tendsto_zero.1 (hu l)).mul ((hu l).norm.const_mul (√K))
    rw [zero_mul] at h7
    exact h7
  have g2 : ∀ k, ∑ l, ‖T (gradLin U (u l k))‖ ^ 2 ≤ ∑ l, (2 * (E l k + (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2) +
      2 * b ^ 2 * ∫ z, ((u l k).1 z - w l z) ^ 2)) + 2 * C.mn x r (u l k).1 ^ 2 * ((2 * π)⁻¹ * I₀)) := by
    intro k
    refine Finset.sum_le_sum fun l _ => ?_
    rw [hT]
    refine (C.dev_split hr (u l k)).trans ?_
    have e1 := pair_small hW hO (heM l) hχ2 hs2 (u l k)
    rw [lin_inner]
    have e2 : ‖gradLin U ⟨fun z => C.at' x r z ^ 2 * (u l k).1 z, mul_zs hχ2 (u l k).2⟩‖ ≤ √K * ‖gradLin U (u l k)‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hK.le, lin_norm, lin_norm]
      refine (mul_le_mul_of_nonneg_left (hKu _ (u l k).2) (by positivity)).trans (le_of_eq ?_)
      ring
    have e3 : (2 * π)⁻¹ * ∫ z, gradInner (u l k).1 (fun z => C.at' x r z ^ 2 * (u l k).1 z) z ≤ E l k := by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact e1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)) (by positivity))
    have e4 := sq_le_lim (zs_memLp (u l k).2) (h1 l) (q := fun z => ‖fderiv ℝ (C.at' x r) z‖ ^ 2) (Q := b ^ 2) (fun _ => sq_nonneg _)
      (fun z => pow_le_pow_left₀ (norm_nonneg _) (hgrad z) 2) (hDχ.norm.pow 2)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add e3 (mul_le_mul_of_nonneg_left e4 (by positivity))) zero_le_two) le_rfl
  have g3 : Tendsto (fun k => ∑ l, (2 * (E l k + (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2) +
      2 * b ^ 2 * ∫ z, ((u l k).1 z - w l z) ^ 2)) + 2 * C.mn x r (u l k).1 ^ 2 * ((2 * π)⁻¹ * I₀))) atTop
      (𝓝 (∑ l, (2 * (0 + (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2) + 2 * b ^ 2 * 0)) + 2 * 0 ^ 2 * ((2 * π)⁻¹ * I₀)))) :=
    tendsto_finsetSum _ fun l _ => (((hE l).add ((tendsto_const_nhds.add ((h2 l).const_mul _)).const_mul _)).const_mul 2).add
      ((((hm l).pow 2).const_mul 2).mul_const _)
  refine (le_of_tendsto_of_tendsto' g1 g3 g2).trans ?_
  simp only [mul_zero, add_zero, zero_add, zero_mul, zero_pow two_ne_zero, ← Finset.mul_sum]
  have h7 := hTT.trans (mul_le_mul_of_nonneg_left (C.at_energy hr) C.c₃_nonneg)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 zero_le_two) (show 0 ≤ (2 * π)⁻¹ by positivity)) zero_le_two).trans
    (le_of_eq ?_)
  unfold c₄; ring

/-- **The trace.** -/
theorem trc (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) (hr : 0 < r)
    (hO : points (A.atScale x r) ∩ points U ⊆ points W) {T : EH U →L[ℝ] EH (A.atScale x r)} (hT : C.IsDev hr T)
    {m : ℕ} {b : Fin m → EH (A.atScale x r)} (hb0 : Orthonormal ℝ b) :
    ∑ i, ‖(sub hW)ᗮ.starProjection (ContinuousLinearMap.adjoint T (b i))‖ ^ 2 ≤ C.c₄ + C.c₂ := by
  obtain ⟨v, hv⟩ := C.exists_mean hU x hr
  let M₀ : Submodule ℝ (EH U) := (sub hW)ᗮ ⊓ (Submodule.span ℝ {v})ᗮ
  have : CompleteSpace M₀ := by
    have h1 : IsClosed (M₀ : Set (EH U)) := (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
    exact h1.completeSpace_coe
  have hM₀ : ∀ y, y ∈ M₀ ↔ y ∈ (sub hW)ᗮ ∧ ⟪v, y⟫ = 0 := fun y => by
    rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  obtain ⟨e, heM, hen, he⟩ := proj_one (sub hW)ᗮ v M₀ hM₀
  have hb : ∀ y, ∑ i, ⟪b i, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by
    have h1 := hb0.sum_inner_products_le y (s := Finset.univ)
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hadj : ∀ i y, ⟪ContinuousLinearMap.adjoint T (b i), y⟫ = ⟪b i, T y⟫ := fun i y => ContinuousLinearMap.adjoint_inner_left _ _ _
  refine (Finset.sum_le_sum fun i _ => he _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (hs_le _ _ fun n f hf hfM => ?_) ?_
  · simp only [hadj]
    refine (Finset.sum_le_sum fun l _ => hb (T (f l))).trans ?_
    exact C.trc0 hU hne hW hr hO hT hv hf (fun l => ((hM₀ _).1 (hfM l)).1) fun l => ((hM₀ _).1 (hfM l)).2
  · simp only [hadj]
    refine (hb (T e)).trans ?_
    have h1 := C.dev_total (N := 1) (x := x) (r := fun _ => r) (fun _ => hr) (fun i j hij => absurd (Subsingleton.elim i j) hij) (T := fun _ => T)
      (fun _ => hT) e
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    exact h1.trans (mul_le_of_le_one_right C.c₂_nonneg (pow_le_one₀ (norm_nonneg _) hen))

/-- **The adjoint operators of disjoint rings.** -/
theorem adj_total {N : ℕ} {x : ℂ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (hd : Pairwise fun i j => Disjoint (points (A.atScale x (r i))) (points (A.atScale x (r j))))
    {T : ∀ j, EH U →L[ℝ] EH (A.atScale x (r j))} (hT : ∀ j, C.IsDev (hr j) (T j)) (ρ : ∀ j, EH (A.atScale x (r j))) :
    ‖∑ j, ContinuousLinearMap.adjoint (T j) (ρ j)‖ ^ 2 ≤ C.c₂ * ∑ j, ‖ρ j‖ ^ 2 := by
  set y := ∑ j, ContinuousLinearMap.adjoint (T j) (ρ j) with hy
  have h1 : ‖y‖ ^ 2 = ∑ j, ⟪ρ j, T j y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hy, sum_inner, ← hy]
    exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.adjoint_inner_left _ _ _
  have h2 : ‖y‖ ^ 2 ≤ ∑ j, ‖ρ j‖ * ‖T j y‖ := h1.le.trans (Finset.sum_le_sum fun j _ => real_inner_le_norm _ _)
  have h3 : (‖y‖ ^ 2) ^ 2 ≤ (∑ j, ‖ρ j‖ ^ 2) * (C.c₂ * ‖y‖ ^ 2) :=
    (pow_le_pow_left₀ (sq_nonneg _) h2 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (C.dev_total hr hd hT y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rcases (sq_nonneg ‖y‖).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg C.c₂_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [sq (‖y‖ ^ 2), ← mul_assoc] at h3
    rw [mul_comm]
    exact le_of_mul_le_mul_right h3 h

end Cut

end IGBlueprint.Lib.N39_4Fin
