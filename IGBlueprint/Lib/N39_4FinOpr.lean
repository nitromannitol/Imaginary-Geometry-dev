import IGBlueprint.Lib.N39_4FinPnt
import IGBlueprint.Lib.N39_3FinOp
import IGBlueprint.Lib.N39_3FinTrc

/-!
# Node 39.4: the cut deviation as an operator

`IsDev C hr T`: `T` is the operator `u ↦ χ (u - mn u)` between the energy spaces of `U` and of the ring. `dev_total`: over disjoint rings the norms
add up to a bounded operator. `trc`: on the vectors which are harmonic in the ring, `T` has a bounded Hilbert and Schmidt norm.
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

theorem mn_add (hr : 0 < r) {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) : C.mn x r (fun z => u z + v z) = C.mn x r u + C.mn x r v := by
  unfold mn
  rw [← add_div, ← integral_add (C.at_mul_int hr hu) (C.at_mul_int hr hv)]
  simp only [add_mul]

theorem mn_smul (c : ℝ) (u : ℂ → ℝ) : C.mn x r (fun z => c * u z) = c * C.mn x r u := by
  unfold mn
  rw [← mul_div_assoc, ← integral_const_mul c]
  simp only [mul_assoc]

/-- The deviation, as a linear map. -/
def devL (U : Window) (x : ℂ) (hr : 0 < r) : zsSub (U : Set ℂ) →ₗ[ℝ] zsSub (A.atScale x r : Set ℂ) where
  toFun u := ⟨C.dev x r u.1, C.dev_zs hr u.2.1⟩
  map_add' u v := Subtype.ext (funext fun z => by
    change C.at' x r z * (u.1 z + v.1 z - C.mn x r (fun z => u.1 z + v.1 z)) = C.at' x r z * (u.1 z - _) + C.at' x r z * (v.1 z - _)
    rw [C.mn_add hr u.2.1.continuous v.2.1.continuous]; ring)
  map_smul' c u := Subtype.ext (funext fun z => by
    change C.at' x r z * (c * u.1 z - C.mn x r (fun z => c * u.1 z)) = c * (C.at' x r z * (u.1 z - _))
    rw [C.mn_smul]; ring)

/-- The operator of the deviation. -/
def IsDev (hr : 0 < r) (T : EH U →L[ℝ] EH (A.atScale x r)) : Prop :=
  ∀ u : zsSub (U : Set ℂ), T (gradLin U u) = gradLin (A.atScale x r) (C.devL U x hr u)

theorem dev_norm (hr : 0 < r) (u : zsSub (U : Set ℂ)) : ‖gradLin (A.atScale x r) (C.devL U x hr u)‖ ^ 2 ≤
    (2 * π)⁻¹ * (C.c₂ * ∫ z in C.ring x r, ‖fderiv ℝ u.1 z‖ ^ 2) := by
  rw [lin_norm]
  exact mul_le_mul_of_nonneg_left (C.dev_energy hr u.2.1) (by positivity)

theorem exists_dev (U : Window) (x : ℂ) (hr : 0 < r) : ∃ T : EH U →L[ℝ] EH (A.atScale x r), C.IsDev hr T := by
  have h1 : ∀ u, ‖(gradLin (A.atScale x r)).comp (C.devL U x hr) u‖ ≤ √C.c₂ * ‖gradLin U u‖ := by
    intro u
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt C.c₂_nonneg, lin_norm]
    refine (C.dev_norm hr u).trans ?_
    have h2 : ∫ z in C.ring x r, ‖fderiv ℝ u.1 z‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ u.1 z‖ ^ 2 :=
      setIntegral_le_integral (integrable_norm_fderiv_sq (u.2.1.of_le (by simp)) u.2.2.1) (.of_forall fun _ => sq_nonneg _)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) C.c₂_nonneg
  exact ⟨((gradLin _).comp (C.devL U x hr)).extendOfNorm (gradLin U), fun u => LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨_, h1⟩ u⟩

/-- **Disjoint rings.** -/
theorem dev_total {N : ℕ} {x : ℂ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (hd : Pairwise fun i j => Disjoint (points (A.atScale x (r i))) (points (A.atScale x (r j))))
    {T : ∀ j, EH U →L[ℝ] EH (A.atScale x (r j))} (hT : ∀ j, C.IsDev (hr j) (T j)) (v : EH U) : ∑ j, ‖T j v‖ ^ 2 ≤ C.c₂ * ‖v‖ ^ 2 := by
  refine (denseRange_gradLin U).induction_on (p := fun v => ∑ j, ‖T j v‖ ^ 2 ≤ C.c₂ * ‖v‖ ^ 2) v (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  simp only [hT _ u]
  refine (Finset.sum_le_sum fun j _ => C.dev_norm (hr j) u).trans ?_
  have hi : Integrable fun z => ‖fderiv ℝ u.1 z‖ ^ 2 := integrable_norm_fderiv_sq (u.2.1.of_le (by simp)) u.2.2.1
  have h1 : ∑ j, ∫ z in C.ring x (r j), ‖fderiv ℝ u.1 z‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ u.1 z‖ ^ 2 := by
    rw [← integral_iUnion_fintype (fun j => C.ring_meas) (fun i j hij => (hd hij).mono (C.ring_window (hr i)) (C.ring_window (hr j)))
      fun j => hi.integrableOn]
    exact setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)
  rw [← Finset.mul_sum, ← Finset.mul_sum, lin_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) C.c₂_nonneg

/-- The vector of the mean. -/
theorem exists_mean (hU : Bornology.IsBounded (points U)) (x : ℂ) (hr : 0 < r) :
    ∃ v : EH U, ∀ u : zsSub (U : Set ℂ), ⟪v, gradLin U u⟫ = C.mn x r u.1 := by
  obtain ⟨P, hP, hPu⟩ := poinc hU
  have hI := C.pos
  let l : zsSub (U : Set ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => C.mn x r u.1
      map_add' := fun u v => C.mn_add hr u.2.1.continuous v.2.1.continuous
      map_smul' := fun c u => C.mn_smul c u.1 }
  have hχ : MemLp (C.at' x r) 2 := (C.at_smooth x r).continuous.memLp_of_hasCompactSupport (C.at_compact hr)
  set k := ‖hχ.toLp _‖ / (r ^ 2 * ∫ z, C.χ z) with hk
  have hk0 : 0 ≤ k := by positivity
  have h1 : ∀ u, ‖l u‖ ≤ k * √(P * (2 * π)) * ‖gradLin U u‖ := by
    intro u
    have hu := zs_memLp u.2
    have h2 : ∫ z, u.1 z * C.at' x r z = ⟪hχ.toLp _, hu.toLp _⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hχ.coeFn_toLp, hu.coeFn_toLp] with z h3 h4
      rw [h3, h4, RCLike.inner_apply, conj_trivial]
    have h3 : ‖hu.toLp _‖ ≤ √(P * (2 * π)) * ‖gradLin U u‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), ← int_sq_eq, lin_norm]
      refine (hPu _ u.2).trans (le_of_eq ?_)
      field_simp
    change ‖C.mn x r u.1‖ ≤ _
    rw [mn, h2, norm_div, Real.norm_of_nonneg (show 0 ≤ r ^ 2 * ∫ z, C.χ z by positivity), div_le_iff₀ (by positivity)]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (le_of_eq ?_))
    rw [hk]; field_simp
  let L : EH U →L[ℝ] ℝ := l.extendOfNorm (gradLin U)
  have hL : ∀ u, L (gradLin U u) = C.mn x r u.1 := fun u => LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨_, h1⟩ u
  exact ⟨(InnerProductSpace.toDual ℝ (EH U)).symm L, fun u => by rw [InnerProductSpace.toDual_symm_apply, hL]⟩

end Cut

/-- **Removing one dimension.** -/
theorem proj_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : Submodule ℝ H) [M.HasOrthogonalProjection] (v : H)
    (M₀ : Submodule ℝ H) [M₀.HasOrthogonalProjection] (hM₀ : ∀ y, y ∈ M₀ ↔ y ∈ M ∧ ⟪v, y⟫ = 0) :
    ∃ e ∈ M, ‖e‖ ≤ 1 ∧ ∀ x, ‖M.starProjection x‖ ^ 2 ≤ ‖M₀.starProjection x‖ ^ 2 + ⟪x, e⟫ ^ 2 := by
  set q := M.starProjection v with hq
  have hqM : q ∈ M := Submodule.starProjection_apply_mem _ _
  have hinn : ∀ x, ∀ y ∈ M, ⟪M.starProjection x, y⟫ = ⟪x, y⟫ := fun x y hy => by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy]
  by_cases h0 : q = 0
  · refine ⟨0, M.zero_mem, by simp, fun x => ?_⟩
    have h1 : M.starProjection x ∈ M₀ := (hM₀ _).2 ⟨Submodule.starProjection_apply_mem _ _, by
      rw [← hinn v _ (Submodule.starProjection_apply_mem _ _), ← hq, h0, inner_zero_left]⟩
    have h2 : M₀.starProjection x = M.starProjection x := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero h1 fun y hy => ?_
      rw [inner_sub_left, hinn x y ((hM₀ y).1 hy).1, sub_self]
    rw [h2, inner_zero_right]; simp
  have hn : 0 < ‖q‖ := norm_pos_iff.2 h0
  set e := ‖q‖⁻¹ • q with he
  have heM : e ∈ M := M.smul_mem _ hqM
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hen, one_pow]
  refine ⟨e, heM, hen.le, fun x => ?_⟩
  set y := M.starProjection x with hy
  have hyM : y ∈ M := Submodule.starProjection_apply_mem _ _
  set y' := y - ⟪y, e⟫ • e with hy'
  have hy'e : ⟪e, y'⟫ = 0 := by rw [hy', inner_sub_right, real_inner_smul_right, hee, mul_one, real_inner_comm, sub_self]
  have h1 : y' ∈ M₀ := (hM₀ _).2 ⟨M.sub_mem hyM (M.smul_mem _ heM), by
    have h2 : y' ∈ M := M.sub_mem hyM (M.smul_mem _ heM)
    rw [← hinn v _ h2, ← hq]
    have h3 : ⟪e, y'⟫ = ‖q‖⁻¹ * ⟪q, y'⟫ := real_inner_smul_left _ _ _
    rw [hy'e] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (inv_ne_zero hn.ne')⟩
  have h2 : M₀.starProjection x = y' := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero h1 fun z hz => ?_
    have h3 := (hM₀ z).1 hz
    have h4 : ⟪e, z⟫ = 0 := by rw [he, real_inner_smul_left, hq, hinn v z h3.1, h3.2, mul_zero]
    rw [inner_sub_left, hy', inner_sub_left, real_inner_smul_left, h4, mul_zero, sub_zero, hy, hinn x z h3.1, sub_self]
  have h5 : y = y' + ⟪y, e⟫ • e := by rw [hy']; abel
  have h6 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + ⟪y, e⟫ ^ 2 := by
    have h7 : ⟪y', e⟫ = 0 := by rw [real_inner_comm]; exact hy'e
    conv_lhs => rw [h5]
    rw [norm_add_sq_real, real_inner_smul_right, h7, norm_smul, hen, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [h2, h6, hy, hinn x e heM]

end IGBlueprint.Lib.N39_4Fin
