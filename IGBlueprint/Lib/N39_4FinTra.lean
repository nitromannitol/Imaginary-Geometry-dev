import IGBlueprint.Lib.N39_4FinOpr

/-!
# Node 39.4: the trace of the harmonic part

`vals`: the values of an orthonormal family of harmonic vectors of mean zero at a point of the ring. `dev_split`: the norm of the deviation of one
function. The bounds depend on the cut function only.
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

/-- The constant of the trace. -/
def c₄ : ℝ := 4 * (2 * π)⁻¹ * (C.c₃ * (C.B ^ 2 * (π * C.b ^ 2)))

theorem c₄_nonneg : 0 ≤ C.c₄ := by have := C.c₃_nonneg; unfold c₄; positivity

/-- The sum of the squares of the values. -/
theorem vals (hU : Bornology.IsBounded (points U)) (hW : W ≤ U) (hr : 0 < r) (hO : points (A.atScale x r) ∩ points U ⊆ points W)
    {n : ℕ} {e : Fin n → EH U} (he : Orthonormal ℝ e) (heM : ∀ l, e l ∈ (sub hW)ᗮ) {u : Fin n → ℕ → zsSub (U : Set ℂ)}
    (hu : ∀ l, Tendsto (fun k => gradLin U (u l k)) atTop (𝓝 (e l))) (hm : ∀ l, Tendsto (fun k => C.mn x r (u l k).1) atTop (𝓝 0))
    {w gh : Fin n → ℂ → ℝ} (hw : ∀ l, MemLp (w l) 2) (hlim : ∀ l, Tendsto (fun k => ∫ z, ((u l k).1 z - w l z) ^ 2) atTop (𝓝 0))
    (hgc : ∀ l, ContinuousOn (gh l) (points W)) (hae : ∀ l, ∀ᵐ y, y ∈ points W → w l y = gh l y) {y : ℂ} (hyU : y ∈ points U)
    (hy : r * (C.a + C.κ) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r * (C.b - C.κ)) : ∑ l, gh l y ^ 2 ≤ C.c₃ := by
  set c : Fin n → ℝ := fun l => gh l y with hc
  set S := ∑ l, c l ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let v : ℕ → zsSub (U : Set ℂ) := fun k => ∑ l, c l • u l k
  have hv : ∀ k z, (v k).1 z = ∑ l, c l * (u l k).1 z := fun k z => by
    simp only [v, Submodule.coe_sum, Finset.sum_apply]; rfl
  have h1 : Tendsto (fun k => gradLin U (v k)) atTop (𝓝 (∑ l, c l • e l)) := by
    simp only [v, map_sum, map_smul]
    exact tendsto_finsetSum _ fun l _ => (hu l).const_smul (c l)
  have h2 : ‖∑ l, c l • e l‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [sq]
  have h3 : ∀ k, C.mn x r (v k).1 = ∑ l, c l * C.mn x r (u l k).1 := fun k => by
    have e1 : (v k).1 = fun z => ∑ l, c l * (u l k).1 z := funext (hv k)
    rw [e1, mn]
    simp only [mn, mul_div_assoc', ← integral_const_mul, Finset.sum_mul, ← Finset.sum_div]
    rw [integral_finsetSum _ fun l _ => ?_]
    · simp only [mul_assoc]
    · have := (C.at_mul_int (x := x) hr (u l k).2.1.continuous).const_mul (c l)
      simpa only [mul_assoc] using this
  have hd : ∀ l k, Integrable fun z => ((u l k).1 z - w l z) ^ 2 := fun l k => ((zs_memLp (u l k).2).sub (hw l)).integrable_sq
  have h4 : MemLp (fun z => ∑ l, c l * w l z) 2 := memLp_finsetSum _ fun l _ => (hw l).const_mul (c l)
  have h5 : Tendsto (fun k => ∫ z, ((v k).1 z - ∑ l, c l * w l z) ^ 2) atTop (𝓝 0) := by
    have h6 : Tendsto (fun k => S * ∑ l, ∫ z, ((u l k).1 z - w l z) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun l _ => hlim l).const_mul S
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) h6
    rw [← integral_finsetSum _ fun l _ => hd l k, ← integral_const_mul]
    refine integral_mono (((zs_memLp (v k).2).sub h4).integrable_sq) ((integrable_finsetSum _ fun l _ => hd l k).const_mul S) fun z => ?_
    change ((v k).1 z - ∑ l, c l * w l z) ^ 2 ≤ S * ∑ l, ((u l k).1 z - w l z) ^ 2
    rw [hv, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h7 := C.pt_le hU hW hr hO (e := ∑ l, c l • e l) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (heM l)) h1
    (by simp only [h3]; simpa using tendsto_finsetSum Finset.univ fun l _ => (hm l).const_mul (c l)) h4 h5
    (gh := fun z => ∑ l, c l * gh l z) (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hgc l))
    (by filter_upwards [ae_all_iff.2 hae] with z hz hzW; exact Finset.sum_congr rfl fun l _ => by rw [hz l hzW]) hyU hy
  have h8 : ∑ l, c l * gh l y = S := Finset.sum_congr rfl fun l _ => (sq _).symm
  rw [h2] at h7
  change (∑ l, c l * gh l y) ^ 2 ≤ _ at h7
  rw [h8, sq] at h7
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact C.c₃_nonneg
  · exact le_of_mul_le_mul_right h7 h

/-- One vector. -/
theorem dev_split (hr : 0 < r) (u : zsSub (U : Set ℂ)) : ‖gradLin (A.atScale x r) (C.devL U x hr u)‖ ^ 2 ≤
    2 * (⟪gradLin U u, gradLin U ⟨fun z => C.at' x r z ^ 2 * u.1 z, mul_zs ((C.at_smooth x r).pow 2) u.2⟩⟫ +
      (2 * π)⁻¹ * ∫ z, u.1 z ^ 2 * ‖fderiv ℝ (C.at' x r) z‖ ^ 2) +
    2 * C.mn x r u.1 ^ 2 * ((2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (C.at' x r) z‖ ^ 2) := by
  have hχ := C.at_smooth x r
  have hDχ : Continuous (fderiv ℝ (C.at' x r)) := hχ.continuous_fderiv (by simp)
  have hχu : (fun z => C.at' x r z * u.1 z) ∈ zeroSpace (U : Set ℂ) := mul_zs hχ u.2
  have i1 := integrable_norm_fderiv_sq (hχu.1.of_le (by simp)) hχu.2.1
  have i2 := integrable_norm_fderiv_sq (hχ.of_le (by simp)) (C.at_compact (x := x) hr)
  set m := C.mn x r u.1
  have h1 := cut_en hχ u.2.1 u.2.2.1
  rw [lin_norm, lin_inner, ← mul_add]
  change _ ≤ 2 * ((2 * π)⁻¹ * ((∫ z, gradInner u.1 (fun z => C.at' x r z ^ 2 * u.1 z) z) + _)) + _
  rw [← h1]
  have h2 : ∫ z, ‖fderiv ℝ (C.dev x r u.1) z‖ ^ 2 ≤ 2 * (∫ z, ‖fderiv ℝ (fun z => C.at' x r z * u.1 z) z‖ ^ 2) + 2 * m ^ 2 * ∫ z, ‖fderiv ℝ (C.at' x r) z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i1.const_mul 2).add (i2.const_mul _)) (.of_forall fun z => ?_)
    have e : fderiv ℝ (C.dev x r u.1) z = fderiv ℝ (fun z => C.at' x r z * u.1 z) z - m • fderiv ℝ (C.at' x r) z := by
      have e1 : C.dev x r u.1 = fun z => C.at' x r z * u.1 z - m * C.at' x r z := funext fun z => by unfold dev; ring
      have d1 := (hχu.1.differentiable (by simp) z).hasFDerivAt
      have d2 := ((hχ.differentiable (by simp) z).hasFDerivAt).const_mul m
      rw [e1]; exact (d1.sub d2).fderiv
    change ‖fderiv ℝ (C.dev x r u.1) z‖ ^ 2 ≤ 2 * ‖_‖ ^ 2 + 2 * m ^ 2 * ‖_‖ ^ 2
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ← sq_abs m]
    nlinarith [sq_nonneg (‖fderiv ℝ (fun z => C.at' x r z * u.1 z) z‖ - |m| * ‖fderiv ℝ (C.at' x r) z‖)]
  refine (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 * π)⁻¹ by positivity)).trans (le_of_eq ?_)
  ring

end Cut

end IGBlueprint.Lib.N39_4Fin
