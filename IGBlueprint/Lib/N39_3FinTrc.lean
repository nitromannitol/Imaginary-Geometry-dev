import IGBlueprint.Lib.N39_3FinRep
import IGBlueprint.Lib.N39_3FinBmp

/-!
# Node 39.3: a fork of small cost hardly changes the tests near the obstacle

`traceStep`. The lost variance is the square norm of the projections of the vectors `rz (ψ i)` to the vectors orthogonal to the tests off
`J`. Such a vector `e` pairs with `ψ i` as `χ e` does, where `χ` is a cut function of the plateau; the energy of `χ e` is
`∫ e² |∇χ|²`, and the sum of `e²` over an orthonormal family is bounded by the weight `lam J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_2Fin (mem_base)
open IGBlueprint.Lib.N25_2 (prof integral_prof_one_pos)

variable {D U : Window}

theorem cmb_val {m : ℕ} (ψ : Fin m → Test D) (u : Fin m → ℝ) (x : ℂ) : cmb ψ u x = ∑ i, u i * ψ i x := by
  have h : ∀ s : Finset (Fin m), (∑ i ∈ s, u i • ψ i : Test D) x = ∑ i ∈ s, u i * ψ i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  exact h Finset.univ

theorem rz_cmb {m : ℕ} (hD : ZBAdmissible D) (hne : (points D).Nonempty) (ψ : Fin m → Test D) (u : Fin m → ℝ) :
    rz (cmb ψ u) = ∑ i, u i • rz (ψ i) := by
  refine Subtype.ext (eq_of_mem_gradClosure (rz (cmb ψ u)).2 (∑ i, u i • rz (ψ i)).2 fun f hf => ?_)
  have h1 := rz_inner hD hne (cmb ψ u) ⟨f, hf⟩
  have h2 : ⟪∑ i, u i • rz (ψ i), gradLin D ⟨f, hf⟩⟫ = ∑ i, u i * ∫ x, f x * ψ i x := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (real_inner_smul_left (rz (ψ i)) _ (u i)).trans ?_
    exact congrArg (u i * ·) (rz_inner hD hne (ψ i) ⟨f, hf⟩)
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h3 : ∀ i, Integrable fun x => f x * ψ i x := fun i =>
    (hf.1.continuous.mul (ψ i).continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h3 i).const_mul (u i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change f x * cmb ψ u x = _
  rw [cmb_val, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The inequality of Bessel** for a family of Gram matrix at most one. -/
theorem bessel {m : ℕ} (hD : ZBAdmissible D) (hne : (points D).Nonempty) (ψ : Fin m → Test D)
    (h : ∀ u, greenCov (points D) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) (x : EH D) : ∑ i, ⟪rz (ψ i), x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  set S := ∑ i, ⟪rz (ψ i), x⟫ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := h fun i => ⟪rz (ψ i), x⟫
  rw [cov_eq hD, real_inner_self_eq_norm_sq] at h1
  have h2 : ⟪rz (cmb ψ fun i => ⟪rz (ψ i), x⟫), x⟫ = S := by
    rw [rz_cmb hD hne, sum_inner, hS]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left (rz (ψ i)) _ _).trans (sq _).symm
  have h3 := real_inner_le_norm (rz (cmb ψ fun i => ⟪rz (ψ i), x⟫)) x
  rw [h2] at h3
  have h4 : S ^ 2 ≤ S * ‖x‖ ^ 2 := by
    calc S ^ 2 ≤ (‖rz (cmb ψ fun i => ⟪rz (ψ i), x⟫)‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS0 h3 2
      _ = ‖rz (cmb ψ fun i => ⟪rz (ψ i), x⟫)‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  rcases hS0.eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · rw [sq] at h4; exact le_of_mul_le_mul_left h4 h5

/-- The sum of the squares of the values of an orthonormal family. -/
theorem values_le {n : ℕ} {e : Fin n → EH D} (he : Orthonormal ℝ e) {u : Fin n → ℕ → zsSub (D : Set ℂ)}
    (hu : ∀ l, Tendsto (fun k => gradLin D (u l k)) atTop (𝓝 (e l))) {y : ℂ} {δ B : ℝ} (hB : 0 ≤ B)
    (hav : ∀ v ∈ zeroSpace (D : Set ℂ), avg v y δ ^ 2 ≤ B * ∫ z, ‖fderiv ℝ v z‖ ^ 2) {c : Fin n → ℝ}
    (hc : ∀ l, Tendsto (fun k => avg (u l k).1 y δ) atTop (𝓝 (c l))) : ∑ l, c l ^ 2 ≤ B * (2 * π) := by
  set S := ∑ l, c l ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let v : ℕ → zsSub (D : Set ℂ) := fun k => ∑ l, c l • u l k
  have h1 : Tendsto (fun k => gradLin D (v k)) atTop (𝓝 (∑ l, c l • e l)) := by
    simp only [v, map_sum, map_smul]
    exact tendsto_finsetSum _ fun l _ => (hu l).const_smul (c l)
  have h2 : ‖∑ l, c l • e l‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [sq]
  have hint : ∀ l k, Integrable fun w : ℂ => (u l k).1 (y + δ • w) * prof 1 w := fun l k =>
    (((u l k).2.1.continuous.comp (by fun_prop)).mul (N25_2.continuous_prof 1)).integrable_of_hasCompactSupport
      (N25_2.hasCompactSupport_prof one_pos).mul_left
  have h3 : ∀ k, avg (v k).1 y δ = ∑ l, c l * avg (u l k).1 y δ := by
    intro k
    unfold avg
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun l _ => (hint l k).const_mul (c l)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have h4 : (v k).1 (y + δ • w) = ∑ l, c l * (u l k).1 (y + δ • w) := by
      simp only [v, Submodule.coe_sum, Finset.sum_apply]
      rfl
    change (v k).1 (y + δ • w) * prof 1 w = _
    rw [h4, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : Tendsto (fun k => avg (v k).1 y δ ^ 2) atTop (𝓝 (S ^ 2)) := by
    simp only [h3]
    refine Tendsto.pow ?_ 2
    rw [hS]
    refine tendsto_finsetSum _ fun l _ => ?_
    rw [sq]
    exact (hc l).const_mul (c l)
  have h6 : Tendsto (fun k => B * (2 * π) * ‖gradLin D (v k)‖ ^ 2) atTop (𝓝 (B * (2 * π) * S)) := by
    rw [← h2]
    exact (h1.norm.pow 2).const_mul _
  have h7 : S ^ 2 ≤ B * (2 * π) * S := by
    refine le_of_tendsto_of_tendsto' h5 h6 fun k => (hav _ (v k).2).trans (le_of_eq ?_)
    rw [lin_norm]; field_simp
  rcases hS0.eq_or_lt with h8 | h8
  · rw [← h8]; positivity
  · rw [sq] at h7; exact le_of_mul_le_mul_right h7 h8

/-- The energy of the cut approximations. -/
theorem cut_lim (hD : Bornology.IsBounded (points D)) (hU : U ≤ D) {J : Set ℂ} (hUJ : points U = points D \ J) {χ : ℂ → ℝ}
    (hχ : smooth χ) (hχc : HasCompactSupport χ) (hχJ : Disjoint (tsupport χ) J) {e : EH D} (he : e ∈ (sub hU)ᗮ)
    {u : ℕ → zsSub (D : Set ℂ)} (hu : Tendsto (fun n => gradLin D (u n)) atTop (𝓝 e)) :
    Tendsto (fun n => ⟪gradLin D (u n), gradLin D ⟨fun z => χ z ^ 2 * (u n).1 z, mul_zs (hχ.pow 2) (u n).2⟩⟫) atTop (𝓝 0) := by
  have hχ2 : smooth fun z => χ z ^ 2 := hχ.pow 2
  have hχ2c : HasCompactSupport fun z => χ z ^ 2 := hχc.mono fun x hx h => hx (by
    change χ x ^ 2 = 0
    rw [h, zero_pow two_ne_zero])
  have hχ2J : Disjoint (tsupport fun z => χ z ^ 2) J := by
    refine hχJ.mono_left (closure_mono fun x (hx : χ x ^ 2 ≠ 0) (h : χ x = 0) => hx ?_)
    rw [h, zero_pow two_ne_zero]
  obtain ⟨C, hC, hCu⟩ := cut_bd hD hχ2 hχ2c
  let f : ℕ → zsSub (D : Set ℂ) := fun n => ⟨fun z => χ z ^ 2 * (u n).1 z, mul_zs (hχ.pow 2) (u n).2⟩
  have h1 : ∀ n, ‖gradLin D (f n)‖ ≤ √C * ‖gradLin D (u n)‖ := by
    intro n
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC.le, lin_norm, lin_norm]
    calc _ ≤ (2 * π)⁻¹ * (C * ∫ z, ‖fderiv ℝ (u n).1 z‖ ^ 2) := mul_le_mul_of_nonneg_left (hCu _ (u n).2) (by positivity)
      _ = _ := by ring
  have h2 : ∀ n, ⟪e, gradLin D (f n)⟫ = 0 := by
    intro n
    have h3 := inc_mem hU ⟨fun z => χ z ^ 2 * (u n).1 z, mul_zs' hχ2 (u n).2 hχ2J hUJ⟩
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 he _ h3
  have h4 : Tendsto (fun n => ‖gradLin D (u n) - e‖ * (√C * ‖gradLin D (u n)‖)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).mul (hu.norm.const_mul (√C))
  refine squeeze_zero_norm (fun n => ?_) h4
  have h5 : ⟪gradLin D (u n), gradLin D (f n)⟫ = ⟪gradLin D (u n) - e, gradLin D (f n)⟫ := by
    rw [inner_sub_left, h2, sub_zero]
  change ‖⟪gradLin D (u n), gradLin D (f n)⟫‖ ≤ _
  rw [h5]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg _))

end IGBlueprint.Lib.N39_3Fin
