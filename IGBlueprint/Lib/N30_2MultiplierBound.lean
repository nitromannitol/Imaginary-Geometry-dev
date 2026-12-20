import IGBlueprint.Lib.N30_2GridEnergy
import IGBlueprint.Lib.N30_2GreenLocalL2

/-! Smooth multipliers with bounded values and compact gradient support
are bounded in the Greenian Dirichlet norm. This supplies the extension
of the multiplier to the completed space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2MultiplierBound

open N30_2GridEnergy N30_2PlanarSquare

/-- The pointwise derivative-product bound with an arbitrary uniform
bound on the multiplier's values. -/
theorem pointwise_mul_energy_le {f ψ : ℂ → ℝ} (hf : Differentiable ℝ f)
    (hψ : Differentiable ℝ ψ) {P : ℝ} (hP : 0 ≤ P) (hv : ∀ z, |ψ z| ≤ P) (z : ℂ) :
    ‖fderiv ℝ (fun w => ψ w*f w) z‖^2 ≤
      2*P^2*‖fderiv ℝ f z‖^2+2*f z^2*‖fderiv ℝ ψ z‖^2 := by
  rw [fderiv_fun_mul (hψ z) (hf z)]
  have h := norm_add_le (ψ z • fderiv ℝ f z) (f z • fderiv ℝ ψ z)
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs] at h
  have h' : ‖ψ z • fderiv ℝ f z+f z • fderiv ℝ ψ z‖ ≤
      P*‖fderiv ℝ f z‖+|f z| *‖fderiv ℝ ψ z‖ :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_right (hv z) (norm_nonneg _)) le_rfl)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h'
  nlinarith [sq_nonneg (P*‖fderiv ℝ f z‖-|f z| *‖fderiv ℝ ψ z‖),sq_abs (f z)]

/-- A bounded cutoff with gradient supported in an energy-controlled
square acts boundedly on zero-boundary smooth tests. -/
theorem energy_mul_bound {U K : Set ℂ} {ψ f : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) (hψ : ContDiff ℝ 1 ψ) (hK : MeasurableSet K)
    {P L C : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hval : ∀ z, |ψ z| ≤ P) (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L)
    (hsupp : ∀ z ∉ K, fderiv ℝ ψ z = 0)
    (hlocal : ∫ z in K, f z^2 ≤ C*dirichletEnergyOn U f) :
    dirichletEnergyOn U (fun z => ψ z*f z) ≤
      (2*P^2+2*(2*Real.pi)⁻¹*L^2*C)*dirichletEnergyOn U f := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hfsq : HasCompactSupport (fun z => f z^2) := hf.2.1.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hfdK : HasCompactSupport (fun z => ‖fderiv ℝ f z‖^2) :=
    (hf.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hD : IntegrableOn (fun z => ‖fderiv ℝ f z‖^2) U :=
    ((hf1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hfdK |>.integrableOn
  have hW : IntegrableOn (fun z => f z^2*‖fderiv ℝ ψ z‖^2) U :=
    ((hf1.continuous.pow 2).mul ((hψ.continuous_fderiv one_ne_zero).norm.pow 2)).integrable_of_hasCompactSupport
      hfsq.mul_right |>.integrableOn
  have hmulK : HasCompactSupport (fun z => ψ z*f z) := hf.2.1.mul_left
  have hmul1 : ContDiff ℝ 1 (fun z => ψ z*f z) := hψ.mul hf1
  have hmulDK : HasCompactSupport (fun z => ‖fderiv ℝ (fun w => ψ w*f w) z‖^2) :=
    (hmulK.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hmulD : IntegrableOn (fun z => ‖fderiv ℝ (fun w => ψ w*f w) z‖^2) U :=
    ((hmul1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hmulDK |>.integrableOn
  have h1 : ∫ z in U, ‖fderiv ℝ (fun w => ψ w*f w) z‖^2 ≤
      2*P^2*(∫ z in U, ‖fderiv ℝ f z‖^2)+2*(∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2) := by
    calc
      ∫ z in U, ‖fderiv ℝ (fun w => ψ w*f w) z‖^2 ≤
        ∫ z in U, 2*P^2*‖fderiv ℝ f z‖^2+2*(f z^2*‖fderiv ℝ ψ z‖^2) := by
          refine integral_mono hmulD ((hD.const_mul _).add (hW.const_mul _)) (fun z => ?_)
          have h := pointwise_mul_energy_le (hf1.differentiable one_ne_zero) (hψ.differentiable one_ne_zero) hP hval z
          linarith
      _ = _ := by rw [integral_add (hD.const_mul _) (hW.const_mul _),integral_const_mul,integral_const_mul]
  have h2 := weighted_sq_le hf1 hf.2.1 hψ hK hL hgrad hsupp (U := U)
  have h3 : ∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2 ≤ L^2*C*dirichletEnergyOn U f :=
    (h2.trans (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _))).trans_eq (by ring)
  have h4 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)))
  calc
    dirichletEnergyOn U (fun z => ψ z*f z) ≤
      (2*Real.pi)⁻¹*(2*P^2*(∫ z in U, ‖fderiv ℝ f z‖^2)+2*(L^2*C*dirichletEnergyOn U f)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by unfold dirichletEnergyOn; ring

end IGBlueprint.Lib.N30_2MultiplierBound
