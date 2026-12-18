import IGBlueprint.Lib.N30_2MeanAnchor
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! The local L² estimate on arbitrary Greenian domains uses a single
unit-mass smooth anchor and the ordinary square Poincaré estimate.
Functions are extended by zero over all holes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2GreenLocalL2

open N30_2MeanAnchor N30_2PlanarSquare

/-- Given a unit-mass test inside a finite square, all smooth
zero-boundary functions have a uniform local L² energy bound there.
No regularity of the original domain boundary or its holes is needed. -/
theorem exists_local_L2_energy_bound {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ zeroSpace (U : Set ℂ),
      ∫ z in meshSquare a c l, f z^2 ≤ C*dirichletEnergyOn U f := by
  let K := meshSquare a c l
  let V := ∫ z in K, (φ z)^2
  let A := (Real.sqrt (zeroGFFTestCov U φ φ))^2
  let B := 4*Real.pi*l^2
  let C := 2*B+4*l^2*(A+B*V)
  have hV : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun f hf => ?_⟩
  let E := dirichletEnergyOn U f
  have hE : 0 ≤ E := energy_nonneg _ _
  let m := (∫ z in K, f z)/l^2
  let g (z : ℂ) := f z-m
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hg : Continuous g := hf1.continuous.sub continuous_const
  have hdK : ∫ z in K, ‖fderiv ℝ f z‖^2 ≤ 2*Real.pi*E := by
    rw [← InteractingSLE.Sobolev.integral_sq_fderiv_eq hf]
    have hK' : HasCompactSupport (fun z => ‖fderiv ℝ f z‖^2) :=
      (hf.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
    have hi : Integrable (fun z => ‖fderiv ℝ f z‖^2) :=
      ((hf1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hK'
    exact setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
  have hdev : ∫ z in K, (g z)^2 ≤ B*E := by
    have h := integral_sq_sub_mean hf1 a c hl
    exact h.trans ((mul_le_mul_of_nonneg_left hdK (by positivity)).trans_eq (by dsimp [B]; ring))
  have hφKone : ∫ z in K, φ z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun h => hz (hφK h))),hφone]
  have hfφ : ∫ z in K, f z*φ z = ∫ z, f z*φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (hφK h)),mul_zero]
  have hfφsq : (∫ z in K, f z*φ z)^2 ≤ A*E := by
    rw [hfφ]
    have h := InteractingSLE.Sobolev.abs_integral_mul_le_sqrt hU φ hf
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
    rw [sq_abs,mul_pow,Real.sq_sqrt hE] at hs
    exact hs
  have hmu (h : ℂ → ℝ) (hc : Continuous h) : MemLp h 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    exact integrableOn_meshSquare (hc.pow 2) a c l
  have hgφsq : (∫ z in K, g z*φ z)^2 ≤ B*E*V :=
    (sq_integral_mul_le (hmu g hg) (hmu φ φ.contDiff.continuous)).trans
      (mul_le_mul_of_nonneg_right hdev hV)
  have hmread : m = (∫ z in K, f z*φ z) - (∫ z in K, g z*φ z) := by
    have h1 : ∫ z in K, g z*φ z = (∫ z in K, f z*φ z)-m := by
      have he : (fun z => g z*φ z) = fun z => f z*φ z - m*φ z := by
        funext z
        dsimp [g]
        ring
      have h1 : IntegrableOn (fun z => f z*φ z) K :=
        integrableOn_meshSquare (hf1.continuous.mul φ.contDiff.continuous) a c l
      have h2 : IntegrableOn (fun z => m*φ z) K :=
        integrableOn_meshSquare (φ.contDiff.continuous.const_mul _) a c l
      rw [he,integral_sub h1 h2,integral_const_mul,hφKone,mul_one]
    rw [h1]
    ring
  have hmSq : m^2 ≤ 2*(A+B*V)*E := by
    rw [hmread]
    nlinarith [sq_nonneg ((∫ z in K, f z*φ z)+(∫ z in K, g z*φ z)),hfφsq,hgφsq]
  have hfsq : ∫ z in K, f z^2 ≤ 2*(∫ z in K, (g z)^2)+2*l^2*m^2 := by
    have hfint : IntegrableOn (fun z => f z^2) K := integrableOn_meshSquare (hf1.continuous.pow 2) a c l
    have hgint : IntegrableOn (fun z => g z^2) K := integrableOn_meshSquare (hg.pow 2) a c l
    have hconst : IntegrableOn (fun _ : ℂ => 2*m^2) K := integrableOn_meshSquare continuous_const a c l
    calc
      ∫ z in K, f z^2 ≤ ∫ z in K, 2*(g z)^2+2*m^2 :=
        integral_mono hfint ((hgint.const_mul _).add hconst) (fun z => by dsimp [g]; nlinarith [sq_nonneg (f z-2*m)])
      _ = _ := by
        rw [integral_add (hgint.const_mul _) hconst,integral_const_mul]
        have he : ∫ _z in K, 2*m^2 = 2*m^2*l^2 := by
          calc
            ∫ _z in K, 2*m^2 = ∫ _z in K, (2*m^2)*1 := by simp
            _ = _ := by rw [integral_const_mul,square_area a c hl.le]
        rw [he]
        ring
  exact hfsq.trans (by dsimp [C]; nlinarith [hdev,mul_nonneg (sq_nonneg l) (sub_nonneg.2 hmSq)])

end IGBlueprint.Lib.N30_2GreenLocalL2
