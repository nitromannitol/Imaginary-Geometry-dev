import IGBlueprint.Lib.N20_0PhaseFiltration
import IGBlueprint.Lib.N24_4View
import Mathlib.Analysis.Fourier.AddCircle

/-! The phase is a Brownian increment plus deterministic drift.
Each nontrivial circle character has an explicit decay rate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem phase_mode (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle fullTurn) = cis (k*x) := by
  rw [fourier_coe_apply,cis]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [fullTurn,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  field_simp
  <;> ring

theorem phase_mode_add (k : ℤ) (p : AddCircle fullTurn) (x : ℝ) :
    fourier k (p + (x : AddCircle fullTurn)) = fourier k p * cis (k*x) := by
  rw [← phaseAngle_coe p,← AddCircle.coe_add,phase_mode,phase_mode,mul_add,N21_2.cis_add]

theorem phase_mode_norm (k : ℤ) (p : AddCircle fullTurn) : ‖fourier k p‖ = 1 := by
  rw [← phaseAngle_coe p,phase_mode,Lib.norm_cis]

theorem gaussian_mode {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {t : ℝ≥0} (hX : HasLaw X (gaussianReal 0 t) P) (a : ℝ) :
    ‖∫ x, cis (a * X x) ∂P‖ = Real.exp (-(t : ℝ) * a^2/2) := by
  have h : (∫ x, cis (a * X x) ∂P) = charFun (gaussianReal 0 t) a := by
    rw [← hX.map_eq,charFun_apply_real,integral_map hX.aemeasurable
      (by fun_prop : AEStronglyMeasurable
        (fun x : ℝ => Complex.exp (a*x*Complex.I)) (P.map X))]
    simp only [cis,Complex.ofReal_mul]
  rw [h,charFun_gaussianReal,Complex.norm_exp]
  congr 1
  push_cast
  norm_num [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re, sq,Complex.mul_re]
  <;> ring

end IGBlueprint.Lib.N24_4
