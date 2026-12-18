import IGBlueprint.Lib.N24_4Fourier

/-! Correlation of a past observable and a single future phase mode. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem phase_increment_mode (q ρ μ s : ℝ) (u : ℝ≥0) (k : ℤ) (p : EntranceSample) :
    fourier k (phasePast q ρ μ (s+u) p).2 =
      fourier k (phasePast q ρ μ s p).2 * cis (k*(2/(ρ+2))*(q*μ*u)) *
        cis ((-k*(2/(ρ+2))*Real.sqrt q)*planeFutureNoise s u p) := by
  simp only [phasePast,phaseIncrement,phase_mode_add,planeFutureNoise,entranceFuture]
  simp only [mul_assoc,← N21_2.cis_add]
  congr 2
  ring

theorem phase_mode_covariance {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (q ρ μ s : ℝ) (u : ℝ≥0) (k : ℤ)
    (F : (ℝ → ℝ) × AddCircle fullTurn → ℂ) (hF : Measurable F) :
    let P := (W.prod W).prod circleAngleLaw
    ‖∫ p, F (phasePast q ρ μ s p) * fourier k (phasePast q ρ μ (s+u) p).2 ∂P‖ =
      ‖∫ p, F (phasePast q ρ μ s p) * fourier k (phasePast q ρ μ s p).2 ∂P‖ *
      Real.exp (-(u : ℝ)*(-k*(2/(ρ+2))*Real.sqrt q)^2/2) := by
  intro P
  let a := -(k : ℝ)*(2/(ρ+2))*Real.sqrt q
  let c := cis (k*(2/(ρ+2))*(q*μ*u))
  let X := fun p : EntranceSample => F (phasePast q ρ μ s p) *
    fourier k (phasePast q ρ μ s p).2 * c
  let Y := fun p : EntranceSample => cis (a * planeFutureNoise s u p)
  have hg : Measurable (fun z : (ℝ → ℝ) × AddCircle fullTurn => F z * fourier k z.2 * c) :=
    (hF.mul ((fourier k).continuous.measurable.comp measurable_snd)).mul_const _
  have hh : Measurable (fun f : ℝ≥0 → ℝ => cis (a * -f u)) :=
    N21_2.continuous_cis.measurable.comp (by fun_prop : Measurable (fun f : ℝ≥0 → ℝ => a * -f u))
  have hi : IndepFun X Y P := (indep_phasePast_future hB q ρ μ s).comp hg hh
  have hx : Measurable X := hg.comp (measurable_phasePast q ρ μ s)
  have hy : Measurable Y := N21_2.continuous_cis.measurable.comp
    ((measurable_planeFutureNoise s u).const_mul a)
  have hprod := hi.integral_mul_eq_mul_integral hx.aestronglyMeasurable hy.aestronglyMeasurable
  have hnorm : ‖∫ p, Y p ∂P‖ = Real.exp (-(u : ℝ)*a^2/2) :=
    gaussian_mode ((isBrownianReal_planeFutureNoise hB s).toIsPreBrownianReal.hasLaw_eval u) a
  have he (p : EntranceSample) : F (phasePast q ρ μ s p) *
      fourier k (phasePast q ρ μ (s+u) p).2 = (X * Y) p := by
    rw [phase_increment_mode]
    simp only [Pi.mul_apply,X,Y,c,a,mul_assoc]
  simp_rw [he]
  rw [hprod,norm_mul,hnorm]
  unfold X
  rw [integral_mul_const,norm_mul,show ‖c‖ = 1 from Lib.norm_cis _,mul_one]

end IGBlueprint.Lib.N24_4
