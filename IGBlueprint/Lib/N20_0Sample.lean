import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N20_0PhaseNoise
import IGBlueprint.Lib.N20_0WindowRotate
import IGBlueprint.Lib.N20_0Noise

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS OneStrong

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

abbrev EntranceSample := (CPath × CPath) × AddCircle fullTurn

def phaseAngle (p : AddCircle fullTurn) : ℝ := (AddCircle.equivIoc fullTurn 0 p : ℝ)

theorem measurable_phaseAngle : Measurable phaseAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc fullTurn 0).measurable

theorem phaseAngle_coe (p : AddCircle fullTurn) : (phaseAngle p : AddCircle fullTurn) = p := AddCircle.coe_equivIoc

/-- The circle quotient records precisely the information in the complex
phase of a real angle. -/
theorem coe_eq_of_cis_eq {x y : ℝ} (h : cis x = cis y) : (x : AddCircle fullTurn) = (y : AddCircle fullTurn) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have he := congrArg Complex.im hn
  have htwo : (2 : ℂ) = (↑(2 : ℝ) : ℂ) := by norm_num
  rw [htwo] at he
  simp [Complex.mul_im, Complex.mul_re] at he
  apply sub_eq_zero.1
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, fullTurn]
  linarith

/-- The measurable noise-plus-phase parameterization of the whole-plane
ensemble prior to choosing its almost everywhere continuous version. -/
def rawEntranceRay (q ρ μ : ℝ) (p : EntranceSample) : PlaneRay :=
  let X := entranceGap q ρ μ bilateralNoise p.1
  let U := normalizedPhaseDriver q ρ μ (phaseAngle p.2) (fun t => bilateralNoise t p.1) X
  ⟨U, X, exteriorTipM U⟩

theorem rawEntranceRay_measurable_paths {q ρ μ : ℝ} (hρ : -2 < ρ) :
    Measurable (fun p : EntranceSample => (rawEntranceRay q ρ μ p).U) ∧
      Measurable (fun p : EntranceSample => (rawEntranceRay q ρ μ p).X) ∧
      Measurable (fun p : EntranceSample => (rawEntranceRay q ρ μ p).η) := by
  have hXm : Measurable (fun p : EntranceSample => entranceGap q ρ μ bilateralNoise p.1) :=
    (measurable_entranceGap hρ measurable_bilateralNoise continuous_bilateralNoise).comp measurable_fst
  have hR (t : ℝ) : Measurable (fun p : EntranceSample => phaseDriver q ρ μ (phaseAngle p.2)
      (fun t => bilateralNoise t p.1) (entranceGap q ρ μ bilateralNoise p.1) t) := by
    unfold phaseDriver
    exact ((measurable_phaseAngle.comp measurable_snd).add (measurable_const.mul
      ((measurable_const.mul ((measurable_bilateralNoise t).comp measurable_fst)).add measurable_const))).sub
        (measurable_const.mul ((measurable_pi_apply t).comp hXm))
  have hfrac : Measurable fracTurn := Complex.measurable_arg.comp (by
    have hc : Continuous cis := by unfold cis; fun_prop
    exact hc.measurable)
  have hU : Measurable (fun p : EntranceSample => (rawEntranceRay q ρ μ p).U) := Measurable.of_eval fun t =>
    ((hR t).add (hfrac.comp (hR 0))).sub (hR 0)
  exact ⟨hU, hXm, Measurable.of_eval fun t => (measurable_exteriorTipM t).comp hU⟩

theorem rawEntranceRay_ae_generated {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure CPath}
    [IsProbabilityMeasure P] (hB : IsBrownianReal RadTransfer.canonBM0 P) :
    ∀ᵐ p ∂((P.prod P).prod circleAngleLaw), (rawEntranceRay q ρ μ p).generated ∧
      Continuous (rawEntranceRay q ρ μ p).X ∧ (rawEntranceRay q ρ μ p).U 0 = fracTurn ((rawEntranceRay q ρ μ p).U 0) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hgood := ae_generated_phaseDriver (μ := μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr
  have hgap := ae_entranceGap_uniform (q := q) (μ := μ) hρ measurable_bilateralNoise continuous_bilateralNoise hBr
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) ((P.prod P).prod circleAngleLaw) (P.prod P) :=
    measurePreserving_fst
  filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hgood),
    ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hgap)] with p hp hX
  refine ⟨hp (phaseAngle p.2), hX.1, ?_⟩
  have hn := normalizedPhaseDriver_zero q ρ μ (phaseAngle p.2) (fun t => bilateralNoise t p.1)
    (entranceGap q ρ μ bilateralNoise p.1)
  change _ = fracTurn _
  rw [show (rawEntranceRay q ρ μ p).U 0 = fracTurn
    (phaseDriver q ρ μ (phaseAngle p.2) (fun t => bilateralNoise t p.1) (entranceGap q ρ μ bilateralNoise p.1) 0) from hn]
  exact (congrArg Complex.arg (cis_fracTurn_view _)).symm

/-- The bilateral noise is recovered from a whole-plane angle path and its
sided separator via the integrated angular phase equation. -/
def readNoise (q ρ μ : ℝ) (a : PlaneRay) (t : ℝ) : ℝ :=
  ((ρ + 2) / 2 * (a.U t - a.U 0) + ρ / 2 * (a.X t - a.X 0) - q * μ * t) / Real.sqrt q

theorem measurable_readNoise (q ρ μ : ℝ) (t : ℝ) : Measurable (fun a => readNoise q ρ μ a t) := by
  let U := measurable_planeU
  let X := measurable_planeX
  unfold readNoise
  exact (((measurable_const.mul (((measurable_pi_apply t).comp U).sub ((measurable_pi_apply 0).comp U))).add
    (measurable_const.mul (((measurable_pi_apply t).comp X).sub ((measurable_pi_apply 0).comp X)))).sub measurable_const).div_const _

theorem readNoise_rawEntranceRay {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (p : EntranceSample) (t : ℝ) :
    readNoise q ρ μ (rawEntranceRay q ρ μ p) t = bilateralNoise t p.1 := by
  have hB₀ : bilateralNoise 0 p.1 = 0 := by simp [bilateralNoise, RadTransfer.canonBM0_zero]
  have hn : ρ + 2 ≠ 0 := by linarith
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  simp only [readNoise, rawEntranceRay, normalizedPhaseDriver, phaseDriver, hB₀, mul_zero, add_zero]
  field_simp
  ring

/-- The phase at any fixed cut is a rotation of the original independent
angular seed by a noise-dependent angle, irrespective of the gap value. -/
def phaseIncrement (q ρ μ : ℝ) (B : ℝ → ℝ) (s : ℝ) := 2 / (ρ + 2) * (Real.sqrt q * B s + q * μ * s)

theorem rawEntranceRay_phase (q ρ μ : ℝ) (p : EntranceSample) (s : ℝ) :
    (rawEntranceRay q ρ μ p).phase ρ s = circlePhase (p.2 + (phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s : AddCircle fullTurn)) := by
  rw [← phaseAngle_coe p.2, ← AddCircle.coe_add, circlePhase_coe]
  let X := entranceGap q ρ μ bilateralNoise p.1
  let A := phaseDriver q ρ μ (phaseAngle p.2) (fun t => bilateralNoise t p.1) X
  have h : A s + ρ * X s / (ρ + 2) = phaseAngle p.2 + phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s := by
    unfold A phaseDriver phaseIncrement
    ring
  change cis (A s + fracTurn (A 0) - A 0 + ρ * X s / (ρ + 2)) = _
  rw [show A s + fracTurn (A 0) - A 0 + ρ * X s / (ρ + 2) =
      (A s + ρ * X s / (ρ + 2)) + fracTurn (A 0) - A 0 by ring,
    sub_eq_add_neg, ← cis_mul_cis, ← cis_mul_cis, cis_fracTurn_view, cis_mul_cis, cis_mul_cis]
  rw [add_neg_cancel_right, h]

/-- Read the two anchored Wiener paths and the uniform seed from all observed
angle coordinates, using a measurable decoder for the continuous half-lines. -/
def readEntranceSample (q ρ μ : ℝ) (a : PlaneRay) : EntranceSample :=
  ((decC (fun u => readNoise q ρ μ a (- (u : ℝ))), decC (fun u => readNoise q ρ μ a u)),
    (Complex.arg (a.phase ρ 0) : AddCircle fullTurn))

theorem measurable_readEntranceSample (q ρ μ : ℝ) : Measurable (readEntranceSample q ρ μ) := by
  have hC : Continuous cis := by unfold cis; fun_prop
  have hP : Measurable (fun a : PlaneRay => a.phase ρ 0) := hC.measurable.comp
    (((measurable_pi_apply 0).comp measurable_planeU).add
      ((measurable_const.mul ((measurable_pi_apply 0).comp measurable_planeX)).div_const _))
  exact ((measurable_decC.comp (Measurable.of_eval fun u => measurable_readNoise q ρ μ (- (u : ℝ)))).prodMk
    (measurable_decC.comp (Measurable.of_eval fun u => measurable_readNoise q ρ μ u))).prodMk
      (AddCircle.measurable_mk'.comp (Complex.measurable_arg.comp hP))

theorem readEntranceSample_raw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (p : EntranceSample)
    (h₁ : p.1.1.1 0 = 0) (h₂ : p.1.2.1 0 = 0) : readEntranceSample q ρ μ (rawEntranceRay q ρ μ p) = p := by
  have hA : (fun u : ℝ≥0 => readNoise q ρ μ (rawEntranceRay q ρ μ p) (- (u : ℝ))) = p.1.1.1 := by
    funext u
    rw [readNoise_rawEntranceRay hq hρ]
    have hzero : (- (u : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 u.2)
    simp [bilateralNoise, hzero, RadTransfer.canonBM0, h₁, h₂]
  have hB : (fun u : ℝ≥0 => readNoise q ρ μ (rawEntranceRay q ρ μ p) u) = p.1.2.1 := by
    funext u
    rw [readNoise_rawEntranceRay hq hρ]
    have hzero : (- (u : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 u.2)
    simp [bilateralNoise, hzero, RadTransfer.canonBM0, h₁, h₂]
  unfold readEntranceSample
  rw [hA, hB, rawEntranceRay_phase, show phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) 0 = 0 by
    simp [phaseIncrement, bilateralNoise, RadTransfer.canonBM0_zero], AddCircle.coe_zero, add_zero]
  apply Prod.ext
  · apply Prod.ext <;> apply Subtype.ext
    · exact decP_of_continuous p.1.1.2
    · exact decP_of_continuous p.1.2.2
  · rw [← phaseAngle_coe p.2, circlePhase_coe]
    exact coe_eq_of_cis_eq (cis_fracTurn_view _)

end IGBlueprint.Lib.N20_0
