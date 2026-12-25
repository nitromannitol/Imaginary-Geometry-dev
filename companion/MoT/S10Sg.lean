import MoT.S10Sf
import MoT.S10Sd
import MoT.S10Cl

/-!
# S10, slit field, part g: the length of the slit field

Almost surely the length `qLen` of the slit field, with any additive constant, is a positive finite
constant times the boundary measure of the zipper's coupling field, off the point `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (Hbar FieldSample revMap h0rev IsFreeGFFModConstH pathOf drive ofFun couplingFieldRev bdryApprox qBoundaryMeasure IsVagueLimitR IsVagueLimitOnR)
open QuantumZipper.CharFun (Wof)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- A vague limit on the line restricts to an open set. -/
theorem limit_restrict {νs : ℕ → Measure ℝ} {ν : Measure ℝ} (h : IsVagueLimitR νs ν) {U : Set ℝ} (hU : IsOpen U) :
    IsVagueLimitOnR U νs (ν.restrict U) := by
  have := h.1
  refine ⟨by rw [Measure.restrict_apply hU.measurableSet.compl]; simp,
    fun K hK _ => (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top, fun f hf hfc hfU => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hfU h)]
  exact h.2 f hf hfc

theorem lenDens_shift (γ : ℝ) (h : HField) (c s x : ℝ) :
    lenDens γ (shift h c) s x = Real.exp (γ / 2 * c) * lenDens γ h s x := by
  have e : ∀ g : HField, lenDens γ g s x = Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * g (edT s x)) := fun _ => rfl
  rw [e, e, S03F1.shift_eval, edT_integral, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem integral_lenSeq_shift (γ : ℝ) (h : HField) (c : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    ∫ t, f t ∂lenSeq γ (shift h c) j = Real.exp (γ / 2 * c) * ∫ t, f t ∂lenSeq γ h j := by
  have e : ∀ g : HField, ∫ t, f t ∂lenSeq γ g j = ∫ x, f x * lD γ g (2 ^ j) x := fun g => integral_lenApp γ g f
  rw [e, e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show f x * lD γ (shift h c) (2 ^ j) x = Real.exp (γ / 2 * c) * (f x * lD γ h (2 ^ j) x)
  unfold lD
  simp_rw [lenDens_shift]
  rw [intervalIntegral.integral_const_mul]; ring

/-- The constant factor of the field shifted by `c`. -/
theorem limit_shift {γ : ℝ} {h : HField} {U : Set ℝ} {ν : Measure ℝ} (H : IsVagueLimitOnR U (lenSeq γ h) ν) (c : ℝ) :
    IsVagueLimitOnR U (lenSeq γ (shift h c)) (ENNReal.ofReal (Real.exp (γ / 2 * c)) • ν) := by
  refine ⟨by rw [Measure.smul_apply, H.1, smul_zero], fun K hK hKU => ?_, fun f hf hfc hfU => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKU)
  · simp_rw [integral_lenSeq_shift]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    exact (H.2.2 f hf hfc hfU).const_mul _

theorem qLen_eq {γ : ℝ} {h : HField} {ν : Measure ℝ} (H : IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν) : qLen γ h = ν := by
  have he : ∃ ν, IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := ⟨ν, H⟩
  have h1 : qLen γ h = he.choose := dite_eq_left he
  rw [h1]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton he.choose_spec H

/-- The boundary measure of the coupling, when it is not zero, is a limit of its approximants. -/
theorem qB_limit {γ : ℝ} {x : FieldSample} (h : qBoundaryMeasure γ x ≠ 0) :
    IsVagueLimitR (bdryApprox γ x) (qBoundaryMeasure γ x) := by
  by_cases he : ∃ ν, IsVagueLimitR (bdryApprox γ x) ν
  · obtain ⟨ν, hν⟩ := he
    rw [QuantumZipper.qBoundaryMeasure_eq hν]; exact hν
  · exact absurd (dite_eq_right he) h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {γ T : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- **The length of the slit field**, for every additive constant. -/
theorem slit_len (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hγ2 : γ < 2) (hT : 0 < T)
    (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) :
    ∀ᵐ ω ∂P, (∀ u v : ℝ, u < v → 0 < qBoundaryMeasure γ
        (couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω))) (Ioo u v)) →
      ∀ c : ℝ, qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) c) =
        (ENNReal.ofReal (Real.exp (γ / 2 * c)) * ENNReal.ofReal (cL γ)) •
          (qBoundaryMeasure γ (couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω)))).restrict {0}ᶜ := by
  have := hG.prob
  obtain ⟨g, hg⟩ := exists_drv (γ ^ 2) hT.le hB hBG
  have hF := slit_free hG hm hγ hT hB hBG hg
  have hFm := measurable_sG hγ hT.le hm hg.meas
  have hX := smp_free hF hFm
  filter_upwards [coup_avg hG hm hγ hT hB hBG hg, hg.eq, ae_vague hF hFm hγ hγ2,
    QuantumZipper.RegSample.ae_isRegularSample hX,
    QuantumZipper.BdryExist.ae_isVagueLimitR_qBoundaryMeasure hX hγ hγ2] with ω h1 h2 h3 h4 h5 hpos c
  set ρ := qBoundaryMeasure γ (couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω))) with hρ
  set ν := qBoundaryMeasure γ (smp (sG γ T hT.le g G ω)) with hν
  have hne : ρ ≠ 0 := fun h => by
    have := hpos 0 1 one_pos
    rw [h] at this; simp at this
  have k1 := limit_restrict (qB_limit hne) (isOpen_compl_singleton (x := (0 : ℝ)))
  have hφ : ContinuousOn (h0rev (γ ^ 2)) ({z : ℂ | z ≠ 0} ∩ Hbar) := by
    have h := (logMean_cont γ).mono (inter_subset_left (t := Hbar))
    refine h.congr fun z _ => ?_
    rw [h0rev, Real.sqrt_sq hγ.le, logMean]
  have k2 := QuantumZipper.LocalRule.isVagueLimitOnR_add_ofFun h4 isOpen_compl_singleton
    (limit_restrict h5 (isOpen_compl_singleton (x := (0 : ℝ)))) (W := {z : ℂ | z ≠ 0}) isOpen_ne
    (fun t ht => Complex.ofReal_ne_zero.2 ht) hφ
  rw [← h1] at k2
  have k3 := QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton k1 k2
  have k4 := local_rule (logMean_lint γ) (logMean_cont γ) h3
  rw [← sF_eq] at k4
  have e1 : sF γ T hT.le g G ω = slitField γ (drive (γ ^ 2) B ω) T (G ω) := slitField_congr h2.symm _
  rw [e1] at k4
  rw [qLen_eq (limit_shift k4 c), k3, Measure.restrict_smul, withDensity_smul_measure, smul_smul]
  congr 2
  funext t
  rw [h0rev, Real.sqrt_sq hγ.le, logMean]

end MoT.S10
