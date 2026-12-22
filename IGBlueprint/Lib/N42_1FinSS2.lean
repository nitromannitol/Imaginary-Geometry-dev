import IGBlueprint.Lib.N42_1FinPair
import IGBlueprint.Lib.N37_3Hcap

/-!
# Node 42.1: the active field given the record at a stop

`active_char`: for a stop `S ≤ life` of the driving filtration of a coupling, on `{S < ∞}` the
conditional character of the active field at `S` given the record at `S` is that of the free field with
the mean of the reworded word. The case `S = life` is included.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_1Diff InteractingSLE

/-- **Conditional expectations under the law conditioned on a known event.** -/
theorem condExp_cond {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[𝒢] E) (h0 : P E ≠ 0) {f : Ω → ℂ}
    (hf : Integrable f P) : (P[|E])[f | 𝒢] =ᵐ[P[|E]] P[f | 𝒢] := by
  have hEm := h𝒢 _ hE
  have hac : P[|E] ≪ P := cond_absolutelyContinuous
  have hc : (P E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hi : ∀ {g : Ω → ℂ}, Integrable g P → Integrable g (P[|E]) := fun hg =>
    (hg.restrict (s := E)).smul_measure hc
  have := cond_isProbabilityMeasure h0
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 (hi hf)
    (fun A _ _ => (hi integrable_condExp).integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable)).symm
  have e : ∀ g : Ω → ℂ, ∫ x in A, g x ∂P[|E] = ((P E)⁻¹).toReal • ∫ x in A ∩ E, g x ∂P := fun g => by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict (h𝒢 _ hA)]
  rw [e, e, setIntegral_condExp h𝒢 hf (hA.inter hE)]

/-- A stage with zero paths. -/
def zeroStage : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

/-- The version of a stage with continuous paths and a driver from zero, for every stage. -/
def fixS (a : Stage) : Stage := if (normS a).W 0 = 0 then normS a else zeroStage

theorem measurable_fixS : Measurable fixS :=
  Measurable.ite (((N37_3Stage.measurable_W_at 0).comp measurable_normS) (measurableSet_singleton 0))
    measurable_normS measurable_const

theorem fixS_cont (a : Stage) : Continuous (fixS a).W := by
  unfold fixS; split_ifs
  · exact (cont_normS a).1.1
  · exact continuous_const

theorem fixS_zero (a : Stage) : (fixS a).W 0 = 0 := by
  unfold fixS; split_ifs with h
  · exact h
  · rfl

theorem fixS_eq {w : Word} {a : Stage} (ha : N2_3.Regular w a) : fixS a = a := by
  have h := normS_eq (good_of_regular ha)
  unfold fixS
  rw [h, ite_eq_left ha.2.2.1]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem ae_cond_iff' {E : Set Ω} [IsFiniteMeasure P] (hE : MeasurableSet E) {p : Ω → Prop} :
    (∀ᵐ ω ∂P[|E], p ω) ↔ ∀ᵐ ω ∂P, ω ∈ E → p ω := by
  rw [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top P E)),
    ae_restrict_iff' hE]

/-- The driver before the stop is read by the record. -/
theorem drv_known (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) {S : Ω → ℝ≥0∞} (hSm : Measurable S)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) (t : ℝ≥0) :
    Measurable[coreInfo P X S] fun ω => (fixS (X ω)).W (min t (S ω).toNNReal) := by
  have hreg := regular_ae hC hfg
  have hm : Measurable fun ω => (fixS (X ω)).W (min t (S ω).toNNReal) :=
    N37_3Hc.measurable_W_min' (measurable_fixS.comp hXm) (fun ω => fixS_cont (X ω))
      (ENNReal.measurable_toNNReal.comp hSm) t
  have hf : Measurable fun p : Stage × Bool => if p.1.life = ⊤ then 0 else p.1.W t :=
    Measurable.ite ((PathMeasurable.measurable_life.comp measurable_fst) (measurableSet_singleton ⊤))
      measurable_const ((N37_3Stage.measurable_W_at t).comp measurable_fst)
  refine measurable_readSigma_of hf hm ?_
  filter_upwards [hreg, hSl] with ω h1 h2
  show _ = if (cutStage (X ω) (S ω)).life = ⊤ then 0 else (cutStage (X ω) (S ω)).W t
  rw [cutStage_life h2, fixS_eq h1, cutStage_W]
  by_cases h3 : S ω = ⊤
  · rw [ite_eq_left h3, h3]; simp [h1.2.2.1]
  · rw [ite_eq_right h3]
    congr 1
    rw [← ENNReal.coe_toNNReal h3, cutT_coe, ENNReal.toNNReal_coe]

/-- **The active field given the record.** -/
theorem active_char (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : Ω → ℝ≥0∞} (hSm : Measurable S) (hS : IsStoppingTime (driveInfo P w X r) S)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) (φ : HTest) :
    ∀ᵐ ω ∂P, S ω < ⊤ →
      P[fun ω => cis ((fixS (X ω)).active q (h ω) (S ω).toNNReal φ) | coreInfo P X S] ω =
        charGaussian (∫ z, ((X ω).reword w (S ω).toNNReal).mean q z * φ z)
          (greenCov QuantumZipper.H φ φ) := by
  have : IsProbabilityMeasure P := hC.1
  have hreg := regular_ae hC hfg
  have hhm : Measurable h := hC.2.1.2.1
  have h𝒢 : coreInfo P X S ≤ mΩ := readSigma_le _
  have hK := knows_core hXm r hSm hSl
  have hSg : Measurable[coreInfo P X S] S := hK.stop
  set E : Set Ω := {ω | S ω < ⊤} with hEd
  have hE : MeasurableSet[coreInfo P X S] E := hSg measurableSet_Iio
  by_cases h0 : P E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2
    exact absurd h2 h1
  have hQ := cond_isProbabilityMeasure h0
  have hac : P[|E] ≪ P := cond_absolutelyContinuous
  obtain ⟨R, hR⟩ := exists_ann hC hq hw r
  -- the driver before the stop is read by the record
  have hWs := fun t => drv_known hC hXm hfg hSm hSl t
  have hcond : ∀ ψ : HTest, ∀ᵐ ω ∂P[|E],
      tsupport ψ ⊆ (N37_3.lchart (fixS (X ω)).toDrive.realDriver ((S ω).toNNReal : ℝ≥0)).dom →
      (P[|E])[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | coreInfo P X S] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean q (fixS (X ω)).toDrive.realDriver
            ((S ω).toNNReal : ℝ≥0) (((X ω).reword w (S ω).toNNReal).mean q) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov
            ((N37_3.lchart (fixS (X ω)).toDrive.realDriver ((S ω).toNNReal : ℝ≥0)).dom : Set ℂ)
            ψ ψ : ℝ) : ℂ)) := by
    intro ψ
    have hint : Integrable (fun ω => cis (h ω ψ)) P :=
      integrable_cis ((LQGMetric.measurable_distOn_apply ψ).comp hhm).aestronglyMeasurable
    have e1 : (fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ))) = fun ω => cis (h ω ψ) :=
      funext fun ω => (cis_eq _).symm
    rw [e1]
    filter_upwards [condExp_cond h𝒢 hE h0 hint, (ae_cond_iff' (h𝒢 _ hE)).2
      (hcond_app hC hfg r hS hSl hR ψ), hac.ae_le (char_app_core hC hq hw hXm hfg r hSm hS hSl hR ψ),
      hac.ae_le hreg] with ω h1 h2 h3 h4 h5
    rw [h1, h3, h2 (by rw [← fixS_eq h4]; exact h5), fixS_eq h4]
    unfold charGaussian activeMean
    congr 1
    push_cast
    ring
  have key := N37_3.condExp_cexp_active_meas (P := P[|E]) h𝒢 (A := fun ω => fixS (X ω))
    (s := fun ω => (S ω).toNNReal) (fun ω => continuous_realDriver (fixS_cont _)) (fun ω => fixS_zero _)
    (ENNReal.measurable_toNNReal.comp hSg) hWs hhm q
    (u := fun ω => ((X ω).reword w (S ω).toNNReal).mean q)
    (fun ω => (isBHE_reword q w (X ω) (S ω).toNNReal).1.continuousOn) hcond φ
  have hint : Integrable (fun ω => cis ((fixS (X ω)).active q (h ω) (S ω).toNNReal φ)) P := by
    exact integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp (N37_3Hc.measurable_active'
      (measurable_fixS.comp hXm) (fun ω => fixS_cont (X ω)) (fun ω => fixS_zero (X ω))
      (ENNReal.measurable_toNNReal.comp hSm) hhm q)).aestronglyMeasurable
  have e1 : (fun ω => Complex.exp (Complex.I * ((fixS (X ω)).active q (h ω) (S ω).toNNReal φ : ℂ))) =
      fun ω => cis ((fixS (X ω)).active q (h ω) (S ω).toNNReal φ) := funext fun ω => (cis_eq _).symm
  rw [e1] at key
  refine (ae_cond_iff' (h𝒢 _ hE)).1 ?_
  filter_upwards [key, condExp_cond h𝒢 hE h0 hint] with ω h1 h2
  rw [← h2, h1]
  unfold charGaussian
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N42_1Fin
