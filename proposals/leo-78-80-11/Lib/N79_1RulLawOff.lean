import IGBlueprint.Lib.N79_1RulLawPts
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N79_1RulMat
import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N21_2GivenIntegral
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N79_1RulBay

/-!
# `LawStep`: the conditional law of the field off the held line

`char_event`: the characters on an event of the line. `offStep_of`: `OffStep` from `LocStep` and `SureStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Law

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric
open IGBlueprint.Lib.N25_3Fin (wt mean_char)
open IGBlueprint.Lib.N25_1Fin (egau)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

theorem bg_valid (hI : I.marked) : (bg p I).valid := by
  have h1 := N79_1PosSta.greenian_window hI
  refine Or.inl ⟨h1, fun e => N25_3Fin.not_adm_top (e ▸ h1.2 : LQGMetric.ZBAdmissible (⊤ : Window)), N79_1PosSta.harmonic_mean p hI, rfl⟩

theorem off_le (I : AnnularCut) (A : Curve) : off I A ≤ I.window := interior_mono fun _ hz => hz.1

theorem aemeasurable_line (hL : I.linesGiven p) : AEMeasurable (line p I second) (I.gaussian p) :=
  (measurable_held second).comp_aemeasurable (Classical.epsilon_spec (p := AnnularCut.twoGraphs p I) ⟨_, hL.1⟩).1

/-- The value of the character for the line `A`. -/
def val (I : AnnularCut) (m : Curve → ℂ → ℝ) (φ : Test I.window) (A : Curve) : ℂ :=
  cis (∫ z, m A z * φ z) * egau (greenCov (points (off I A)) φ φ)

/-- The lines which land and leave the support of the test free. -/
def free (I : AnnularCut) (second : Bool) (φ : Test I.window) : Set Curve :=
  {A | A ∈ lands I second ∧ tsupport (φ : ℂ → ℝ) ⊆ points (off I A)}

/-- **The characters on an event of the line.** -/
theorem char_event [IsProbabilityMeasure (I.gaussian p)] (hI : I.marked) {E : Set Curve} {M : Fld I.window → Fld I.window}
    (hM : LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M) {m : Curve → ℂ → ℝ}
    (hm : ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ lands I second →
      EqOn (hvalue (M h)) (m (line p I second h)) (points (off I (line p I second h))))
    {φ : Test I.window} (hφ : (tsupport (φ : ℂ → ℝ)).Nonempty) :
    let S := {h | line p I second h ∈ E ∩ free I second φ}
    NullMeasurableSet S (I.gaussian p) ∧ AEMeasurable (fun h => wt S h * val I m φ (line p I second h)) (I.gaussian p) ∧
      ∫ h, wt S h * cis (h φ) ∂I.gaussian p = ∫ h, wt S h * val I m φ (line p I second h) ∂I.gaussian p := by
  intro S
  set P := I.gaussian p
  set A : Fld I.window → Window := fun h => seenOff I second E (line p I second h) with hA
  let B : Set Window := {V | tsupport (φ : ℂ → ℝ) ⊆ points V}
  have hB : MeasurableSet B := N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact
  have hS : A ⁻¹' B = S := by
    ext h
    show tsupport (φ : ℂ → ℝ) ⊆ points (seenOff I second E (line p I second h)) ↔ _
    unfold seenOff
    split_ifs with h1
    · exact ⟨fun h2 => ⟨h1.1, h1.2, h2⟩, fun h2 => h2.2.2⟩
    · refine ⟨fun h2 => ?_, fun h2 => absurd ⟨h2.1, h2.2.1⟩ h1⟩
      obtain ⟨z, hz⟩ := hφ
      exact (h2 hz).elim
  have hAm : AEMeasurable A P := hM.1.1
  have hMm : AEMeasurable M P := hM.2.1
  have key : ∀ᵐ h ∂P, wt S h * (cis (M h φ) * egau (greenCov (points (A h)) φ φ)) = wt S h * val I m φ (line p I second h) := by
    filter_upwards [hm, hM.2.2.2.1] with h h1 h2
    by_cases hS' : h ∈ S
    · have h3 : A h = off I (line p I second h) := ite_eq_left ⟨hS'.1, hS'.2.1⟩
      obtain ⟨g, hg, hr⟩ := h2
      rw [h3] at hg hr
      have h4 := h1 hS'.1 hS'.2.1
      have h5 : M h φ = ∫ z, m (line p I second h) z * φ z := by
        refine (hr φ hS'.2.2).trans ?_
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ points (off I (line p I second h))
        · show g z * φ z = m _ z * φ z
          rw [← h4 hz, N26_2.hvalue_eq (off I _).isOpen (off_le I _) hg hr hz]
        · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (hS'.2.2 h')
          show g z * φ z = m _ z * φ z
          rw [this, mul_zero, mul_zero]
      rw [h5, h3]; rfl
    · have : wt S h = 0 := by unfold wt; rw [indicator_of_notMem hS']; simp
      rw [this, zero_mul, zero_mul]
  have hSn : NullMeasurableSet S P := hS ▸ hAm.nullMeasurableSet_preimage hB
  have hwt : AEMeasurable (wt S) P := by
    have : AEMeasurable (S.indicator fun _ => (1:ℝ)) P := aemeasurable_const.indicator₀ hSn
    exact Complex.measurable_ofReal.comp_aemeasurable this
  refine ⟨hSn, ?_, ?_⟩
  · refine AEMeasurable.congr (hwt.mul (AEMeasurable.mul ?_ ?_)) key
    · exact N22_1Fin.continuous_cis.measurable.comp_aemeasurable ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hMm)
    · have h1 : Measurable fun x : ℝ => egau x := by unfold egau; fun_prop
      exact h1.comp_aemeasurable ((N25_4Fin.measurable_gc _).comp_aemeasurable hAm)
  · have h1 := mean_char (Ω := Fld I.window) (P := P) (b := bg p I) (bg_valid hI) aemeasurable_id hM (φ := φ) trivial hB
    have e : wt S = wt (A ⁻¹' B) := by rw [hS]
    rw [e] at key ⊢
    exact h1.trans (integral_congr_ae key)

end IGBlueprint.Lib.N79_1Rul.Law
