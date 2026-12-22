import IGBlueprint.Lib.N25_3_SwapRecord
import IGBlueprint.Lib.N25_3_Censored
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N21_1DiskJointStop

/-! 25.3: containment gives the locality required by the germ theorem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem LocalKernel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A)
    {W : Window} (hw : W ≤ b.U) :
    N25_1.LocalOn b P (hh.1.mk h) A (fun x => (if A x = b.U then (⊥ : Window) else A x)) W := by
  set h0 := hh.1.mk h with hh0
  have h0m : Measurable h0 := hh.1.measurable_mk
  set L : Fld b.U → Fld W := b.gauge.localize W with hL
  have hLm : Measurable L := measurable_localize hb hw
  set K := condDistrib h0 (L ∘ h0) P with hK
  have hk : Given P (L ∘ h0) h0 K :=
    N21_2.given_condDistrib (hLm.comp h0m).aemeasurable h0m.aemeasurable
  refine ⟨K, inferInstance, hk, fun f g hf hg => ?_⟩
  obtain ⟨hD, hS⟩ := Censored hb hh ha hle hc hw
  refine SwapRecord h0m hLm hk hD (fun S hSm => ?_) f g hf hg
  have e1 : readSigma P h = readSigma P h0 := N21_1Pair.disk_readSigma_congr hh.1.ae_eq_mk
  have e2 : readSigma P (L ∘ h) = readSigma P (L ∘ h0) :=
    N21_1Pair.disk_readSigma_congr (hh.1.ae_eq_mk.mono fun x hx => congrArg L hx)
  rw [← e1, ← e2]
  exact hS S hSm

end IGBlueprint.Lib.N25_3
