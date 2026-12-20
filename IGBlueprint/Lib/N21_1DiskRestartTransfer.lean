import IGBlueprint.Lib.N21_1DiskJointKernel
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.AeFactor

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.RMk (Rec given_congr)
open InteractingSLE.Sec2.Assembly (PCode)
open LQGMetric

/-- Transfer the continuation identity from the continuous coded
experiment to the actual coupled radial-field law. -/
theorem diskRestart_given_transfer {P : Measure PCode} [IsProbabilityMeasure P]
    {X : PCode → Radial} (hX : Measurable X) (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {q b C : ℝ} {a : CircleWord} {J : DiskTest → PCode → ℝ} (hJm : ∀ φ,Measurable (J φ))
    {σ : Radial → ℝ≥0} (hσ : Measurable σ) {L : CircleWord → Measure DiskPair}
    (hG : Given ((P.restrict {ω | (σ (X ω):ℝ≥0∞)<(X ω).life}).prod gam)
      (fun p => (X p.1).record a (σ (X p.1)))
      (fun p => ((X p.1).rest (σ (X p.1)),(X p.1).rechart (a.strength q) (chi q) b (σ (X p.1))
        (diskGaussField a.data.length X (Radial.life ∘ X) J p+regular dWin (a.harmonic q C)))) (fun z => L z.2.2)) :
    let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J
    Given (Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life}) (fun p : DiskPair => p.1.record a (σ p.1))
      (fun p : DiskPair => (p.1.rest (σ p.1),p.1.rechart (a.strength q) (chi q) b (σ p.1) p.2)) (fun z => L z.2.2) := by
  let W (p : PCode×(ℕ→ℝ)) : DiskPair := (X p.1,diskGaussField a.data.length X (Radial.life ∘ X) J p+regular dWin (a.harmonic q C))
  have hW : Measurable W := measurable_diskGaussPair a q C hX (IGBlueprint.Lib.OneUnique.measurable_life.comp hX) hJm
  let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let E : Set PCode := {ω | (σ (X ω):ℝ≥0∞)<(X ω).life}
  let ν := (P.restrict E).prod gam
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hσ.comp measurable_fst)) (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst)
  have hQ : Q.restrict S=ν.map W := by
    change ((P.prod gam).map W).restrict S=ν.map W
    rw [Measure.restrict_map hW hS]
    have he : W ⁻¹' S=E×ˢ (univ : Set (ℕ→ℝ)) := by ext p;simp [W,S,E]
    rw [he,← Measure.restrict_prod_eq_prod_univ]
  let C' (p : DiskPair) : RadialCode×DiskField := (encodeRadial p.1,p.2)
  have hC' : Measurable C' := (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  let V (p : RadialCode×DiskField) : DiskField := (decodeRadial p.1).rechart (a.strength q) (chi q) b (σ (decodeRadial p.1)) p.2
  have hV : AEMeasurable V (ν.map (C' ∘ W)) := by
    let φ (p : PCode×(ℕ→ℝ)) := (X p.1).rechart (a.strength q) (chi q) b (σ (X p.1)) (W p).2
    have hφ : AEMeasurable φ ν := hG.2.1.snd
    have he (p : PCode×(ℕ→ℝ)) : φ p=V ((C' ∘ W) p) := by simp only [φ,V,C',W,Function.comp_apply,decodeRadial_encode (hc p.1)]
    exact IGBlueprint.Lib.AeFactor.aemeasurable_of_factor (hC'.comp hW) hφ.measurable_mk (hφ.ae_eq_mk.symm.trans (ae_of_all _ he))
  rw [← Measure.map_map hC' hW,← hQ] at hV
  have hcont : ∀ᵐ p ∂Q.restrict S,Continuous p.1.W ∧ ∀ i,Continuous (p.1.V i) := by
    rw [hQ]
    exact (ae_map_iff hW.aemeasurable (IGBlueprint.Lib.RadTransfer.measurableSet_cont.preimage measurable_fst)).2 (ae_of_all _ fun p => hc p.1)
  have hField : AEMeasurable (fun p : DiskPair => p.1.rechart (a.strength q) (chi q) b (σ p.1) p.2) (Q.restrict S) := by
    refine (hV.comp_measurable hC').congr ?_
    filter_upwards [hcont] with p hp
    simp only [Function.comp_apply,V,C',decodeRadial_encode hp]
  have hcont' : ∀ᵐ r ∂(Q.restrict S).map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 hcont
  obtain ⟨hH,hR⟩ := aemeasurable_radial_record_rest hcont' a hσ
  change Given (Q.restrict S) (fun p : DiskPair => p.1.record a (σ p.1)) (fun p : DiskPair => (p.1.rest (σ p.1),p.1.rechart (a.strength q) (chi q) b (σ p.1) p.2)) (fun z => L z.2.2)
  rw [hQ]
  exact given_map_of_comp_ae hW (hQ ▸ hH.comp_measurable measurable_fst)
    (hQ ▸ ((hR.comp_measurable measurable_fst).prodMk hField)) hG

end IGBlueprint.Lib.N21_1Pair
