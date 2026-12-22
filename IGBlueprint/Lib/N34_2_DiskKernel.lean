import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial measurable_decodeRadial decodeRadial_encode)
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/08. -/
theorem DiskKernel (hp : p.good) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ) :
    ∃ L : Kernel (ℝ × Y × CircleWord) DiskPair, IsMarkovKernel L ∧
      Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L := by

  have hfin : IsFiniteMeasure (d.law P j) := (SurveyProbability hp P d hd).2 j
  have hT := TailRead P d hd j
  have hC : AEMeasurable (d.chart j) (d.law P j) := ((ht j).2).2.1
  have hZ : AEMeasurable (d.Z j) (d.law P j) := by
    have h := hd.2.2 j; exact h.2.1
  letI := upgradeStandardBorel DiskField
  haveI : Nonempty DiskField := ⟨0⟩
  let F : Ω → RadialCode × DiskField := fun x => (encodeRadial (d.tail j x), d.chart j x)
  have hF : AEMeasurable F (d.law P j) :=
    (measurable_encodeRadial.comp_aemeasurable hT).prodMk hC
  haveI : Nonempty RadialCode := ⟨encodeRadial default⟩
  have hG := N21_2.given_condDistrib hZ hF
  have hm : Measurable (Prod.map decodeRadial (id : DiskField → DiskField)) :=
    measurable_decodeRadial.prodMap measurable_id
  let L := (condDistrib F (d.Z j) (d.law P j)).map (Prod.map decodeRadial (id : DiskField → DiskField))
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hm
  have hL := N21_2.given_recode hG (R := id) measurable_id
    (S := fun q => Prod.map decodeRadial (id : DiskField → DiskField) q.2)
    (hm.comp measurable_snd) L (ae_of_all _ fun z => (Kernel.map_apply _ hm z).symm)
  have hae : ∀ᵐ x ∂(d.law P j),
      (decodeRadial (encodeRadial (d.tail j x)), d.chart j x) = (d.tail j x, d.chart j x) := by
    filter_upwards [ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx
    have h := (Tail (d.e x) hx.1 (d.s j x) (d.turn j x) 0 p).1
    exact Prod.ext (decodeRadial_encode ⟨h.1, h.2.1⟩) rfl
  refine ⟨L, inferInstance, hL.1, hL.2.1.congr hae, hL.2.2.1, hL.2.2.2.1, fun A B hA hB => ?_⟩
  refine (measure_congr (hae.mono fun x hx => ?_)).trans (hL.2.2.2.2 A B hA hB)
  change (d.Z j x ∈ A ∧ (d.tail j x, d.chart j x) ∈ B) =
    (d.Z j x ∈ A ∧ (decodeRadial (encodeRadial (d.tail j x)), d.chart j x) ∈ B)
  rw [hx]

end IGBlueprint.Lib.N34_2
