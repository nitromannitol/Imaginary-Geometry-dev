import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2WindowUnique

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/09. -/
theorem KernelMarginal (hp : p.good) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ) (L : Kernel (ℝ × Y × CircleWord) DiskPair) [IsMarkovKernel L]
    (hL : Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L) :
    ∀ᵐ z ∂(d.law P j).map (d.Z j), z.2.2.legal ∧ (L z).map Prod.snd = gffLaw dWin (z.2.2.harmonic p.q (p.C+p.P)) := by

  have hfin : IsFiniteMeasure (d.law P j) := (SurveyProbability hp P d hd).2 j
  have hZ : AEMeasurable (d.Z j) (d.law P j) := by
    have h := hd.2.2 j; exact h.2.1
  letI := upgradeStandardBorel DiskField
  haveI : Nonempty DiskField := ⟨0⟩
  have hset : MeasurableSet {z : ℝ × Y × CircleWord |
      z.2.2 ∈ N20_0.reciprocalSet p.ρ ∧ z.2.2.ordered} :=
    ((measurable_snd.comp measurable_snd) (N20_0.measurableSet_reciprocalSet p.ρ)).inter
      ((measurable_snd.comp measurable_snd) N21_2.measurableSet_circleOrdered)
  have hw : ∀ᵐ x ∂(d.law P j), (d.Z j x).2.2 ∈ N20_0.reciprocalSet p.ρ ∧ (d.Z j x).2.2.ordered := by
    filter_upwards [ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx
    exact ⟨⟨rfl, ⟨_, rfl, rfl⟩⟩, (Reciprocal hp (d.e x) hx.1 (d.s j x) (d.turn j x)).1.1⟩
  have hleg : ∀ᵐ z ∂(d.law P j).map (d.Z j), z.2.2.legal := by
    filter_upwards [(ae_map_iff hZ hset).2 hw] with z hz
    have e := N20_0.eq_reciprocal_of_mem hz.1
    have ho := hz.2
    rw [e] at ho ⊢
    exact legal_reciprocal hp.2 _ _ ho
  haveI : IsMarkovKernel (L.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
  have h1 := N21_2.given_recode hL (R := id) measurable_id
    (S := fun q => q.2.2) (measurable_snd.comp measurable_snd) (L.map Prod.snd)
    (ae_of_all _ fun z => (Kernel.map_apply _ measurable_snd z).symm)
  obtain ⟨κ1, hκ1, hc1, he1⟩ := N1_1.map_pair_eq_compProd h1
  obtain ⟨κ2, hκ2, hc2, he2⟩ := N1_1.map_pair_eq_compProd ((ht j).2)
  have heq : ∀ᵐ z ∂(d.law P j).map (d.Z j), κ1 z = κ2 z :=
    Kernel.ae_eq_of_compProd_eq (he1.symm.trans he2)
  have hc1' : ∀ᵐ z ∂(d.law P j).map (d.Z j), κ1 z = (L.map Prod.snd) z := hc1
  filter_upwards [hleg, hc1', hc2, heq] with z a b c e
  refine ⟨a, ?_⟩
  rw [← Kernel.map_apply _ measurable_snd, ← b, e, c]

end IGBlueprint.Lib.N34_2
