import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint LQGMetric

/-- At each deterministic entrance cut the radial joint kernel can
be realized on the original stationary plane-ray experiment. -/
theorem exists_plane_disk_cut (p : Seed) (hp : p.good) {L : CircleWord→Measure DiskPair}
    (hL : DiskKernels p.q p.b p.C L) (s : ℝ) :
    ∃ Q : Measure (PlaneRay × DiskField),IsProbabilityMeasure Q ∧ Q.map Prod.fst=p.rayLaw ∧
      Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2))
        (fun z=>L z.2.2) := by
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI := hPL.1
  have hR := (hPL.2.2 s).2.2
  have hOrd : ∀ᵐ z∂p.rayLaw.map (fun e=>e.record p.ρ s),z.2.2.ordered := by
    apply (ae_map_iff hR.1 (measurable_snd.snd measurableSet_circleOrdered)).2
    filter_upwards [hPL.2.1] with e he
    exact initial_ordered ((he.1 s).2.2.2 s le_rfl).1 p.ρ
  obtain ⟨K,hKm,hK⟩ := hL.1.1
  have hLm : AEMeasurable (fun z=>L z.2.2) (p.rayLaw.map (fun e=>e.record p.ρ s)) :=
    (hKm.comp measurable_snd.snd).aemeasurable.congr (hOrd.mono fun z hz=>hK hz)
  have hLp : ∀ᵐ z∂p.rayLaw.map (fun e=>e.record p.ρ s),IsProbabilityMeasure (L z.2.2) :=
    hOrd.mono fun z hz=>hL.1.2 _ hz
  have hMarg : ∀ᵐ z∂p.rayLaw.map (fun e=>e.record p.ρ s),
      (L z.2.2).map Prod.fst=radial p.q (-p.μ) z.2.2 := by
    filter_upwards [hOrd] with z hz
    rw [N21_3.neg_seed_μ]
    exact (hL.2 _ hz).1.1
  exact lift_given_joint hR hLm hLp hMarg

end IGBlueprint.Lib.N21_2
