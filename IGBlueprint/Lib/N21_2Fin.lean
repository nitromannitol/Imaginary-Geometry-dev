import IGBlueprint.Lib.N21_2FinAll
import IGBlueprint.S21Radial

/-! # Node 21.2 from node 21.1

`n21_2_of` proves the exact type of the frozen node 21.2, with the definitions of its statement file
written out, from the exact statement of node 21.1. The only part of node 21.1 which is used is the
existence of the disk kernels. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

/-- **Node 21.2 for one seed, from the disk kernels of the seed.** -/
theorem n21_2_of_kernels (p : Seed) (hp : p.good) (h21 : ∃ L, DiskKernels p.q p.b p.C L) :
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
      (∀ᵐ x ∂J, x.1.canonical) ∧
      ∃ L, DiskKernels p.q p.b p.C L ∧
        ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
          Given J (fun x => x.1.record p.ρ (τ x.1))
            (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
            (fun z => (L z.2.2).map fun x : DiskPair => (x.1, reduceField p.r (restrictField punctured x.2))) := by
  have : Fact p.good := ⟨hp⟩
  refine ⟨N21_2.existsUnique_isWPField_seed hp, ?_⟩
  obtain ⟨L, hL⟩ := h21
  obtain ⟨K, hKm, hK⟩ := exists_fibre hL.1
  obtain ⟨J, hJ⟩ := exists_glue (p := p) K hL hK
  exact ⟨J, ⟨hJ.fst, hJ.snd⟩, glue_prescription K hL hK hJ, hJ.ae_ray K (ae_canonical.mono fun e he => he.1),
    L, hL, fun τ hτ => exterior_given hL hK hJ hτ⟩

/-- **Node 21.2 from the exact statement of node 21.1.** -/
theorem n21_2_of
    (h21 : ∀ (q b C : ℝ), 0 < q →
      (∀ a : CircleWord, a.ordered →
        let μ := b / Real.sqrt q
        a.boundary q C ∧ (∃! ν : Measure Radial, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
          ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed)) ∧
      ∃ L, DiskKernels q b C L)
    (p : Seed) (hp : p.good) :
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
      (∀ᵐ x ∂J, x.1.canonical) ∧
      ∃ L, DiskKernels p.q p.b p.C L ∧
        ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
          Given J (fun x => x.1.record p.ρ (τ x.1))
            (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
            (fun z => (L z.2.2).map fun x : DiskPair => (x.1, reduceField p.r (restrictField punctured x.2))) :=
  n21_2_of_kernels p hp (h21 p.q p.b p.C hp.1).2

end IGBlueprint.Lib.N21_2Fin
