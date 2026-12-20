import IGBlueprint.Lib.N28_3RayKernel
import Mathlib.Probability.Kernel.Composition.Prod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

abbrev ReplicaSpace (p : Seed) := WPField p.r × PlaneRay × PlaneRay

/-- Two genuine conditional independent rays, with the original regular
field as the first coordinate of the joint sampling law. -/
def replicaLaw (p : Seed) (Q : Kernel (WPField p.r) PlaneRay) : Measure (ReplicaSpace p) :=
  wpField p.r ⊗ₘ (Q ×ₖ Q)

theorem replicaLaw_field {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q] :
    (replicaLaw p Q).map Prod.fst = wpField p.r := by
  haveI := (N24_5.isProb_entrance hp)
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.map_snd_entrance hp]; infer_instance
  exact Measure.fst_compProd _ _

/-- The swapped entrance measure is exactly the product of its field
marginal with the specified conditional probability kernel. -/
theorem entrance_swap_eq_condProduct {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay)
    [IsMarkovKernel Q] (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _)) :
    (entrance p).map (fun x => (x.2,x.1)) = wpField p.r ⊗ₘ Q := by
  haveI := N24_5.isProb_entrance hp
  obtain ⟨κ,hκ,hκQ,h⟩ := N1_1.map_pair_eq_compProd hQ
  rw [N24_5.map_snd_entrance hp] at hκQ h
  rw [h,Measure.compProd_congr hκQ]

/-- Either original ray/field projection of the replica law has exactly the
entrance law, including its entire capacity-ray coordinate. -/
theorem replicaLaw_pair {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay)
    [IsMarkovKernel Q] (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _)) :
    (replicaLaw p Q).map (fun z => (z.2.1,z.1)) = entrance p ∧
    (replicaLaw p Q).map (fun z => (z.2.2,z.1)) = entrance p := by
  haveI := N24_5.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.map_snd_entrance hp]; infer_instance
  haveI : IsProbabilityMeasure (replicaLaw p Q) := inferInstanceAs (IsProbabilityMeasure (wpField p.r ⊗ₘ (Q ×ₖ Q)))
  have hL : Measurable (fun z : ReplicaSpace p => (z.1,z.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hR : Measurable (fun z : ReplicaSpace p => (z.1,z.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hlaw := entrance_swap_eq_condProduct hp Q hQ
  have hl : (replicaLaw p Q).map (fun z => (z.1,z.2.1)) = wpField p.r ⊗ₘ Q := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hL (hA.prod hB)]
    have he : (fun z : ReplicaSpace p => (z.1,z.2.1)) ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ univ) := by ext z; simp
    rw [he,replicaLaw]
    rw [Measure.compProd_apply_prod hA (hB.prod MeasurableSet.univ),Measure.compProd_apply_prod hA hB]
    simp only [Kernel.prod_apply_prod,measure_univ,mul_one]
  have hr : (replicaLaw p Q).map (fun z => (z.1,z.2.2)) = wpField p.r ⊗ₘ Q := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hR (hA.prod hB)]
    have he : (fun z : ReplicaSpace p => (z.1,z.2.2)) ⁻¹' (A ×ˢ B) = A ×ˢ (univ ×ˢ B) := by ext z; simp
    rw [he,replicaLaw]
    rw [Measure.compProd_apply_prod hA (MeasurableSet.univ.prod hB),Measure.compProd_apply_prod hA hB]
    simp only [Kernel.prod_apply_prod,measure_univ,one_mul]
  let S : WPField p.r × PlaneRay → PlanePair p := Prod.swap
  have hS : Measurable S := measurable_snd.prodMk measurable_fst
  have hE : ((entrance p).map (fun x => (x.2,x.1))).map S = entrance p := by
    rw [Measure.map_map hS (measurable_snd.prodMk measurable_fst)]
    exact Measure.map_id
  constructor
  · rw [← hE,hlaw,← hl,Measure.map_map hS hL]
    rfl
  · rw [← hE,hlaw,← hr,Measure.map_map hS hR]
    rfl

/-- A conull predicate of the two original replica coordinates descends to
the literal conditional pair law even if the predicate is not Borel. -/
theorem ae_conditional_pair_of_replica {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    {R : WPField p.r → PlaneRay → PlaneRay → Prop}
    (h : ∀ᵐ z ∂replicaLaw p Q, R z.1 z.2.1 z.2.2) :
    ∀ᵐ y ∂wpField p.r, ∀ᵐ z ∂(Q y).prod (Q y), R y z.1 z.2 := by
  haveI := N24_5.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.map_snd_entrance hp]; infer_instance
  have h' := Measure.ae_ae_of_ae_compProd h
  simpa only [Kernel.prod_apply] using h'

end IGBlueprint.Lib.N28_3
