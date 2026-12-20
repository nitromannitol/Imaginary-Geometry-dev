import IGBlueprint.Lib.N24_4ObservedMix
import IGBlueprint.Lib.N24_4Ray
import IGBlueprint.Lib.N24_4Compare
import IGBlueprint.Lib.N24_5H

/-! The ray of an entrance coupling has the versions and the mixing
property needed for the projected characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N24_5

variable {p : Seed} {J : Measure (PlanePair p)}

theorem entrance_regular (hp : p.good) (hJ : IsEntrance p J) :
    (∀ᵐ x ∂J, x.1 ∈ Good) ∧ (∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0)) ∧
    (∀ᵐ x ∂J, Tendsto x.1.η atTop (Bornology.cobounded ℂ)) := by
  have h : ∀ᵐ x ∂J.map Prod.fst, x ∈ Good ∧ x.U 0 = fracTurn (x.U 0) ∧
      Tendsto x.η atTop (Bornology.cobounded ℂ) := by
    rw [hJ.1.1]
    filter_upwards [(planeLaw_rayLaw hp).2.1,(n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with a ha ht
    obtain ⟨hu,he⟩ := N20_0.continuous_of_generated ha.1
    exact ⟨⟨hu,he,ha.2.1⟩,ha.2.2,tendsto_cobounded_of_pt ht⟩
  have hh := ae_of_ae_map measurable_fst.aemeasurable h
  exact ⟨hh.mono fun _ hx => hx.1,hh.mono fun _ hx => hx.2.1,hh.mono fun _ hx => hx.2.2⟩

theorem entrance_ray_mix (hp : p.good) (hJ : IsEntrance p J) {d : ℝ} (hd : 0 < d)
    (hT : MeasurePreserving (rescale p d) J J)
    (A B : Set (PlanePair p)) (hA : MeasurableSet[readSigma J Prod.fst] A)
    (hB : MeasurableSet[readSigma J Prod.fst] B) :
    Tendsto (corr J (rescale p d) A B) atTop (𝓝 (J.real A * J.real B)) := by
  refine observed_mix hT measurable_fst (measurable_viewedAt d)
    (.of_forall fun _ => rfl) ?_ A B hA hB
  rw [hJ.1.1]
  exact (mix_ray hp.1 hp.2 (planeLaw_rayLaw hp) hd).2

end IGBlueprint.Lib.N24_4
