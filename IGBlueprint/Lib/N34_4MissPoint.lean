import IGBlueprint.S31NetsData
import IGBlueprint.S31BanksData
import IGBlueprint.Lib.N28_4Polarity
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.PlaneTurn

/-! Node 34.4: a flow line from `w` almost surely does not hit a given other point.

Piece `miss_point` of `tasks/34.4/RoomMergeRoot.lean`: the point is polar for the unmarked ray,
and the whole branch of a sample is its seed, the ray of an index of that unmarked ray, and `∞`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- A flow line from `w` a.s. does not hit a given other point. -/
theorem miss_point (k : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (hk : 2 < k) (hu : k < 4)
    (hp : IsProbabilityMeasure P) (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w q : ℂ) (hq : q ≠ w)
    (Lθ : Ω → Ray) (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∀ t ∈ Icc (0:ℝ) 1, (planeBranch w (Lθ x)).run t ≠ pt q := by
  have hfl : flowing k := ⟨by linarith, hu⟩
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hfl
  have hq4 : (Seed.flow k 0 0).q < 4 := hu
  have hQ : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.generated ∧
      Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ q - w ∉ range e.η := by
    obtain ⟨F, hF⟩ := N24_5.exists_F hgood
    filter_upwards [hF, N28_4.polarity _ hgood hq4 (sub_ne_zero.2 hq)] with e he hm
    exact ⟨he.1, he.2.2.2.1, hm⟩
  filter_upwards [N34_3.ae_sample hgood hLθ.2.2 hQ] with x ⟨e, ⟨hg, ht, hm⟩, i, hi⟩
  intro t htI heq
  have hbr : planeBranch w (Lθ x) = planeBranch w e.sequence := by
    rw [hi, ← PlaneTurn.sequence_addIndex, PlaneTurn.planeBranch_addIndex]
  have htr : pt q ∈ (planeBranch w e.sequence).trace := by
    rw [← hbr, ← heq]
    exact ⟨t, htI, rfl⟩
  rw [(N34_3.planeBranch_facts hg ht w).2.2.1] at htr
  rcases htr with h1 | h1 | ⟨s, hs⟩
  · exact hq (OnePoint.coe_injective h1)
  · exact OnePoint.coe_ne_infty q h1
  · exact hm ⟨s, eq_sub_of_add_eq (OnePoint.coe_injective hs)⟩

end IGBlueprint.Lib.N34_4

end
