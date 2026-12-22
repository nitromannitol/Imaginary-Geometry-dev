import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.Lib.N31_2FinNet
import IGBlueprint.S31Nets

/-!
# Node 32.1, the step `NetsStep`

`netsStep`: almost surely the rays of a given angle from the dyadic points of a disc are joined, inside the disc of twice the
radius, to finitely many of them. This is the first conclusion of 31.1 (sealed) for the angle `θ`; the proof is that of
`N31_2Fin.netStep`, where the angle is `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (ae_tame)
open IGBlueprint.Lib.N31_2Fin (Nets dy dy_countable dy_nonempty nets_of_joiningNets)

/-- **Finite nets, for the rays of any angle.** -/
theorem netsStep : NetsStep := by
  intro k hk F hF θ
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  obtain ⟨z, hz⟩ := dy_countable.exists_eq_range dy_nonempty
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF θ (z i)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  have h1 := (IGBlueprint.n31_1 (plaw (sd k)) (.plane (sd k).r) k θ z id (fun h i => S i h) hfam hz.symm).1 rfl
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ a ∈ dy, ∀ b ∈ dy, Mrg (ln F θ a g) (ln F θ b g) :=
    (ae_ball_iff dy_countable).2 fun a _ => (ae_ball_iff dy_countable).2 fun b _ =>
      ae_mrg IGBlueprint.n27_1 IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF θ a b
  filter_upwards [h1, h2, ae_tame hk hF θ, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF θ (z i)]
    with g a1 a2 a3 a4 a5
  refine nets_of_joiningNets (L := fun w => ln F θ w g) a3 a2 hz.symm (fun i => ?_) a1
  obtain ⟨j, hj⟩ := a4 i
  show Ray.limitPath ⊤ (z i) (S i g) = _
  rw [hj]
  exact (a5 i).limitPath j (z i)

end IGBlueprint.Lib.N32_1Fin
