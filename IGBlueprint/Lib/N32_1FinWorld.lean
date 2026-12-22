import IGBlueprint.Lib.N31_6Fin
import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.S27Arrival

/-!
# Node 32.1: the rays at the angles `±π/2` form a `World`

`worldStep`: for a countable set of seeds, all fields of `World` hold almost surely: the contact rules of equal
angles (27.5, 28.2; also for equal seeds), of the two opposite angles (`ae_nr`), the order of the lifts of the two rays from
one seed (29.2) and coalescence (28.4). `World.oL` compares `π/2` with `-π/2`, but its height is that of a turn by `+π`;
the second angle is read as `π/2 + π` by `ray_turn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin

theorem hd_turn (k θ : ℝ) : hd k θ (θ + π) = hd k 0 (0 + π) := by unfold hd; ring

/-- **The rays of the two angles `±π/2` from a countable set form a `World`.** -/
theorem worldStep : WorldStep := by
  intro k hk F hF S hS
  have h1 : Frozen27_1 := @IGBlueprint.n27_1
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have h29 : Frozen29_2 := @IGBlueprint.n29_2
  have hG := (graph28_3 h27 h28 hk).1
  have two : ∀ {p : ℂ → ℂ → PlaneField → Prop}, (∀ u v, ∀ᵐ h ∂plaw (sd k), p u v h) →
      ∀ᵐ h ∂plaw (sd k), ∀ u ∈ S, ∀ v ∈ S, p u v h := fun hp =>
    (ae_ball_iff hS).2 fun u _ => (ae_ball_iff hS).2 fun v _ => hp u v
  have hne : ∀ θ : ℝ, ∀ᵐ h ∂plaw (sd k), ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ t, ln F θ u h t ≠ v := fun θ =>
    two fun u v => by
      by_cases huv : u = v
      · exact .of_forall fun h hn => absurd huv hn
      · exact (ae_ne hk hF θ huv).mono fun h hh _ => hh
  -- the angles `π/2` and `-π/2 + 2π`
  have e1 : (-π / 2 : ℝ) + π = π / 2 := by ring
  have e2 : (π / 2 : ℝ) + π = -π / 2 + (1 : ℤ) * (2 * π) := by push_cast; ring
  have a1 : Apart (-π / 2) (π / 2) := e1 ▸ apart_pi (-π / 2)
  have a2 : Apart (π / 2) (π / 2 + π) := apart_pi (π / 2)
  have t2 : ∀ u h, ray F (π / 2 + π) u h = ray F (-π / 2) u h := fun u h => by rw [e2, ray_turn hk]
  have l2 : ∀ u h, ln F (π / 2 + π) u h = ln F (-π / 2) u h := fun u h => by unfold ln; rw [t2]
  have d1 : hd k (-π / 2) (π / 2) = hd k 0 (0 + π) := by rw [← hd_turn k (-π / 2), e1]
  have oL : ∀ᵐ h ∂plaw (sd k), ∀ v ∈ S, ∀ u ∈ S, ∀ s t, ln F (π / 2) v h s = ln F (-π / 2) u h t →
      NR k (hd k 0 (0 + π)) (ln F (π / 2) v h) (ln F (-π / 2) u h) s t := two fun v u => by
    filter_upwards [ae_nr h27 h28 hk hF a2 v u] with h hh
    rwa [l2, hd_turn] at hh
  have oR : ∀ᵐ h ∂plaw (sd k), ∀ v ∈ S, ∀ u ∈ S, ∀ s t, ln F (-π / 2) v h s = ln F (π / 2) u h t →
      NR k (hd k 0 (0 + π)) (ln F (-π / 2) v h) (ln F (π / 2) u h) s t := two fun v u => by
    filter_upwards [ae_nr h27 h28 hk hF a1 v u] with h hh
    rwa [d1] at hh
  have alt : ∀ᵐ h ∂plaw (sd k), ∀ u ∈ S, ∃ d, Alt (ray F (π / 2) u h) (ray F (-π / 2) u h) d :=
    (ae_ball_iff hS).2 fun u _ => by
      filter_upwards [ae_alt h29 hk hF a2 u] with h hh
      rwa [t2] at hh
  filter_upwards [(ae_ball_iff hS).2 fun u _ => ae_ray hk hF (π / 2) u,
    (ae_ball_iff hS).2 fun u _ => ae_ray hk hF (-π / 2) u, alt,
    two fun u v => ae_contact h27 h28 hk hG hF (π / 2) u v,
    two fun u v => ae_contact h27 h28 hk hG hF (-π / 2) u v, oL, oR, hne (π / 2), hne (-π / 2),
    two fun u v => ae_mrg h1 h27 h28 hk hG hF (π / 2) u v,
    two fun u v => ae_mrg h1 h27 h28 hk hG hF (-π / 2) u v]
    with h nL nR alt cL cR oL oR neL neR mL mR
  exact
    { flow := hk
      nL := nL
      nR := nR
      alt := alt
      cL := fun u hu v hv s t hst => (cL u hu v hv s t hst).1
      cR := fun u hu v hv s t hst => (cR u hu v hv s t hst).1
      oL := oL
      oR := oR
      neL := neL
      neR := neR
      mL := mL
      mR := mR }

end IGBlueprint.Lib.N32_1Fin
