import IGBlueprint.Lib.N42_4FinTop

/-!
# Node 42.4: the assembly

`n42_4_of_steps`: the statement of node 42.4 from its four steps and node 40.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)

variable {p : Seed} {K : ℝ} {D : PlaneDictionary} {A : Set ℝ}

/-- The angle of a plan before its change `i`. -/
theorem angle_mem {u : StrictPlan} (hu : D.offers A u) (i : ℕ) :
    ((u.changes.take i).getLast?.map Prod.snd).getD u.first ∈ A := by
  rcases h : (u.changes.take i).getLast? with - | y
  · exact hu.1
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_of_mem_take (List.mem_of_getLast? h))
    show y.2 ∈ A
    rw [← hj]; exact (hu.2 j).1

theorem change_mem {u : StrictPlan} (hu : D.offers A u) {y : PlaneStop × ℝ} (hy : y ∈ u.changes) :
    y.2 ∈ A ∧ ∃ θ ∈ A, ∃ n, y.1 = D θ n := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hy
  exact ⟨(hu.2 j).1, _, angle_mem hu j, (hu.2 j).2⟩

/-- A dictionary offers countably many plans with angles in a countable set. -/
theorem countable_offers (D : PlaneDictionary) (hA : A.Countable) : {u | D.offers A u}.Countable := by
  let S : Set (PlaneStop × ℝ) := {y | y.2 ∈ A ∧ ∃ θ ∈ A, ∃ n, y.1 = D θ n}
  have hS : S.Countable := by
    have : Countable A := hA
    refine (countable_range fun x : A × ℕ × A => ((D x.1 x.2.1, (x.2.2 : ℝ)) : PlaneStop × ℝ)).mono ?_
    rintro ⟨s, b⟩ ⟨hb, θ, hθ, n, rfl⟩
    exact ⟨(⟨θ, hθ⟩, n, ⟨b, hb⟩), rfl⟩
  have : Countable A := hA
  have : Countable S := hS
  refine (countable_range fun x : A × List S => (⟨x.1, x.2.map Subtype.val⟩ : StrictPlan)).mono ?_
  rintro ⟨a, L⟩ hu
  have h1 : ∀ y ∈ L, y ∈ S := fun y hy => change_mem hu hy
  lift L to List S using h1
  exact ⟨(⟨a, hu.1⟩, L), rfl⟩

theorem countable_rational : rationalAngles.Countable := (countable_range _).mono inter_subset_right

theorem offers_valid (hD : dense D p rationalAngles) {u : StrictPlan} (hu : D.offers rationalAngles u) : u.valid :=
  ⟨hu.1.1, fun y hy => by
    obtain ⟨h1, θ, hθ, n, h2⟩ := change_mem hu hy
    exact ⟨h2 ▸ hD.1 θ hθ n, h1.1⟩⟩

/-- **Node 42.4 from its steps.** -/
theorem n42_4_of_steps (h403 : Repaired40_3) (hI : InStep) (hO : OutStep) (hL : LawStep) (hC : ChordStep) : Stm42_4 := by
  intro K p D hp hD
  have hc := countable_offers D countable_rational
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ u, D.offers rationalAngles u → Fct p u (sectorField p x) :=
    (ae_ball_iff hc).2 fun u hu => (ae_fct h403 hp (offers_valid hD hu)).mono fun x hx => hx.1
  have hq : p.q = dual K := hp.2.1
  have h2 := hL K p (fun g => ChordOK K (gchord K g)) hp (by rw [hq]; exact hC K hp.1)
  filter_upwards [ae_wls hp, N40_4Fin.shapeStep K p hp, h1, hI K p D hp hD, hO K p D hp hD, h2] with x a1 a2 a3 a4 a5 a6
  exact ranges_of a1 a2 a3 a4 a5 a6

end IGBlueprint.Lib.N42_4Fin
