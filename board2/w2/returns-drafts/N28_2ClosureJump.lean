import IGBlueprint.Lib.N28_2GateRecord
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At either endpoint of the separator interval the two actual
circle marks coincide, so the two jumps of the circular mean add to
the conic return height. -/
theorem closure_jump {a : PlaneRay} {p : Seed} {s : ℝ}
    (hs : a.X s = 0 ∨ a.X s = fullTurn) :
    (a.lifted p.ρ s).jumps p.q (-(a.U s)) = p.r := by
  have he : cis (-(a.V s)) = cis (-(a.U s)) := by
    unfold PlaneRay.V
    rcases hs with h | h
    · rw [h,add_zero]
    · rw [h,show -(a.U s+fullTurn) = -a.U s-2*π by unfold fullTurn; ring]
      exact PlaneTurn.cis_sub_two_pi _
  unfold CircleWord.jumps PlaneRay.lifted CircleWord.reciprocal
  change lam p.q * ((if cis (-a.U s) = cis (-a.U s) then 2 else 0) +
    ∑ i : Fin 1, if cis (-a.U s) = cis (-(a.V s)) then p.ρ else 0) = p.r
  rw [if_pos rfl,if_pos he.symm,Fin.sum_univ_one]
  unfold Seed.r
  ring

/-- The actual one-sided circular mean at a closed loop has the
sum of both incident jumps, in either separator orientation. -/
theorem closure_one_sided_banks {a : PlaneRay} {p : Seed} {s : ℝ}
    (hs : a.X s = 0 ∨ a.X s = fullTurn) :
    ∃ y : ℝ,
      Tendsto ((a.lifted p.ρ s).harmonic p.q p.C ∘ cis) (𝓝[<] (-a.U s)) (𝓝 y) ∧
      Tendsto ((a.lifted p.ρ s).harmonic p.q p.C ∘ cis) (𝓝[>] (-a.U s)) (𝓝 (y+p.r)) := by
  obtain ⟨y,hy,hz⟩ := ((N21_1.boundary (a.lifted p.ρ s) p.q p.C).2 (-a.U s)).2
  exact ⟨y,hy,by simpa only [closure_jump hs] using hz⟩

end IGBlueprint.Lib.N28_2
