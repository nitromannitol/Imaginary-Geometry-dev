import IGBlueprint.Lib.N28_2ClockGerm

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- A flattening of the helper's directed local arc flattens the
original arc with its increasing local clock. -/
theorem straight {k : ℝ} {a A : Passage} {s u : ℝ} (M : LocalClockMatch k a A s u)
    {f : Flattening} (h : f.straight A u) : f.straight a s := by
  obtain ⟨hL,h0,N,hN,hmono,hreal⟩ := h
  have hs := mem_of_mem_nhds M.nhds
  have hR : Tendsto M.R (𝓝 s) (𝓝 u) := by
    rw [← M.center]
    exact (M.cont s hs).continuousAt M.nhds
  let K := M.J ∩ M.R ⁻¹' N
  have hK : K ∈ 𝓝 s := inter_mem M.nhds (hR hN)
  refine ⟨hL,by rw [← M.pos_center]; exact h0,K,hK,?_,?_⟩
  · intro x hx y hy hxy
    rw [← M.pos x hx.1,← M.pos y hy.1]
    exact hmono hx.2 hy.2 (M.mono hx.1 hy.1 hxy)
  · intro x hx
    rw [← M.pos x hx.1]
    exact hreal (M.R x) hx.2

/-- Left-hand predicates of the physical points are identical under
a directed local clock correspondence. -/
theorem eventually_left_pos {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (P : ℂ → Prop) :
    (∀ᶠ x in 𝓝[<] s, P (a.pos x)) ↔ ∀ᶠ y in 𝓝[<] u, P (A.pos y) := by
  have hEq : ∀ᶠ x in 𝓝[<] s, P (a.pos x) ↔ P (A.pos (M.R x)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds M.nhds] with x hx
    rw [M.pos x hx]
  rw [eventually_congr hEq]
  simpa only [M.center] using eventually_left_clock_iff M.nhds M.mono M.cont (P ∘ A.pos)

/-- Right-hand predicates of the physical points are identical under
a directed local clock correspondence. -/
theorem eventually_right_pos {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (P : ℂ → Prop) :
    (∀ᶠ x in 𝓝[>] s, P (a.pos x)) ↔ ∀ᶠ y in 𝓝[>] u, P (A.pos y) := by
  have hEq : ∀ᶠ x in 𝓝[>] s, P (a.pos x) ↔ P (A.pos (M.R x)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds M.nhds] with x hx
    rw [M.pos x hx]
  rw [eventually_congr hEq]
  simpa only [M.center] using eventually_right_clock_iff M.nhds M.mono M.cont (P ∘ A.pos)

/-- Frequent one-sided physical predicates transfer as well. -/
theorem frequently_left_pos {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (P : ℂ → Prop) :
    (∃ᶠ x in 𝓝[<] s, P (a.pos x)) ↔ ∃ᶠ y in 𝓝[<] u, P (A.pos y) := by
  exact not_congr (M.eventually_left_pos (fun z => ¬ P z))

theorem frequently_right_pos {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (P : ℂ → Prop) :
    (∃ᶠ x in 𝓝[>] s, P (a.pos x)) ↔ ∃ᶠ y in 𝓝[>] u, P (A.pos y) := by
  exact not_congr (M.eventually_right_pos (fun z => ¬ P z))

/-- The actual incoming side and crossing side are preserved by the
clock correspondence. -/
theorem fromSide_iff {k : ℝ} {a A : Passage} {s u : ℝ} (M : LocalClockMatch k a A s u)
    (f : Flattening) (e : Side) : f.fromSide e a s ↔ f.fromSide e A u :=
  and_congr (M.eventually_left_pos (fun z => 0 ≤ -e.sign * (f.F z).im))
    (M.frequently_left_pos (fun z => 0 < -e.sign * (f.F z).im))

theorem switched_iff {k : ℝ} {a A : Passage} {s u : ℝ} (M : LocalClockMatch k a A s u)
    (f : Flattening) (e : Side) : f.switched e a s ↔ f.switched e A u :=
  and_congr (M.frequently_left_pos (fun z => 0 < -e.sign * (f.F z).im))
    (M.frequently_right_pos (fun z => 0 < -e.opp.sign * (f.F z).im))

end LocalClockMatch

end IGBlueprint.Lib.N28_2
