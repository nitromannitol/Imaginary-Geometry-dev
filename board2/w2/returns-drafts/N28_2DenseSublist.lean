import IGBlueprint.Capacity

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Restrict a prescribed dense list to a nonempty physical open
subwindow, retaining the original global labels. The list remains
dense in the subwindow. -/
theorem dense_sublist {U V : Window} (hVU : V≤U) (hV : (points V).Nonempty)
    {z : ℕ→ℂ} (hz : denseList U z) : ∃ i : ℕ→ℕ,denseList V (z ∘ i) := by
  obtain ⟨w,hw⟩ := hV
  have hwC := hz.2 (hVU hw)
  obtain ⟨_,hmem,⟨n₀,rfl⟩⟩ := mem_closure_iff.1 hwC (points V) V.isOpen hw
  let i (n : ℕ) := if z n∈points V then n else n₀
  refine ⟨i,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    dsimp [i]
    split <;> assumption
  · intro x hx
    apply mem_closure_iff.2
    intro A hAo hxA
    obtain ⟨y,hy,⟨n,rfl⟩⟩ := mem_closure_iff.1 (hz.2 (hVU hx)) (A∩points V)
      (hAo.inter V.isOpen) ⟨hxA,hx⟩
    have hi : i n=n := if_pos hy.2
    exact ⟨z n,hy.1,⟨n,by simp [Function.comp_apply,hi]⟩⟩

end IGBlueprint.Lib.N28_2
