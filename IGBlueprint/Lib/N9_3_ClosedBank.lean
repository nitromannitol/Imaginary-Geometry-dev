import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail

set_option autoImplicit false

/-! 9.3/43. The closed bank of a strip chart. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem ClosedBank {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b)
    (s : Side) :
    f '' closure s.physicalRay ⊆ bank f s ∪ {a,b} := by
  rintro _ ⟨q, hq, rfl⟩
  have hsub : s.physicalRay ⊆ closure half := by
    rintro _ ⟨x, _, rfl⟩
    exact N4_5J.realPt_mem_closure _
  have hfar : ∀ O : Set ℂ, IsOpen O → (∀ x ∈ s.ray, (x:ℂ) ∉ O) → ∀ z ∈ O,
      pt z ∉ closure s.physicalRay := by
    intro O hO h z hz hcl
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hcl (pt '' O)
      (OnePoint.isOpenEmbedding_coe.isOpenMap O hO) ⟨z, hz, rfl⟩
    obtain ⟨z', hz', rfl⟩ := hw1
    obtain ⟨x, hx, hxz⟩ := hw2
    have : (x:ℂ) = z' := OnePoint.coe_injective hxz
    exact h x hx (this ▸ hz')
  rcases N7_3.closure_half_cases s (closure_minimal hsub isClosed_closure hq) with
    h | h | ⟨z, hz, h⟩ | h | h
  · right; right; rw [h]; exact hf.1.2.2
  · right; left; rw [h]; exact hf.1.2.1
  · exfalso
    refine hfar {w : ℂ | 0 < w.im} (isOpen_lt continuous_const Complex.continuous_im) ?_ z hz (h ▸ hq)
    intro x _ hx
    simp at hx
  · exact Or.inl ⟨q, h, rfl⟩
  · exfalso
    obtain ⟨y, hy, rfl⟩ := h
    refine hfar {w : ℂ | s.sign * w.re < 0}
      (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const) ?_ (y:ℂ) ?_ hq
    · intro x hx hx'
      have h1 : 0 < s.sign * x := hx
      have h2 : s.sign * x < 0 := by simpa using hx'
      linarith
    · have h1 : 0 < s.opp.sign * y := hy
      have hos : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.opp, Side.sign]
      rw [hos, neg_mul] at h1
      show s.sign * (y:ℂ).re < 0
      simpa using by linarith

end IGBlueprint.Lib.N9_3
