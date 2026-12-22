import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! A closed set containing a suffix of every late part of a curve contains its trace. -/

theorem SuffixClosure (a : Curve) (Z : Region) (hz : IsClosed Z)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo (0:ℝ) t, ∃ (b : Curve) (s : ℝ),
      s ∈ Ioo (0:ℝ) 1 ∧ a.part r 1 = b.part s 1 ∧ b.trace ⊆ Z) :
    a.trace ⊆ Z := by
  have hI : Ioo (0:ℝ) 1 ⊆ a.run ⁻¹' Z := by
    intro t ht
    obtain ⟨r, hr, b, s, hs, heq, hbZ⟩ := h t ht
    have h1 : a.run t ∈ (a.part r 1).trace := by
      rw [N15_1.trace_part a hr.1.le (hr.2.trans ht.2).le le_rfl]
      exact ⟨t, ⟨hr.2.le, ht.2.le⟩, rfl⟩
    rw [heq, N15_1.trace_part b hs.1.le hs.2.le le_rfl] at h1
    obtain ⟨u, hu, hue⟩ := h1
    show a.run t ∈ Z
    rw [← hue]
    exact hbZ ⟨u, ⟨hs.1.le.trans hu.1, hu.2⟩, rfl⟩
  have hcl : closure (Ioo (0:ℝ) 1) ⊆ a.run ⁻¹' Z :=
    closure_minimal hI (hz.preimage (N17_2Window.continuous_run a))
  rw [closure_Ioo zero_ne_one] at hcl
  rintro z ⟨t, ht, rfl⟩
  exact hcl ht

end IGBlueprint.Lib.N40_1
