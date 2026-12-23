import IGBlueprint.Lib.N79_2Steps
import IGBlueprint.Lib.N79_2Cylinder
import IGBlueprint.Lib.N79_2Unique

/-! The harmonic function of an annular cut, in the words of the block Q records.

`b` is the outer datum over one turn (`OuterObservation.boundary` is `jumpSteps jumps`),
`e` the angle on the right edge (`AnnularCut.edgeAngle`, see `N79_2.stripDisk_edge`),
`readSteps b e (2π)` is `AnnularCut.rightBank`, and the five conditions below are
`harmonicCylinder`, with `γ y = r y / 2π`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

open IGBlueprint

/-- The five conditions of `harmonicCylinder`. -/
def IsCylinder (m r driver force a b₁ b₂ : ℝ) (bank : Steps) (u : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 m} ∧
    (∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, u (z + (2 * π : ℝ) * I) = u z) ∧
    (∃ C, ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, |u z| ≤ C) ∧
    (∀ y : ℝ, (∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) →
      Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0)
        (𝓝 (leftData r driver force a b₁ b₂ y + r / (2 * π) * y))) ∧
    (∀ y : ℝ, y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ bank.changes →
      Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] m)
        (𝓝 (rightData r bank.value y + r / (2 * π) * y)))

theorem isCylinder_unique {m r driver force a b₁ b₂ : ℝ} (hm : 0 < m) {bank : Steps}
    {u v : ℂ → ℝ} (hu : IsCylinder m r driver force a b₁ b₂ bank u)
    (hv : IsCylinder m r driver force a b₁ b₂ bank v) :
    ∀ z : ℂ, z.re ∈ Ioo 0 m → u z = v z := by
  obtain ⟨huh, hup, ⟨Cu, huC⟩, hul, hur⟩ := hu
  obtain ⟨hvh, hvp, ⟨Cv, hvC⟩, hvl, hvr⟩ := hv
  set E : Set ℝ := (range fun j : ℤ => driver + 2 * π * j) ∪
    (range fun j : ℤ => force + 2 * π * j) ∪
    ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (bank.changes : Set ℝ) with hE
  have hEc : E.Countable :=
    ((countable_range _).union (countable_range _)).union
      (countable_iUnion fun _ => bank.changes.countable_toSet.image _)
  have hl (y : ℝ) (hy : y ∉ E) : ∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j :=
    fun j => ⟨fun h => hy (Or.inl (Or.inl ⟨j, h.symm⟩)), fun h => hy (Or.inl (Or.inr ⟨j, h.symm⟩))⟩
  have hr (y : ℝ) (hy : y ∉ E) : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ bank.changes :=
    fun h => hy (Or.inr (mem_iUnion.2 ⟨⌊y / (2 * π)⌋, _, h, by ring⟩))
  have h := eq_zero_of_zero_limits hm (d := u - v) (C := Cu + Cv) (E := E)
    (fun z hz => (huh z hz).sub (hvh z hz))
    (fun z hz => by simp only [Pi.sub_apply, hup z hz, hvp z hz])
    (fun z hz => (abs_sub _ _).trans (add_le_add (huC z hz) (hvC z hz))) hEc
    (fun y hy => by
      have h := (hul y (hl y hy)).sub (hvl y (hl y hy))
      rwa [sub_self] at h)
    (fun y hy => by
      have h := (hur y (hr y hy)).sub (hvr y (hr y hy))
      rwa [sub_self] at h)
  exact fun z hz => sub_eq_zero.1 (h z hz)

/-- **Existence** for the bank read through the edge angle. -/
theorem exists_isCylinder {m : ℝ} (hm : 0 < m) (r driver force a b₁ b₂ : ℝ) (jumps : List (ℝ × ℝ))
    {e : ℝ → ℝ} (hec : Continuous e) (hei : Function.Injective e) :
    ∃ u, IsCylinder m r driver force a b₁ b₂ (readSteps (jumpSteps jumps) e (2 * π)) u := by
  set bank := readSteps (jumpSteps jumps) e (2 * π) with hbank
  have h0 : (0 : ℝ) ∈ (bank.changes : Set ℝ) := by
    rw [hbank]; exact Finset.mem_insert_self _ _
  have hbm : Measurable bank.value := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact (measurable_jumpSteps jumps).comp hec.measurable
  obtain ⟨C, hC⟩ : ∃ C, ∀ u, |bank.value u| ≤ C := by
    refine ⟨(jumps.map fun m => |m.2|).sum, fun u => ?_⟩
    change |if u ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e u) else 0| ≤ _
    split_ifs
    · exact abs_jumpSteps_le jumps _
    · rw [abs_zero]
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
  have hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ (bank.changes : Set ℝ) → ContinuousAt bank.value u := by
    intro u hu hn
    have h := eventually_readSteps (valid_of_jumps jumps) hec.continuousOn hei.injOn hu hn
    exact continuousAt_const.congr (h.mono fun z hz => hz.symm)
  obtain ⟨u, hu, hper, ⟨C', hC'⟩, hl, hr⟩ :=
    exists_cylinder hm r driver force a b₁ b₂ h0 hbm hC hbc
  exact ⟨u, hu, fun z _ => hper z, ⟨C', fun z hz => hC' z hz⟩, hl,
    fun y hy => hr y (by simpa using hy)⟩

#print axioms isCylinder_unique
#print axioms exists_isCylinder

end IGBlueprint.Lib.N79_2
