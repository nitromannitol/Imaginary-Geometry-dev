import IGBlueprint.Lib.N27_1FinRdC

/-!
# `BadEvent` of node 79.1: tests with a parameter in a space of points

`all_pos`: "`F ω t > 0` for all `t`" is an event if `F ω` is continuous and `t` runs through a σ-compact space. `all_le`: the same for `≤`, with a separable space.
`sel`: a relation which determines a value `g z` for almost every `x` is the graph of a measurable function on an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N27_1Fin (proj_null)

section Tests

variable {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] {F : Ω → T → ℝ}

theorem all_le [TopologicalSpace.SeparableSpace T] (hc : ∀ ω, Continuous (F ω)) (hm : ∀ t, Measurable fun ω => F ω t) : MeasurableSet {ω | ∀ t, F ω t ≤ 0} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense T
  have e : {ω | ∀ t, F ω t ≤ 0} = ⋂ t ∈ D, {ω | F ω t ≤ 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h t _ => h t, fun h t => ?_⟩
    have h1 : IsClosed {t | F ω t ≤ 0} := isClosed_le (hc ω) continuous_const
    exact h1.closure_subset_iff.2 (fun t ht => h t ht) (hd t)
  rw [e]
  exact .biInter hD fun t _ => measurableSet_le (hm t) measurable_const

theorem all_pos [SecondCountableTopology T] [SigmaCompactSpace T] (hc : ∀ ω, Continuous (F ω)) (hm : ∀ t, Measurable fun ω => F ω t) :
    MeasurableSet {ω | ∀ t, 0 < F ω t} := by
  have e : {ω | ∀ t, 0 < F ω t} = ⋂ n : ℕ, ⋃ m : ℕ, {ω | ∀ t : compactCovering T n, 1 / ((m : ℝ) + 1) - F ω t ≤ 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun h n => ?_, fun h t => ?_⟩
    · rcases (compactCovering T n).eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, fun t => absurd (h0.subset t.2) (notMem_empty _)⟩
      · obtain ⟨t, -, ht⟩ := (isCompact_compactCovering T n).exists_isMinOn h0 (hc ω).continuousOn
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (h t)
        exact ⟨m, fun u => by have := isMinOn_iff.1 ht u u.2; linarith⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering T).symm ▸ mem_univ t : t ∈ ⋃ n, compactCovering T n)
      obtain ⟨m, hm⟩ := h n
      have := hm ⟨t, hn⟩
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      simp only at this
      linarith
  rw [e]
  exact .iInter fun n => .iUnion fun m => all_le (fun ω => continuous_const.sub ((hc ω).comp continuous_subtype_val)) fun t => measurable_const.sub (hm t)

end Tests

section Sel

variable {X Z Z' : Type} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Z'] [StandardBorelSpace Z'] [Nonempty Z']
  {Q : Measure X} [IsFiniteMeasure Q]

/-- **A relation with one value is a measurable function.** -/
theorem sel (hQ : StdAe Q) {R : Set (X × Z)} (hR : MeasurableSet R) {g : X × Z → Z'} (hg : Measurable g)
    (hu : ∀ᵐ x ∂Q, ∀ z z', (x, z) ∈ R → (x, z') ∈ R → g (x, z) = g (x, z')) :
    ∃ (E : Set X) (f : X → Z'), MeasurableSet E ∧ Measurable f ∧ ∀ᵐ x ∂Q, (x ∈ E ↔ ∃ z, (x, z) ∈ R) ∧ ∀ z, (x, z) ∈ R → g (x, z) = f x := by
  classical
  have h1 := proj_null hQ hR
  set f₀ : X → Z' := fun x => if h : ∃ z, (x, z) ∈ R then g (x, h.choose) else Classical.arbitrary Z' with hf₀
  have hn : NullMeasurable f₀ Q := by
    intro B hB
    have h2 := (proj_null hQ (hR.inter (hg hB))).union (h1.compl.inter (MeasurableSet.const (Classical.arbitrary Z' ∈ B)).nullMeasurableSet)
    refine h2.congr ?_
    filter_upwards [hu] with x hx
    refine propext ⟨?_, fun h => ?_⟩
    · rintro (⟨z, hz, hz'⟩ | ⟨h3, h4⟩)
      · have h : ∃ z, (x, z) ∈ R := ⟨z, hz⟩
        show f₀ x ∈ B
        rw [hf₀]; simp only [dite_eq_left h]
        rw [hx _ z h.choose_spec hz]; exact hz'
      · show f₀ x ∈ B
        rw [hf₀]; simp only [dite_eq_right (show ¬ ∃ z, (x, z) ∈ R from h3)]; exact h4
    · by_cases h : ∃ z, (x, z) ∈ R
      · have h' : f₀ x ∈ B := by assumption
        rw [hf₀] at h'; simp only [dite_eq_left h] at h'
        exact .inl ⟨_, h.choose_spec, h'⟩
      · have h' : f₀ x ∈ B := by assumption
        rw [hf₀] at h'; simp only [dite_eq_right h] at h'
        exact .inr ⟨h, h'⟩
  have hf : AEMeasurable f₀ Q := hn.aemeasurable
  obtain ⟨E, -, hE, he⟩ := h1.exists_measurable_subset_ae_eq
  refine ⟨E, hf.mk f₀, hE, hf.measurable_mk, ?_⟩
  filter_upwards [hu, hf.ae_eq_mk, he.mem_iff] with x a b c
  refine ⟨c, fun z hz => ?_⟩
  have h : ∃ z, (x, z) ∈ R := ⟨z, hz⟩
  rw [← b, hf₀]; simp only [dite_eq_left h]
  exact a _ _ hz h.choose_spec

end Sel

end IGBlueprint.Lib.N79_1FedBev
