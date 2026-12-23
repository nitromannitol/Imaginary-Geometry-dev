import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 11.4: the chords of the middle strokes form a measurable set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib

/-- The curves which miss a sequence of compact sets form a measurable set. -/
theorem measurableSet_avoid {K : ℕ → Set Sph} (hK : ∀ n, IsCompact (K n)) :
    MeasurableSet {c : Curve | ∀ n, c.trace ⊆ (K n)ᶜ} := by
  have e : {c : Curve | ∀ n, c.trace ⊆ (K n)ᶜ} = ⋂ n, {c : Curve | c.trace ⊆ (K n)ᶜ} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun n =>
    (N7_4.isOpen_traceIn (hK n).isClosed.isOpen_compl).measurableSet

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem of_closure_half {p : Sph} (h : p ∈ closure (half : Set Sph)) :
    p = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ p = pt z := by
  have hS : IsClosed (insert pole (pt '' {z : ℂ | 0 ≤ z.im}) : Set Sph) := by
    refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
    have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))
        = {z : ℂ | 0 ≤ z.im} := by
      ext z
      refine ⟨fun hz => ?_, fun hz => Or.inr ⟨z, hz, rfl⟩⟩
      rcases hz with hz | ⟨y, hy, e⟩
      · exact absurd hz (OnePoint.coe_ne_infty z)
      · rwa [OnePoint.coe_injective e] at hy
    exact (congrArg IsClosed e).mpr (isClosed_le continuous_const Complex.continuous_im)
  have hsub : (half : Set Sph) ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
    rintro q ⟨z, hz, rfl⟩
    exact Or.inr ⟨z, (show 0 < z.im from hz).le, rfl⟩
  rcases closure_minimal hsub hS h with h | ⟨z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz, rfl⟩

theorem measurableSet_middle : MeasurableSet {c : Curve | Middle c} := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have hT : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have e : {c : Curve | c.trace ⊆ closure half}
        = ⋂ q : ℚ, (fun c : Curve => c.run (projIcc (0 : ℝ) 1 zero_le_one (q : ℝ))) ⁻¹' closure half := by
      ext c
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      constructor
      · intro h q
        refine h ?_
        rw [N7_1C.trace_eq_range]
        exact ⟨_, (N1_2.run_eq_rep c _).symm⟩
      · intro h p hp
        rw [N7_1C.trace_eq_range] at hp
        obtain ⟨u, rfl⟩ := hp
        have hd : DenseRange fun q : ℚ => projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) :=
          (projIcc_surjective zero_le_one).denseRange.comp Rat.denseRange_cast continuous_projIcc
        have hcl : IsClosed {v : unitInterval | c.run v ∈ closure half} :=
          isClosed_closure.preimage ((N17_2Window.continuous_run c).comp continuous_subtype_val)
        have hmem : u ∈ {v : unitInterval | c.run v ∈ closure half} :=
          hcl.closure_subset_iff.2 (range_subset_iff.2 h) (hd u)
        rw [show c.rep u = c.run (u : ℝ) from (N1_2.run_eq_rep c u).symm]
        exact hmem
    rw [e]
    exact MeasurableSet.iInter fun q => N1_1.measurable_run _ isClosed_closure.measurableSet
  set J : ℕ → Set ℝ := fun n => {x | 1 / ((n : ℝ) + 1) ≤ |x| ∧ |x| ≤ (n : ℝ) + 1} with hJ
  set K : ℕ → Set Sph := fun n => realPt '' J n with hK
  have hJc : ∀ n, IsCompact (J n) := by
    intro n
    refine (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · intro x hx
      exact abs_le.1 hx.2
  have hcont : Continuous (realPt : ℝ → Sph) :=
    OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hD : MeasurableSet {c : Curve | ∀ n, c.trace ⊆ (K n)ᶜ} :=
    measurableSet_avoid fun n => (hJc n).image hcont
  have he : {c : Curve | Middle c} = {c : Curve | c.run 0 = pt 0} ∩ {c : Curve | c.run 1 = pole}
      ∩ {c : Curve | c.trace ⊆ closure half} ∩ {c : Curve | c.Simple}
      ∩ {c : Curve | ∀ n, c.trace ⊆ (K n)ᶜ} := by
    ext c
    constructor
    · rintro ⟨⟨a, b, t⟩, hs, ho⟩
      refine ⟨⟨⟨⟨a, b⟩, t⟩, hs⟩, fun n p hp hpK => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hpK
      have hx0 : x ≠ 0 := by
        have := lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hx.1
        exact abs_pos.1 this
      rw [N7_1C.trace_eq_range] at hp
      obtain ⟨u, hu⟩ := hp
      have hrun : c.run u = realPt x := by
        rw [N1_2.run_eq_rep]
        exact hu
      have hu0 : (u : ℝ) ≠ 0 := by
        intro e0
        rw [e0, show c.run 0 = pt 0 from a] at hrun
        exact hx0 (by exact_mod_cast (OnePoint.coe_injective hrun).symm)
      have hu1 : (u : ℝ) ≠ 1 := by
        intro e1
        rw [e1, show c.run 1 = pole from b] at hrun
        exact OnePoint.coe_ne_infty _ hrun.symm
      have hmem : c.run u ∈ c.openTrace :=
        ⟨u, ⟨lt_of_le_of_ne u.2.1 hu0.symm, lt_of_le_of_ne u.2.2 hu1⟩, rfl⟩
      obtain ⟨z, hz, e2⟩ := ho hmem
      rw [hrun] at e2
      have : z = (x : ℂ) := OnePoint.coe_injective e2
      rw [this] at hz
      change 0 < ((x : ℂ)).im at hz
      simp at hz
    · rintro ⟨⟨⟨⟨a, b⟩, t⟩, hs⟩, hd⟩
      refine ⟨⟨a, b, t⟩, hs, ?_⟩
      rintro p ⟨s, hs01, rfl⟩
      have hsI : s ∈ unitInterval := ⟨hs01.1.le, hs01.2.le⟩
      have htr : c.run s ∈ c.trace := by
        rw [N7_1C.trace_eq_range]
        refine ⟨⟨s, hsI⟩, ?_⟩
        exact (N1_2.run_eq_rep c ⟨s, hsI⟩).symm
      rcases of_closure_half (t htr) with h | ⟨z, hz, e⟩
      · have := hs hsI (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
          (h.trans (show c.run 1 = pole from b).symm)
        exact absurd this hs01.2.ne
      · rcases lt_or_eq_of_le hz with hz | hz
        · exact ⟨z, hz, e.symm⟩
        · exfalso
          have ez : z = (z.re : ℂ) := by
            apply Complex.ext
            · simp
            · simp [← hz]
          by_cases hx : z.re = 0
          · have e0 : c.run s = c.run 0 := by
              rw [show c.run 0 = pt 0 from a, e, ez, hx]
              simp
            exact absurd (hs hsI (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) e0)
              hs01.1.ne'
          · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
            obtain ⟨n₂, hn₂⟩ := exists_nat_gt |z.re|
            refine hd (max n₁ n₂) htr ⟨z.re, ⟨?_, ?_⟩, ?_⟩
            · have h1 : 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)
              exact h1.trans hn₁.le
            · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
              linarith
            · rw [e]
              show pt ((z.re : ℝ) : ℂ) = pt z
              rw [← ez]
  rw [he]
  exact (((h0.inter h1).inter hT).inter N4_5I.measurableSet_simple).inter hD

end IGBlueprint.Lib.N11_4ProtectedStroke

end
