import IGBlueprint.Lib.N4_6FieldCompose

/-! Node 27.1 (board draft, igc-c2): measurability of admissibility conditions.

The opening and nest choice of the cap cover must be a measurable function of the stop data. The
one non-algebraic admissibility condition is `MapsTo (F ω) K V`: the step chart maps the closed
outer cap into the exit window. For `F ω` continuous on a compact `K`, pointwise measurable in
`ω`, and `V` open, this set of parameters is measurable (`measurableSet_mapsTo`). The proof uses a
countable dense subset of `K` and a rational distance margin to `Vᶜ`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N27_1

namespace AdmissibleMeas

theorem exists_countable_dense_subset (K : Set ℂ) :
    ∃ D ⊆ K, D.Countable ∧ K ⊆ closure D := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense K
  refine ⟨Subtype.val '' s, ?_, hsc.image _, fun z hz => ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  have h := mem_closure_image (f := (Subtype.val : K → ℂ)) continuous_subtype_val.continuousAt
    (hsd ⟨z, hz⟩)
  exact h

/-- A margin from the complement on a dense subset gives `MapsTo` on the whole compact set. -/
theorem mapsTo_of_dense {K D V : Set ℂ} (hK : IsClosed K) (hDK : K ⊆ closure D) (hDs : D ⊆ K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ z ∈ D, ε ≤ infDist (f z) Vᶜ) : MapsTo f K V := by
  have hcl : IsClosed (K ∩ (fun z => infDist (f z) Vᶜ) ⁻¹' Ici ε) :=
    ((continuous_infDist_pt _).comp_continuousOn hf).preimage_isClosed_of_isClosed hK isClosed_Ici
  have hsub : D ⊆ K ∩ (fun z => infDist (f z) Vᶜ) ⁻¹' Ici ε := fun z hz => ⟨hDs hz, hD z hz⟩
  intro z hz
  have h := (hcl.closure_subset_iff.2 hsub) (hDK hz)
  by_contra hV
  have h0 : infDist (f z) Vᶜ = 0 := infDist_zero_of_mem hV
  have h1 : ε ≤ infDist (f z) Vᶜ := h.2
  linarith

/-- On a compact set mapped into an open set the distance to the complement has a positive
lower bound. -/
theorem exists_margin {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hVc : Vᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (hm : MapsTo f K V) :
    ∃ n : ℕ, ∀ z ∈ K, 1 / ((n : ℝ) + 1) ≤ infDist (f z) Vᶜ := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨0, fun z hz => by rw [hKe] at hz; exact absurd hz (notMem_empty z)⟩
  have hc : ContinuousOn (fun z => infDist (f z) Vᶜ) K :=
    (continuous_infDist_pt _).comp_continuousOn hf
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKn hc
  have hpos : 0 < infDist (f z₀) Vᶜ := by
    rw [← hV.isClosed_compl.notMem_iff_infDist_pos hVc]
    exact fun h => h (hm hz₀)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact ⟨n, fun z hz => hn.le.trans (isMinOn_iff.1 hmin z hz)⟩

/-- **`MapsTo` into an open set is a measurable condition on the parameter.** -/
theorem measurableSet_mapsTo {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ} {K V : Set ℂ}
    (hK : IsCompact K) (hV : IsOpen V) (hc : ∀ ω, ContinuousOn (F ω) K)
    (hm : ∀ z, Measurable fun ω => F ω z) : MeasurableSet {ω | MapsTo (F ω) K V} := by
  rcases Vᶜ.eq_empty_or_nonempty with hVe | hVc
  · have : {ω | MapsTo (F ω) K V} = univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      intro z _
      by_contra h
      have : F ω z ∈ Vᶜ := h
      rw [hVe] at this
      exact (notMem_empty _) this
    rw [this]
    exact MeasurableSet.univ
  obtain ⟨D, hDs, hDc, hDK⟩ := exists_countable_dense_subset K
  have heq : {ω | MapsTo (F ω) K V} =
      ⋃ n : ℕ, ⋂ z ∈ D, {ω | 1 / ((n : ℝ) + 1) ≤ infDist (F ω z) Vᶜ} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hmap
      obtain ⟨n, hn⟩ := exists_margin hK hV hVc (hc ω) hmap
      exact ⟨n, fun z hz => hn z (hDs hz)⟩
    · rintro ⟨n, hn⟩
      exact mapsTo_of_dense hK.isClosed hDK hDs (hc ω) Nat.one_div_pos_of_nat hn
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hDc fun z _ => ?_
  exact measurableSet_le measurable_const ((continuous_infDist_pt _).measurable.comp (hm z))

end AdmissibleMeas

end IGBlueprint.Lib.N27_1
