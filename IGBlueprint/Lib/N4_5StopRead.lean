import IGBlueprint.Lib.N4_5EndChord
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! Stopping times of a filtration observed by a chord after null augmentation have measurable
versions that are functions of the chord. Countably many dyadic threshold events suffice. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5StopRead

open IGBlueprint InteractingSLE.Sec2.Assembly

/-- A stopping time in the null-augmented chord observation admits a Borel chord readout. -/
theorem exists_stop_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Curve} {F : Filtration ℝ≥0 mΩ}
    (hF : ∀ t, F t ≤ MeasurableSpace.comap Z inferInstance ⊔ InteractingSLE.Ito.nullSets P)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime F τ) :
    ∃ T : Curve → ℝ≥0∞, Measurable T ∧ ∀ᵐ ω ∂P, T (Z ω) = τ ω := by
  let D := MeasurableSpace.comap Z inferInstance
  have hle : D ⊔ InteractingSLE.Ito.nullSets P ≤ eventuallyMeasurableSpace D (ae P) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hu =>
      ⟨∅, @MeasurableSet.empty _ D, ae_eq_empty.mpr hu.2⟩)
  have he (q : ℕ × ℕ) : ∃ E : Set Curve, MeasurableSet E ∧
      {ω | τ ω ≤ (dyad q.1 q.2 : ℝ≥0∞)} =ᵐ[P] Z ⁻¹' E := by
    obtain ⟨A, hA, heq⟩ := hle _ (hF (dyad q.1 q.2) _ (hτ (dyad q.1 q.2)))
    obtain ⟨E, hE, rfl⟩ := hA
    exact ⟨E, hE, heq⟩
  choose E hE heq using he
  let T : Curve → ℝ≥0∞ := fun c => ⨅ q : ℕ × ℕ,
    if c ∈ E q then (dyad q.1 q.2 : ℝ≥0∞) else ⊤
  refine ⟨T, Measurable.iInf fun q => Measurable.ite (hE q) measurable_const measurable_const, ?_⟩
  filter_upwards [ae_all_iff.2 heq] with ω hω
  have he' (q : ℕ × ℕ) : (τ ω ≤ (dyad q.1 q.2 : ℝ≥0∞)) = (Z ω ∈ E q) := hω q
  have hl : τ ω ≤ T (Z ω) := by
    refine le_iInf fun q => ?_
    by_cases h : Z ω ∈ E q
    · rw [if_pos h]
      exact (he' q).mpr h
    · rw [if_neg h]; exact le_top
  refine le_antisymm ?_ hl
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  by_contra hn
  have hτt : τ ω < (t : ℝ≥0∞) := lt_of_not_ge hn
  have hne : τ ω ≠ ⊤ := ne_top_of_lt hτt
  obtain ⟨n, j, h1, h2⟩ := exists_dyad_btwn (show ((τ ω).toNNReal : ℝ≥0∞) < (t : ℝ≥0∞) by
    rwa [ENNReal.coe_toNNReal hne])
  have hh : Z ω ∈ E (n, j) := (he' (n, j)).mp (by
    rw [← ENNReal.coe_toNNReal hne]
    exact ENNReal.coe_le_coe.2 h1.le)
  have h3 := iInf_le (fun q : ℕ × ℕ => if Z ω ∈ E q then (dyad q.1 q.2 : ℝ≥0∞) else ⊤) (n,j)
  rw [if_pos hh] at h3
  exact (not_lt_of_ge (ht.le.trans h3)) h2

end IGBlueprint.Lib.N4_5StopRead
