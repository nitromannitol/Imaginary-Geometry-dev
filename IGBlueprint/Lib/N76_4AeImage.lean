import Mathlib

/-! Node 76.4: a property which holds almost surely for `φ x` holds almost surely for the image law,
whether or not the property is measurable, when both spaces are standard Borel. This carries
"a welding exists" from a sample to the law of its bead code. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N76_4

theorem ae_map_of_ae_comp {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {φ : X → Y}
    (hφ : Measurable φ) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (φ x)) : ∀ᵐ y ∂(μ.map φ), p y := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hP0 : PolishSpace X := inferInstance
  have hB0 : ‹MeasurableSpace X› = borel X := BorelSpace.measurable_eq
  obtain ⟨t', ht', hc, hP⟩ := hφ.exists_continuous
  have hb : @BorelSpace X t' _ :=
    ⟨hB0.trans (borel_eq_borel_of_le hP hP0 ht').symm⟩
  have hK : ∀ n : ℕ, ∃ K, K ⊆ Nᶜ ∧ @IsCompact X t' K ∧ μ Nᶜ < μ K + ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    letI := t'
    haveI := hb
    haveI := hP
    exact hN.compl.exists_isCompact_lt_add (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.2 (by finiteness))
  choose K hKN hKc hKm using hK
  set F : Set Y := ⋃ n, φ '' K n with hF
  have hFc : ∀ n, IsCompact (φ '' K n) := fun n =>
    @IsCompact.image X Y t' _ (K n) φ (hKc n) hc
  have hFm : MeasurableSet F := MeasurableSet.iUnion fun n => (hFc n).isClosed.measurableSet
  have hFp : ∀ y ∈ F, p y := by
    intro y hy
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hy
    by_contra hn
    exact hKN n hx (hsub hn)
  have hKmeas : ∀ n, MeasurableSet (K n) := by
    intro n
    letI := t'
    haveI := hb
    haveI := hP
    exact (hKc n).isClosed.measurableSet
  have h0 : μ (φ ⁻¹' Fᶜ) = 0 := by
    set U := ⋃ n, K n with hU
    have hUm : MeasurableSet U := MeasurableSet.iUnion hKmeas
    have hUN : μ (Nᶜ \ U) = 0 := by
      refine le_antisymm (le_of_forall_gt fun ε hε => ?_) bot_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      refine lt_trans ?_ hn
      have h1 : μ (Nᶜ \ K n) < (n : ℝ≥0∞)⁻¹ := by
        rw [measure_diff (hKN n) (hKmeas n).nullMeasurableSet (measure_ne_top _ _)]
        refine (ENNReal.sub_lt_of_lt_add (measure_mono (hKN n))
          (by rw [add_comm]; exact hKm n)).trans_le ?_
        exact ENNReal.inv_le_inv.2 le_self_add
      exact (measure_mono (diff_subset_diff_right (subset_iUnion K n))).trans_lt h1
    have hsub' : φ ⁻¹' Fᶜ ⊆ N ∪ (Nᶜ \ U) := by
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      refine Or.inr ⟨hxN, fun hxU => hx ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
      exact mem_iUnion.2 ⟨n, mem_image_of_mem φ hn⟩
    exact measure_mono_null hsub' (measure_union_null hN0 hUN)
  have h1 : ∀ᵐ y ∂(μ.map φ), y ∈ F := by
    rw [ae_iff]
    exact (Measure.map_apply hφ hFm.compl).trans h0
  exact h1.mono hFp

end IGBlueprint.Lib.N76_4
