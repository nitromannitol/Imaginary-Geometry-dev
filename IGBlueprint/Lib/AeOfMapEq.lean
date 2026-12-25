import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Carrying an almost sure property from one space to another with the same law

The property need not be measurable: it is enough that the space on which it is known is standard
Borel.
-/

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace IGBlueprint.Lib

theorem ae_mem_of_map_eq {Ω Ω' Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {μ' : Measure Ω'} {X : Ω → Y} {X' : Ω' → Y}
    (hX : Measurable X) (hX' : AEMeasurable X' μ') (hl : μ'.map X' = μ.map X) {S : Set Y}
    (h : ∀ᵐ ω ∂μ, X ω ∈ S) : ∀ᵐ ω ∂μ', X' ω ∈ S := by
  set N : Set Ω := toMeasurable μ {ω | X ω ∉ S} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNS : ∀ ω ∉ N, X ω ∈ S := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable μ _ hc)
  letI := upgradeStandardBorel Ω
  obtain ⟨t', hle, hc, hp⟩ := hX.exists_continuous
  have hb : @BorelSpace Ω t' _ := by
    refine @BorelSpace.mk Ω t' _ ?_
    have h1 : @borel Ω t' = @borel Ω (upgradeStandardBorel Ω).toTopologicalSpace :=
      @borel_eq_borel_of_le Ω t' _ hp inferInstance hle
    rw [h1]
    exact BorelSpace.measurable_eq
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨K, hKN, hK, hlt⟩ : ∃ K ⊆ Nᶜ, @IsCompact Ω t' K ∧ μ (Nᶜ \ K) < ε := by
    letI := t'
    haveI := hp
    haveI := hb
    exact hNm.compl.exists_isCompact_diff_lt (measure_ne_top _ _) (by simpa using hε.ne')
  have hXK : IsCompact (X '' K) := @IsCompact.image Ω Y t' _ K X hK hc
  have hXKm : MeasurableSet (X '' K) := hXK.isClosed.measurableSet
  have hμK : μ (X ⁻¹' (X '' K))ᶜ ≤ ε := by
    refine le_trans (measure_mono (t := (Nᶜ \ K) ∪ N) fun ω hω => ?_) ?_
    · by_cases hn : ω ∈ N
      · exact Or.inr hn
      · exact Or.inl ⟨hn, fun hk => hω ⟨ω, hk, rfl⟩⟩
    · refine (measure_union_le _ _).trans ?_
      rw [hN0, add_zero]
      exact hlt.le
  calc μ' {ω | X' ω ∉ S} ≤ μ' (X' ⁻¹' (X '' K)ᶜ) := by
        refine measure_mono fun ω hω hk => hω ?_
        obtain ⟨a, ha, e⟩ := hk
        rw [← e]
        exact hNS a (hKN ha)
    _ = μ'.map X' (X '' K)ᶜ := (Measure.map_apply_of_aemeasurable hX' hXKm.compl).symm
    _ = μ (X ⁻¹' (X '' K))ᶜ := by rw [hl, Measure.map_apply hX hXKm.compl]; rfl
    _ ≤ ε := hμK

/-- The same for a standard Borel target and an almost everywhere measurable variable. -/
theorem ae_mem_of_map_eq_standardBorel {Ω Ω' Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {μ' : Measure Ω'} {X : Ω → Y} {X' : Ω' → Y}
    (hX : AEMeasurable X μ) (hX' : AEMeasurable X' μ') (hl : μ'.map X' = μ.map X) {S : Set Y}
    (h : ∀ᵐ ω ∂μ, X ω ∈ S) : ∀ᵐ ω ∂μ', X' ω ∈ S := by
  letI := upgradeStandardBorel Y
  refine ae_mem_of_map_eq hX.measurable_mk hX' (hl.trans (Measure.map_congr hX.ae_eq_mk)) ?_
  filter_upwards [h, hX.ae_eq_mk] with ω h1 h2
  rwa [← h2]

end IGBlueprint.Lib
