import IGBlueprint.Lib.N8_1_Types

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! Extension of a sub-coupling, and disjoint sums (8.1, card 03). -/

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

/-- Assemble an exact `Coupling J μ ν` from a sub-coupling `J_match` with `J_match.map Prod.fst ≤ μ`,
`J_match.map Prod.snd ≤ ν`, and coupling the remainders independently! -/
theorem exists_coupling_extending {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J_match : Measure (X × Y)}
    (h1 : J_match.map Prod.fst ≤ μ) (h2 : J_match.map Prod.snd ≤ ν) :
    ∃ J : Measure (X × Y), Coupling J μ ν ∧ J_match ≤ J ∧
      ∀ E : Set (X × Y), J_match Eᶜ = 0 → J Eᶜ ≤ 1 - J_match univ := by
  haveI : IsFiniteMeasure J_match := ⟨lt_of_le_of_lt (by
    have := h1 univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this) (measure_lt_top μ univ)⟩
  set r₁ : Measure X := μ - J_match.map Prod.fst
  set r₂ : Measure Y := ν - J_match.map Prod.snd
  have hm_le : J_match univ ≤ 1 := by
    have := h1 univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ (μ := μ)] at this
  have hr1_u : r₁ univ = 1 - J_match univ := by
    rw [Measure.sub_apply MeasurableSet.univ h1, measure_univ,
        Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hr2_u : r₂ univ = 1 - J_match univ := by
    rw [Measure.sub_apply MeasurableSet.univ h2, measure_univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  haveI : IsFiniteMeasure r₁ := ⟨by rw [hr1_u]; exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure r₂ := ⟨by rw [hr2_u]; exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  set m_rem := 1 - J_match univ
  let J_rem : Measure (X × Y) := if m_rem = 0 then 0 else m_rem⁻¹ • (r₁.prod r₂)
  let J : Measure (X × Y) := J_match + J_rem
  have hrem_ne_top : m_rem ≠ ⊤ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hJ1 : J.map Prod.fst = μ := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.add_apply]
    by_cases hm0 : m_rem = 0
    · simp only [J_rem, hm0, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, add_zero]
      have heq1 : J_match.map Prod.fst = μ := by
        ext S hS
        have hle := h1 S
        have hcomp := h1 Sᶜ
        have htot : J_match.map Prod.fst univ = μ univ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ (μ := μ)]
          exact le_antisymm hm_le (tsub_eq_zero_iff_le.1 hm0)
        have hadd1 := measure_add_measure_compl hS (μ := J_match.map Prod.fst)
        have hadd2 := measure_add_measure_compl hS (μ := μ)
        rw [htot] at hadd1
        by_contra hne
        have hlt : J_match.map Prod.fst S < μ S := lt_of_le_of_ne hle hne
        have hsum_lt : J_match.map Prod.fst S + J_match.map Prod.fst Sᶜ < μ S + μ Sᶜ :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hcomp
        rw [hadd1, hadd2] at hsum_lt; exact lt_irrefl _ hsum_lt
      rw [← Measure.map_apply measurable_fst hA, heq1]
    · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul]
      have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) := Set.prod_univ.symm
      rw [hpre, Measure.prod_prod, hr2_u, mul_comm (r₁ A), ← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul,
          ← hpre, ← Measure.map_apply measurable_fst hA, Measure.sub_apply hA h1, add_tsub_cancel_of_le (h1 A)]
  have hJ2 : J.map Prod.snd = ν := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB, Measure.add_apply]
    by_cases hm0 : m_rem = 0
    · simp only [J_rem, hm0, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, add_zero]
      have heq2 : J_match.map Prod.snd = ν := by
        ext S hS
        have hle := h2 S
        have hcomp := h2 Sᶜ
        have htot : J_match.map Prod.snd univ = ν univ := by
          rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ (μ := ν)]
          exact le_antisymm hm_le (tsub_eq_zero_iff_le.1 hm0)
        have hadd1 := measure_add_measure_compl hS (μ := J_match.map Prod.snd)
        have hadd2 := measure_add_measure_compl hS (μ := ν)
        rw [htot] at hadd1
        by_contra hne
        have hlt : J_match.map Prod.snd S < ν S := lt_of_le_of_ne hle hne
        have hsum_lt : J_match.map Prod.snd S + J_match.map Prod.snd Sᶜ < ν S + ν Sᶜ :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hcomp
        rw [hadd1, hadd2] at hsum_lt; exact lt_irrefl _ hsum_lt
      rw [← Measure.map_apply measurable_snd hB, heq2]
    · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul]
      have hpre : Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B := Set.univ_prod.symm
      rw [hpre, Measure.prod_prod, hr1_u, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul,
          ← hpre, ← Measure.map_apply measurable_snd hB, Measure.sub_apply hB h2, add_tsub_cancel_of_le (h2 B)]
  refine ⟨J, ⟨hJ1, hJ2⟩, Measure.le_add_right le_rfl, fun E hE => ?_⟩
  rw [Measure.add_apply, hE, zero_add]
  refine (measure_mono (subset_univ Eᶜ)).trans ?_
  by_cases hm0 : m_rem = 0
  · simp [J_rem, hm0]
  · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
      show (univ : Set (X × Y)) = univ ×ˢ univ from univ_prod_univ.symm, Measure.prod_prod,
      hr1_u, hr2_u]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul]

/-- Summing finitely many sub-measures supported on pairwise disjoint measurable sets `B i`
remains bounded by the ambient measure `ν`! -/
theorem sum_le_of_pairwise_disjoint {X ι : Type} [MeasurableSpace X] [DecidableEq ι]
    {S : Finset ι} {ν : Measure X} {μ : ι → Measure X} {B : ι → Set X}
    (hBm : ∀ i ∈ S, MeasurableSet (B i))
    (hBdisj : (S : Set ι).PairwiseDisjoint B)
    (hle : ∀ i ∈ S, μ i ≤ ν.restrict (B i)) :
    (∑ i ∈ S, μ i) ≤ ν := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  calc ∑ i ∈ S, μ i A
      ≤ ∑ i ∈ S, ν.restrict (B i) A := Finset.sum_le_sum fun i hi => hle i hi A
    _ = ∑ i ∈ S, ν (A ∩ B i) := Finset.sum_congr rfl fun i hi => Measure.restrict_apply hA
    _ = ν (⋃ i ∈ S, (A ∩ B i)) :=
        (measure_biUnion_finset (fun i hi j hj hij =>
          (hBdisj hi hj hij).mono inter_subset_right inter_subset_right)
          (fun i hi => hA.inter (hBm i hi))).symm
    _ ≤ ν A := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

end IGBlueprint.Lib.N8_1StageAlign
