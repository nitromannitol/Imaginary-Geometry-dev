import IGBlueprint.Lib.N11_1FinCan

/-! # Node 11.1: joint laws of an increasing sequence of records and the field -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinLev

open IGBlueprint

/-- Finite measures on fields with the same characters are equal. -/
theorem ext_char {μ ν : Measure HField} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : HTest, ∫ u, cexp (I * ((u φ : ℝ) : ℂ)) ∂μ = ∫ u, cexp (I * ((u φ : ℝ) : ℂ)) ∂ν) :
    μ = ν :=
  InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun _ => h _

variable {C : Type} [MeasurableSpace C]

/-- The events read off the first `n` records. -/
def cyl (C : Type) [MeasurableSpace C] (n : ℕ) : MeasurableSpace (ℕ → C) :=
  MeasurableSpace.comap (fun x (i : Fin n) => x i) inferInstance

theorem cyl_mono : Monotone (cyl C) := by
  intro n m hnm
  rw [cyl, ← measurable_iff_comap_le]
  letI := cyl C m
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun x : ℕ → C => fun i : Fin m => x i := comap_measurable _
  exact (measurable_pi_apply (⟨i, i.2.trans_le hnm⟩ : Fin m)).comp h

theorem cyl_le (n : ℕ) : cyl C n ≤ MeasurableSpace.pi := by
  rw [cyl, ← measurable_iff_comap_le]
  exact measurable_pi_iff.2 fun i => measurable_pi_apply _

theorem iSup_cyl : ⨆ n, cyl C n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le cyl_le) ?_
  refine iSup_le fun i => ?_
  refine le_trans ?_ (le_iSup (cyl C) (i + 1))
  rw [← measurable_iff_comap_le]
  letI := cyl C (i + 1)
  have h : Measurable fun x : ℕ → C => fun j : Fin (i + 1) => x j := comap_measurable _
  exact (measurable_pi_apply (⟨i, i.lt_succ_self⟩ : Fin (i + 1))).comp h

theorem ext_cyl {μ ν : Measure (ℕ → C)} [IsFiniteMeasure μ]
    (h : ∀ n S, MeasurableSet[cyl C n] S → μ S = ν S) : μ = ν := by
  refine ext_of_generate_finite (⋃ n, {S | MeasurableSet[cyl C n] S}) ?_
    (isPiSystem_iUnion_of_monotone _ (fun n => (cyl C n).isPiSystem_measurableSet)
      fun n m hnm S hS => cyl_mono hnm _ hS) ?_ (h 0 univ MeasurableSet.univ)
  · exact ((MeasurableSpace.generateFrom_iUnion_measurableSet (cyl C)).trans iSup_cyl).symm
  · intro S hS
    obtain ⟨n, hn⟩ := mem_iUnion.1 hS
    exact h n S hn

/-- **The joint law of the records and the field is known from its characters over cylinders.** -/
theorem ext_seq {μ ν : Measure ((ℕ → C) × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n S, MeasurableSet[cyl C n] S → ∀ φ : HTest,
      ∫ x in Prod.fst ⁻¹' S, cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂μ =
        ∫ x in Prod.fst ⁻¹' S, cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂ν) : μ = ν := by
  have h1 : ∀ n S, MeasurableSet[cyl C n] S →
      (μ.restrict (Prod.fst ⁻¹' S)).map Prod.snd = (ν.restrict (Prod.fst ⁻¹' S)).map Prod.snd := by
    intro n S hS
    refine ext_char fun φ => ?_
    have hm : Measurable fun u : HField => cexp (I * ((u φ : ℝ) : ℂ)) :=
      N4_1Kernel.measurable_cexp_test φ
    rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    exact h n S hS φ
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have h2 : (μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' B)).map Prod.fst := by
    refine ext_cyl fun n S hS => ?_
    have hS' := cyl_le n S hS
    have h3 := DFunLike.congr_fun (h1 n S hS) B
    rw [Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB), Measure.restrict_apply (measurable_snd hB)] at h3
    rw [Measure.map_apply measurable_fst hS', Measure.map_apply measurable_fst hS',
      Measure.restrict_apply (measurable_fst hS'), Measure.restrict_apply (measurable_fst hS'),
      inter_comm, h3, inter_comm]
  have h4 := DFunLike.congr_fun h2 A
  rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA), Measure.restrict_apply (measurable_fst hA)] at h4
  exact h4

end IGBlueprint.Lib.N11_1FinLev
