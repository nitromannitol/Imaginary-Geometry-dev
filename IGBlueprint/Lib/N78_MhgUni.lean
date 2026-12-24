import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N78_MokAsm

/-!
# Node 78.1, the graph of the flow law: a universal function

`exists_universal`: one Borel function `U (c, x)` which, for each finite measure on `X`, is equal a.e. to any given measurable function of `x` for a
suitable code `c`. So "there is a measurable function with ..." is an existence over a standard Borel space of codes.
`Ana.ae`: if `P (x, z)` is a projection of a Borel relation, so is "`P (x, z)` for `ν`-almost all `z`", in `(x, ν)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal symmDiff

namespace IGBlueprint.Lib.N78_Mhg
open IGBlueprint.Lib.N77_1Fin (Ana)

/-- The codes of functions. -/
abbrev Cde : Type := ℕ → ℕ → ℕ

/-- A countable family of sets which approximates all measurable sets. -/
theorem exists_dense (X : Type) [MeasurableSpace X] [CountablyGenerated X] :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ ∀ (ν : Measure X) [IsFiniteMeasure ν] (E : Set X), MeasurableSet E → ∀ ε : ℝ, 0 < ε →
      ∃ n, ν (E ∆ A n) < ENNReal.ofReal ε := by
  obtain ⟨b, hb, hb'⟩ := CountablyGenerated.isCountablyGenerated (α := X)
  have h1 : (generateSetAlgebra b).Countable := countable_generateSetAlgebra hb
  have hne : (generateSetAlgebra b).Nonempty := ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩
  obtain ⟨A, hA⟩ := h1.exists_eq_range hne
  have hg : ‹MeasurableSpace X› = generateFrom (generateSetAlgebra b) := by rw [generateFrom_generateSetAlgebra_eq]; exact hb'
  refine ⟨A, fun n => ?_, fun ν _ E hE ε hε => ?_⟩
  · have : A n ∈ generateSetAlgebra b := hA ▸ mem_range_self n
    rw [hg]; exact measurableSet_generateFrom this
  · obtain ⟨t, ht, h⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := ν) isSetAlgebra_generateSetAlgebra hg).approx E hE
      (measure_ne_top _ _) ε hε
    rw [hA] at ht
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n, h⟩

/-- The set with the code `c`. -/
def lim {X : Type} (A : ℕ → Set X) (c : ℕ → ℕ) : Set X := {x | ∃ᶠ j in atTop, x ∈ A (c j)}

theorem lim_ae {X : Type} [MeasurableSpace X] {A : ℕ → Set X} {ν : Measure X} [IsFiniteMeasure ν] {E : Set X} {c : ℕ → ℕ}
    (h : ∀ j, ν (E ∆ A (c j)) < ENNReal.ofReal ((1 / 2) ^ j)) : ∀ᵐ x ∂ν, x ∈ lim A c ↔ x ∈ E := by
  have h1 : ∑' j, ν (E ∆ A (c j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (h j).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem h1] with x hx
  constructor
  · intro h2
    obtain ⟨j, h3, h4⟩ := (h2.and_eventually hx).exists
    by_contra hE
    exact h4 (Or.inr ⟨h3, hE⟩)
  · intro hE
    exact (hx.mono fun j hj => by_contra fun h3 => hj (Or.inl ⟨hE, h3⟩)).frequently

/-- **A universal function.** -/
theorem exists_universal (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] :
    ∃ U : Cde × X → Y, Measurable U ∧ ∀ (ν : Measure X) [IsFiniteMeasure ν] (g : X → Y), AEMeasurable g ν → ∃ c, ∀ᵐ x ∂ν, U (c, x) = g x := by
  obtain ⟨A, hA, hd⟩ := exists_dense X
  have he : MeasurableEmbedding (mapNatBool Y) := (measurable_mapNatBool Y).measurableEmbedding (injective_mapNatBool Y)
  let d : (ℕ → Bool) → Y := Function.extend (mapNatBool Y) id fun _ => Classical.arbitrary Y
  have hdm : Measurable d := he.measurable_extend measurable_id measurable_const
  have hdi : ∀ y, d (mapNatBool Y y) = y := fun y => he.injective.extend_apply _ _ y
  classical
  have hs : ∀ k, MeasurableSet {z : Cde × X | z.2 ∈ lim A (z.1 k)} := by
    intro k
    have e : {z : Cde × X | z.2 ∈ lim A (z.1 k)} = ⋂ N : ℕ, ⋃ j : ℕ, ⋃ n : ℕ, {z | N ≤ j ∧ z.1 k j = n ∧ z.2 ∈ A n} := by
      ext z
      simp only [lim, mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion]
      exact forall_congr' fun N => exists_congr fun j => ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨n, h1, h2, h3⟩ => ⟨h1, h2 ▸ h3⟩⟩
    rw [e]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (.inter ?_ (measurable_snd (hA n)))
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  refine ⟨fun z => d fun k => decide (z.2 ∈ lim A (z.1 k)), hdm.comp (Measurable.of_eval fun k => ?_), fun ν _ g hg => ?_⟩
  · refine measurable_to_bool ?_
    have : (fun z : Cde × X => decide (z.2 ∈ lim A (z.1 k))) ⁻¹' {true} = {z | z.2 ∈ lim A (z.1 k)} := by ext z; simp
    rw [this]; exact hs k
  · let E : ℕ → Set X := fun k => {x | mapNatBool Y (hg.mk g x) k = true}
    have hE : ∀ k, MeasurableSet (E k) := fun k =>
      ((measurable_pi_apply k).comp ((measurable_mapNatBool Y).comp hg.measurable_mk)) (measurableSet_singleton true)
    choose c hc using fun k j => hd ν (E k) (hE k) ((1 / 2) ^ j) (by positivity)
    refine ⟨c, ?_⟩
    filter_upwards [ae_all_iff.2 fun k => lim_ae (hc k), hg.ae_eq_mk] with x h1 h2
    rw [h2, ← hdi (hg.mk g x)]
    refine congrArg d (funext fun k => ?_)
    by_cases h : mapNatBool Y (hg.mk g x) k = true
    · rw [h]; exact decide_eq_true ((h1 k).2 h)
    · rw [Bool.not_eq_true] at h
      rw [h]; exact decide_eq_false fun h3 => by have := (h1 k).1 h3; simp only [E, mem_ofPred_eq, h] at this; exact absurd this (by decide)

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

/-- Sections of a Borel set are charged measurably. -/
theorem sec_meas {S : Set (X × Z)} (hS : MeasurableSet S) : Measurable fun w : X × ProbabilityMeasure Z => (w.2 : Measure Z) {z | (w.1, z) ∈ S} := by
  let K : Kernel (X × ProbabilityMeasure Z) Z := ⟨fun w => w.2, measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel K := ⟨fun w => w.2.2⟩
  have h : MeasurableSet {y : (X × ProbabilityMeasure Z) × Z | (y.1.1, y.2) ∈ S} := (show Measurable fun y : (X × ProbabilityMeasure Z) × Z => (y.1.1, y.2) by fun_prop) hS
  exact Kernel.measurable_kernel_prodMk_left (κ := K) h

theorem ae_meas {P : X × Z → Prop} (hP : Measurable P) : Measurable fun w : X × ProbabilityMeasure Z => ∀ᵐ z ∂(w.2 : Measure Z), P (w.1, z) :=
  measurableSet_setOfPred.1 (measurableSet_eq_fun (sec_meas (S := {y | ¬ P y}) (measurableSet_setOfPred.2 hP.not)) measurable_const)

/-- **Almost sure clauses.** -/
theorem Ana.ae [StandardBorelSpace X] [StandardBorelSpace Z] {P : X × Z → Prop} (hP : Ana P) :
    Ana fun w : X × ProbabilityMeasure Z => ∀ᵐ z ∂(w.2 : Measure Z), P (w.1, z) := by
  obtain ⟨B, hB, hP⟩ := hP.real
  obtain ⟨U, hU, hU'⟩ := exists_universal Z ℝ
  have h1 : Measurable fun y : (X × Cde) × Z => B ((y.1.1, y.2), U (y.1.2, y.2)) := hB.comp (by fun_prop)
  refine (Ana.ex (Z := Cde) (P := fun y => ∀ᵐ z ∂(y.1.2 : Measure Z), B ((y.1.1, z), U (y.2, z)))
    (.of_meas ((ae_meas h1).comp (f := fun y : (X × ProbabilityMeasure Z) × Cde => ((y.1.1, y.2), y.1.2)) (by fun_prop)))).congr fun w => ?_
  constructor
  · rintro ⟨c, hc⟩
    exact hc.mono fun z hz => (hP _).2 ⟨_, hz⟩
  · intro h
    let _i := upgradeStandardBorel Z
    have hR : AnalyticSet {q : Z × ℝ | B ((w.1, q.1), q.2)} :=
      (measurableSet_setOfPred.2 (hB.comp (f := fun q : Z × ℝ => ((w.1, q.1), q.2)) (by fun_prop))).analyticSet
    obtain ⟨G, hG, h2⟩ := N29_12Fin.exists_selection hR (w.2 : Measure Z)
    obtain ⟨c, hc⟩ := hU' (w.2 : Measure Z) G hG.aemeasurable
    refine ⟨c, ?_⟩
    filter_upwards [h, h2, hc] with z a1 a2 a3
    show B ((w.1, z), U (c, z))
    rw [a3]; exact a2 ((hP _).1 a1)

end IGBlueprint.Lib.N78_Mhg
