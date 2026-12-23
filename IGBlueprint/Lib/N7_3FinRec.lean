import IGBlueprint.Lib.N7_3FinFibL
import IGBlueprint.Lib.N8_1FinSum

/-!
# Node 7.3: records of the cursors, and gluing of conditional laws

`fresh_cursors`: the first clause of `Pass.fresh`. `cl_of_parts`: conditional laws on a countable
partition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N8_1Fin (bk st fill_bk Rec)

/-! ### Conditional laws -/

section Laws

variable {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω}
  {F : Ω → X} {G : Ω → C}

theorem cl_of_parts {K : Kernel X C} {D : ℕ → Set Ω} (hD : ∀ n, NullMeasurableSet (D n) P)
    (hdis : Pairwise fun m n => Disjoint (D m) (D n)) (hcov : ∀ᵐ ω ∂P, ∃ n, ω ∈ D n)
    (h : ∀ n, CL (P.restrict (D n)) F G K) : CL P F G K := by
  have e : P = Measure.sum fun n => P.restrict (D n) := by
    rw [← Measure.restrict_iUnion_ae (fun m n hmn => (hdis hmn).aedisjoint) hD]
    exact (Measure.restrict_eq_self_of_ae_mem (hcov.mono fun ω h => mem_iUnion.2 h)).symm
  refine ⟨?_, ?_, fun f hf => ?_⟩
  · rw [e]; exact aemeasurable_sum_measure_iff.2 fun n => (h n).mF
  · rw [e]; exact aemeasurable_sum_measure_iff.2 fun n => (h n).mG
  · rw [e, lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr fun n => (h n).test f hf

theorem given_congr {K K' : X → Measure C} (h : Given P F G K) (he : ∀ᵐ x ∂P.map F, K x = K' x) :
    Given P F G K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3.congr he, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h4, he] with x hx e
    exact e ▸ hx
  · rw [h5 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h1 he] with ω hω
    rw [hω]

end Laws

/-! ### Records -/

/-- The record of a state. -/
def recS (b : Bool) (x : Cst) : Rec := (x.1, x.2.1, b, fillChart x.2.2)

theorem measurable_recS (b : Bool) : Measurable (recS b) := by
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.prodMk (Measurable.of_eval fun z => ?_)))
  exact measurable_fillChart.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const)

theorem record_eq {c : Cursor} (hc : ContinuousOn c.chart (closure half)) :
    c.record = recS c.done (st c) := by
  refine congrArg (Prod.mk _) (congrArg (Prod.mk _) (congrArg (Prod.mk _) (funext fun z => ?_)))
  show (if z ∈ closure half then c.chart z else pole) = fillChart (bk c.chart) z
  by_cases hz : z ∈ closure half
  · rw [ite_eq_left hz, fill_bk hc hz]
  · rw [ite_eq_right hz]
    unfold fillChart
    rw [dite_eq_right hz]

section Pass

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- The pass with random data. -/
def pas (k : ℝ) (s : Side) (U : Ω → Wall) (H : Ω → HField) (ω : Ω) : Pass := ⟨k, s, U ω, H ω⟩

variable {P : Measure Ω} [IsFiniteMeasure P] {k : ℝ} {s : Side} {Y : Ω → 𝒴} {U : Ω → Wall} {H : Ω → HField}

theorem alive_le {m n : ℕ} (hmn : m ≤ n) {ω : Ω} (h : ω ∈ alive k s U H n) : ω ∈ alive k s U H m := by
  by_contra hc
  have h1 : ((pas k s U H ω).cursor m).done = true := by
    rw [← Bool.not_eq_false]; exact hc
  have h2 : ((pas k s U H ω).cursor n).done = false := h
  rw [cursor_done h1 n hmn, h1] at h2
  exact Bool.noConfusion h2

/-- **The sampled stages of the pass fit.** -/
theorem ae_regular' (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) : ∀ᵐ ω ∂P, Regular (pas k s U H ω) := by
  have h1 := ae_all_iff.2 fun n => (ind_all hk hU hC n).fit hk
  filter_upwards [h1] with ω h2 n h3 h4
  have h5 := (h2 n h3 h4).2
  rwa [show smp k ((cur k s U H n ω).w, (cur k s U H n ω).h) =
      sampleStage (k, (cur k s U H n ω).w, (cur k s U H n ω).h) from ite_eq_left h4] at h5

/-- The history read from the observations. -/
def hst (𝒴 : Type) (z : Obs 𝒴) : ℕ → Rec := fun i => recS false (z.2 i)

theorem measurable_hst : Measurable (hst 𝒴) :=
  Measurable.of_eval fun i => (measurable_recS false).comp (measurable_at i)

theorem hst_eq {n : ℕ} {ω : Ω} (hS : ∀ i, (cur k s U H i ω).done = false →
    St k s (U ω) (H ω) (cur k s U H i ω)) (ha : ω ∈ alive k s U H n) :
    hst 𝒴 (obs k s Y U H n ω) = (pas k s U H ω).history n := by
  funext i
  have h1 : (cur k s U H (min i n) ω).done = false := alive_le (min_le_right i n) ha
  show recS false (st (cur k s U H (min i n) ω)) = (cur k s U H (min i n) ω).record
  rw [record_eq (hS _ h1).trav.emb.cont, h1]

/-- **The first clause of freshness.** -/
theorem fresh_cursors (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) (n : ℕ) :
    Given (P.restrict {ω | ((pas k s U H ω).cursor n).done = false})
      (fun ω => (Y ω, (pas k s U H ω).history n, ((pas k s U H ω).cursor n).w))
      (fun ω => ((pas k s U H ω).cursor n).h) (fun z => z.2.2.field k) := by
  have I := ind_all hk hU hC n
  have hinv := ae_all_iff.2 fun i => (ind_all hk hU hC i).inv
  let g : Obs 𝒴 → 𝒴 × (ℕ → Rec) × Word := fun z => (z.1.1, hst 𝒴 z, (z.2 n).2.1)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    (measurable_hst.prodMk (measurable_wat n))
  let K' : Kernel (𝒴 × (ℕ → Rec) × Word) HField :=
    (WK k).comap (fun z => z.2.2) (measurable_snd.comp measurable_snd)
  have h1 := I.law.coarsen (K' := K') hg (Eventually.of_forall fun ω => rfl)
  have hae : ∀ᵐ ω ∂P.restrict (alive k s U H n),
      g (obs k s Y U H n ω) = (Y ω, (pas k s U H ω).history n, ((pas k s U H ω).cursor n).w) ∧
      ((pas k s U H ω).cursor n).w.ordered := by
    refine (ae_restrict_iff'₀ I.nul).2 (hinv.mono fun ω hS ha => ⟨?_, (hS n ha).ord⟩)
    refine congrArg (Prod.mk _) (Prod.ext (hst_eq hS ha) ?_)
    show ((obs k s Y U H n ω).2 n).2.1 = _
    rw [obs_self]
    rfl
  have h2 := h1.congr (hae.mono fun ω h => h.1) (Eventually.of_forall fun ω => rfl)
  refine given_congr h2.given ?_
  have hO : MeasurableSet {z : 𝒴 × (ℕ → Rec) × Word | z.2.2.ordered} :=
    N42_1Fin.measurableSet_ordered (measurable_snd.comp measurable_snd)
  refine ((ae_map_iff h2.mF hO).2 (hae.mono fun ω h => h.2)).mono fun z hz => ?_
  exact WK_eq hk hz

end Pass

end IGBlueprint.Lib.N7_3Fin
