import IGBlueprint.Lib.N2_3Code

/-! The frozen paths of a stage are a measurable condition. At a finite lifetime the constant
continuation can be checked on pairs of dyadic times, and continuity extends that check to all
later times including the lifetime itself. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5FrozenObserve

open IGBlueprint IGBlueprint.Lib.N2_3
open InteractingSLE.LawUnique (dyadicTime upperDyadic lt_dyadicTime_upperDyadic
  tendsto_dyadicTime_upperDyadic)

local instance : Countable Side := Function.Injective.countable
  (f := fun s : Side => match s with | .left => false | .right => true)
  (by intro s t h; cases s <;> cases t <;> simp_all)

private theorem continuous_of_dyadic_constant {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {T : ℝ≥0∞} (h : ∀ p q : ℕ × ℕ, T ≤ (dyadicTime p : ℝ≥0∞) → T ≤ (dyadicTime q : ℝ≥0∞) →
      f (dyadicTime p) = f (dyadicTime q)) {s t : ℝ≥0} (hs : T ≤ s) (ht : T ≤ t) : f s = f t := by
  have h1 := (hf.tendsto s).comp (tendsto_dyadicTime_upperDyadic s)
  have h2 := (hf.tendsto t).comp (tendsto_dyadicTime_upperDyadic t)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (h (upperDyadic s n) (upperDyadic t n)
    (hs.trans (ENNReal.coe_le_coe.2 (lt_dyadicTime_upperDyadic s n).le))
    (ht.trans (ENNReal.coe_le_coe.2 (lt_dyadicTime_upperDyadic t n).le))).symm

private def After (a : Drive) : Prop :=
  ∀ p q : ℕ × ℕ, a.life ≤ (dyadicTime p : ℝ≥0∞) → a.life ≤ (dyadicTime q : ℝ≥0∞) →
    a.W (dyadicTime p) = a.W (dyadicTime q) ∧
    ∀ s i, a.V s i (dyadicTime p) = a.V s i (dyadicTime q)

private theorem measurableSet_after : MeasurableSet {a : Drive | After a} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun p => Measurable.forall fun q => ?_)
  refine (measurableSet_setOfPred.1 (measurableSet_le measurable_drive_life measurable_const)).imp ?_
  refine (measurableSet_setOfPred.1 (measurableSet_le measurable_drive_life measurable_const)).imp ?_
  refine (measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_drive_W_at (dyadicTime p))
    (measurable_drive_W_at (dyadicTime q)))).and ?_
  exact Measurable.forall fun s => Measurable.forall fun i =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_drive_V_at s i (dyadicTime p))
      (measurable_drive_V_at s i (dyadicTime q)))

private def Padded (w : Word) (a : Drive) : Prop :=
  ∀ s i, (w.atSide s).length ≤ i → ∀ p : ℕ × ℕ, a.V s i (dyadicTime p) = 0

private theorem measurableSet_padded (w : Word) : MeasurableSet {a : Drive | Padded w a} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun i => ?_)
  by_cases h : (w.atSide s).length ≤ i
  · simp only [h, true_implies]
    exact Measurable.forall fun p => measurableSet_setOfPred.1
      (measurableSet_eq_fun (measurable_drive_V_at s i (dyadicTime p)) measurable_const)
  · simp only [h, false_implies]
    exact measurable_const

private theorem measurableSet_continuous_drive :
    MeasurableSet {a : Drive | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} := by
  have hm : Measurable fun a : Drive => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_driveObs))
  have e : {a : Drive | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} =
      (fun a : Drive => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ⁻¹' {true} := by
    ext a; simp
  rw [e]
  exact hm (measurableSet_singleton _)

/-- The frozen-drive condition of the blueprint is Borel for every word. -/
theorem measurableSet_frozen (w : Word) : MeasurableSet {a : Drive | a.frozen w} := by
  have e : {a : Drive | a.frozen w} = {a | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} ∩
      {a | Padded w a} ∩ {a | After a} := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      refine ⟨⟨⟨h.1, h.2.1⟩, fun s i hi p => congrFun (h.2.2.1 s i hi) _⟩, ?_⟩
      intro p q hp hq
      exact ⟨((h.2.2.2 _ hp).1).trans (h.2.2.2 _ hq).1.symm,
        fun s i => ((h.2.2.2 _ hp).2 s i).trans ((h.2.2.2 _ hq).2 s i).symm⟩
    · rintro ⟨⟨⟨hW, hV⟩, hpad⟩, ha⟩
      refine ⟨hW, hV, ?_, ?_⟩
      · intro s i hi
        funext t
        have h := ((hV s i).tendsto t).comp (tendsto_dyadicTime_upperDyadic t)
        exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hpad s i hi _).symm)
      · intro t ht
        have hT : a.life ≤ (a.life.toNNReal : ℝ≥0∞) := by
          rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top ht)]
        exact ⟨continuous_of_dyadic_constant hW (fun p q hp hq => (ha p q hp hq).1) ht hT,
          fun s i => continuous_of_dyadic_constant (hV s i)
            (fun p q hp hq => (ha p q hp hq).2 s i) ht hT⟩
  rw [e]
  exact (measurableSet_continuous_drive.inter (measurableSet_padded w)).inter measurableSet_after

end IGBlueprint.Lib.N4_5FrozenObserve
