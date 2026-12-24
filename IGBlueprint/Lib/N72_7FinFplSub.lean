import IGBlueprint.Lib.N72_7FinFplFn
import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N8_1FinHit

/-!
# Node 72.7, `PairStep` and `LiftStep`: the comparison of the points is null-measurable

`SubT`: `Sub` in terms of the trace of the path. `null_subT`: for measurable families it is null-measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {e κ : ℝ} {a a' : Stage}

/-- `Sub` in terms of a trace. -/
def SubT (e κ : ℝ) (a a' : Stage) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a'.life → (∀ s ≤ t, Gd e κ (a'.η s)) → pt (M e κ (a'.η t)) ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace

theorem mem_trace_iff (h : a.generated) {z : ℂ} : pt z ∈ a.path.trace ↔ ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ a.life ∧ a.η r = z := by
  constructor
  · intro h1
    by_cases h2 : a.path.finish = pt z
    · rw [N6_3Fin.path_finish_eq h] at h2
      unfold Stage.endPoint at h2
      split_ifs at h2 with h3
      · exact absurd h2.symm (OnePoint.coe_ne_infty z)
      · exact ⟨_, (ENNReal.coe_toNNReal h3).le, OnePoint.coe_injective h2⟩
    · obtain ⟨t, h3, h4⟩ := N8_1Fin.mem_trace_path h h1 h2
      exact ⟨t, h3.le, OnePoint.coe_injective h4⟩
  · rintro ⟨r, -, rfl⟩
    exact N4_5Q.mem_finiteTrace h r

theorem subT_iff (h : a.generated) : SubT e κ a a' ↔ Sub e κ a a' := by
  have h1 : ∀ z : ℂ, pt z ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace ↔ ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ a.life ∧ a.η r = z := fun z => by
    rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h)]
    exact mem_trace_iff h
  exact forall_congr' fun t => imp_congr Iff.rfl (imp_congr Iff.rfl (h1 _))

/-- The function that defines `Gd`. -/
def G (e κ : ℝ) (z : ℂ) : ℝ := max |z.im| (e + κ * z.re)

theorem gd_iff {f : ℝ≥0 → ℂ} (hf : Continuous f) (t : ℝ≥0) :
    (∀ s ≤ t, Gd e κ (f s)) ↔ ∃ n : ℕ, ∀ m : ℕ, 1 / ((n : ℝ) + 1) ≤ G e κ (f (min (TopologicalSpace.denseSeq ℝ≥0 m) t)) := by
  have hG : Continuous fun s => G e κ (f s) := by unfold G; fun_prop
  constructor
  · intro h
    obtain ⟨s, hs, hs'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := t))) hG.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < G e κ (f s) from h s hs.2)
    exact ⟨n, fun m => hn.le.trans (hs' ⟨zero_le, min_le_right _ _⟩)⟩
  · rintro ⟨n, hn⟩ s hs
    have h1 : IsClosed {s : ℝ≥0 | 1 / ((n : ℝ) + 1) ≤ G e κ (f (min s t))} :=
      isClosed_le continuous_const (hG.comp (continuous_id.min continuous_const))
    have h2 := (TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_eq ▸ h1.closure_subset_iff.2 (range_subset_iff.2 hn)
    have h3 : 1 / ((n : ℝ) + 1) ≤ G e κ (f (min s t)) := h2 (mem_univ s)
    rw [min_eq_left hs] at h3
    exact lt_of_lt_of_le (by positivity) h3

variable {Ω : Type} [MeasurableSpace Ω] {X X' : Ω → Stage} {E K : Ω → ℝ}

theorem null_subT [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] (hX : Measurable X) (hX' : Measurable X') (hE : Measurable E) (hK : Measurable K) :
    NullMeasurableSet {ω | X' ω ∈ N4_6Gen.Gen ∧ SubT (E ω) (K ω) (X ω) (X' ω)} P := by
  have h1 : Measurable (contVer X') := measurable_contVer hX'
  have h1f : Measurable fun q : Ω × ℝ≥0 => contVer X' q.1 := h1.comp measurable_fst
  have hc : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have hη : ∀ {T : Ω × ℝ≥0 → ℝ≥0}, Measurable T → Measurable fun q : Ω × ℝ≥0 => (contVer X' q.1).η (T q) := fun hT =>
    meas_eta_at h1f (fun q => contVer_cont X' q.1) hT
  have hEf : Measurable fun q : Ω × ℝ≥0 => E q.1 := hE.comp measurable_fst
  have hKf : Measurable fun q : Ω × ℝ≥0 => K q.1 := hK.comp measurable_fst
  have h2 : MeasurableSet {q : Ω × ℝ≥0 | ∀ s ≤ q.2, Gd (E q.1) (K q.1) ((contVer X' q.1).η s)} := by
    simp only [fun q : Ω × ℝ≥0 => gd_iff (e := E q.1) (κ := K q.1) (contVer_cont X' q.1).2 q.2, ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => measurableSet_le measurable_const ?_
    have h3 := hη (T := fun q => min (TopologicalSpace.denseSeq ℝ≥0 m) q.2) (measurable_const.min measurable_snd)
    exact (Complex.measurable_im.comp h3).abs.max (hEf.add (hKf.mul (Complex.measurable_re.comp h3)))
  have h4 : MeasurableSet {q : Ω × ℝ≥0 | pt (M (E q.1) (K q.1) ((contVer X' q.1).η q.2)) ∈ (Curve.ofRaw (PathMeasurable.raw (X q.1))).trace} := by
    have h5 : Measurable fun q : Ω × ℝ≥0 => M (E q.1) (K q.1) ((contVer X' q.1).η q.2) := by
      have h6 := hη measurable_snd
      have h7 := Complex.measurable_ofReal.comp hEf
      have h8 := Complex.measurable_ofReal.comp hKf
      exact (h7.mul (h8.mul h6)).div (h7.add (h8.mul h6))
    have h6 : Measurable fun q : Ω × ℝ≥0 => pt (M (E q.1) (K q.1) ((contVer X' q.1).η q.2)) := OnePoint.continuous_coe.measurable.comp h5
    exact (h6.prodMk (PathMeasurable.measurable_path'.comp (hX.comp measurable_fst))) N61_2Fin.measurable_mem_trace
  have h3 : NullMeasurableSet {ω | SubT (E ω) (K ω) (X ω) (contVer X' ω)} P :=
    null_forall P ((measurableSet_le hc (meas_life h1f)).imp (h2.imp h4))
  convert (hX' N4_6Gen.measurableSet_gen).nullMeasurableSet.inter h3 using 1
  ext ω
  refine and_congr_right fun h => ?_
  show _ ↔ SubT (E ω) (K ω) (X ω) (contVer X' ω)
  rw [show contVer X' ω = X' ω from ite_eq_left h]

end IGBlueprint.Lib.N72_7Fin.Fpl
