import IGBlueprint.Lib.N66_3FinTca
import IGBlueprint.Lib.CurveBorel

/-!
# Node 66.3: the clock of the capacity is measurable

`l ω` is a continuous path which is measurable at each time. `hit_meas`: the visit of a point before a time is an event. `Hs`: the event that the
path visited `e` before the time `s` and did not visit `f` up to `s`. `tcl_time`, `tcl_path`: on this event the time of `s` in the capacity
clock, and the path up to it, are measurable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N44_2Fin (eval_meas)

variable {Ω : Type} [MeasurableSpace Ω] {l : Ω → ℝ≥0 → Sph} (hc : ∀ ω, Continuous (l ω)) (hm : ∀ t, Measurable fun ω => l ω t)
include hc hm

/-- **The visit of a point before a time is an event.** -/
theorem hit_meas (p : Sph) (s : ℝ≥0) : MeasurableSet {ω | ∃ t ≤ s, l ω t = p} := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  have hbs : BorelSpace Sph := ⟨rfl⟩
  set u := TopologicalSpace.denseSeq ℝ≥0 with hu
  have e : {ω | ∃ t ≤ s, l ω t = p} = ⋂ n : ℕ, ⋃ m : ℕ, {ω | dist (l ω (min (u m) s)) p < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hf : Continuous fun t => dist (l ω (min t s)) p := ((hc ω).comp (continuous_id.min continuous_const)).dist continuous_const
    constructor
    · rintro ⟨t, ht, h1⟩ n
      have h2 : IsOpen {t | dist (l ω (min t s)) p < 1 / ((n : ℝ) + 1)} := isOpen_lt hf continuous_const
      obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open h2 ⟨t, by
        show dist (l ω (min t s)) p < _
        rw [min_eq_left ht, h1, dist_self]; exact Nat.one_div_pos_of_nat⟩
      exact ⟨m, hm⟩
    · intro h
      obtain ⟨t, ht, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (bot_le : (0:ℝ≥0) ≤ s)) hf.continuousOn
      refine ⟨t, ht.2, ?_⟩
      have h2 : dist (l ω (min t s)) p ≤ 0 := le_of_forall_pos_lt_add fun ε hε => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨m, hm⟩ := h n
        have h3 : dist (l ω (min t s)) p ≤ dist (l ω (min (min (u m) s) s)) p := h1 ⟨bot_le, min_le_right _ _⟩
        rw [min_assoc, min_self] at h3
        rw [zero_add]; exact h3.trans_lt (hm.trans hn)
      have h3 := dist_le_zero.1 h2
      rwa [min_eq_left ht.2] at h3
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.preimage (hm _)

omit hc hm [MeasurableSpace Ω] in
/-- The event of the time `s`. -/
def Hs (l : Ω → ℝ≥0 → Sph) (e f : Sph) (s : ℝ≥0) : Set Ω := {ω | (∃ t < s, l ω t = e) ∧ ∀ t ≤ s, l ω t ≠ f}

theorem hs_meas (e f : Sph) (s : ℝ≥0) : MeasurableSet (Hs l e f s) := by
  set u := TopologicalSpace.denseSeq ℝ≥0 with hu
  have e1 : Hs l e f s = (⋃ m : ℕ, {ω | u m < s ∧ ∃ t ≤ u m, l ω t = e}) ∩ {ω | ∃ t ≤ s, l ω t = f}ᶜ := by
    ext ω
    simp only [Hs, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
    refine and_congr_left fun _ => ⟨fun ⟨t, ht, h1⟩ => ?_, fun ⟨m, h1, t, h2, h3⟩ => ⟨t, h2.trans_lt h1, h3⟩⟩
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht)
    exact ⟨m, hm.2, t, hm.1.le, h1⟩
  rw [e1]
  refine (MeasurableSet.iUnion fun m => ?_).inter (hit_meas hc hm f s).compl
  by_cases h : u m < s
  · simp only [h, true_and]; exact hit_meas hc hm e _
  · simp only [h, false_and]; exact MeasurableSet.empty

/-- The first visit is measurable on the event. -/
theorem fst_meas (e f : Sph) (s : ℝ≥0) : Measurable ((Hs l e f s).indicator fun ω => fst (l ω) e) := by
  refine measurable_of_Iic fun x => ?_
  have e1 : (Hs l e f s).indicator (fun ω => fst (l ω) e) ⁻¹' Iic x = (Hs l e f s ∩ {ω | ∃ t ≤ x, l ω t = e}) ∪ (Hs l e f s)ᶜ := by
    ext ω
    by_cases hω : ω ∈ Hs l e f s
    · simp only [mem_preimage, indicator_of_mem hω, mem_Iic, mem_union, mem_inter_iff, hω, true_and, mem_compl_iff, not_true_eq_false, or_false, mem_ofPred_eq]
      have hcl : IsClosed {t | l ω t = e} := isClosed_eq (hc ω) continuous_const
      obtain ⟨t₀, -, h0⟩ := hω.1
      constructor
      · intro h1
        exact ⟨fst (l ω) e, h1, hcl.csInf_mem (s := {t | l ω t = e}) ⟨t₀, h0⟩ (OrderBot.bddBelow _)⟩
      · rintro ⟨t, h1, h2⟩
        exact (csInf_le (s := {t | l ω t = e}) (OrderBot.bddBelow _) h2).trans h1
    · simp [hω]
  rw [e1]
  exact ((hs_meas hc hm e f s).inter (hit_meas hc hm e x)).union (hs_meas hc hm e f s).compl

variable {Gv : Sph → ℂ} (hGv : Measurable Gv) {e f : Sph} {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet A) {x : Ω → HalfPath} {γ : Ω → ℝ≥0 → ℝ≥0}
  (h : ∀ ω ∈ A, Tcl Gv (l ω) e f (x ω) (γ ω)) {T : Ω → ℝ≥0} (hT : ∀ ω ∈ A ∩ Hs l e f s, 0 < T ω ∧ γ ω (T ω) = s)

include hGv in
theorem vp_meas (v : ℝ≥0) : Measurable ((Hs l e f s).indicator fun ω => (Vp Gv (l ω) e s).η v) := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h1 := fst_meas hc hm e f s
  have h2 : Measurable fun ω => l ω ((Hs l e f s).indicator (fun ω => fst (l ω) e) ω + v * (s - (Hs l e f s).indicator (fun ω => fst (l ω) e) ω)) :=
    eval_meas (Y := fun t ω => l ω t) hc hm (h1.add (measurable_const.mul (measurable_const.sub h1)))
  have h3 : Measurable fun ω => if v ≤ 1 then Gv (l ω ((Hs l e f s).indicator (fun ω => fst (l ω) e) ω + v * (s - (Hs l e f s).indicator (fun ω => fst (l ω) e) ω)))
      else Gv (l ω s) + ((v : ℝ) - 1 : ℝ) * Complex.I := by
    split_ifs
    · exact hGv.comp h2
    · exact (hGv.comp (hm s)).add_const _
  convert h3.indicator (hs_meas hc hm e f s) using 1
  funext ω
  by_cases hω : ω ∈ Hs l e f s
  · simp only [indicator_of_mem hω]; rfl
  · simp only [indicator_of_notMem hω]

include hA h hT hGv

/-- The paths read from `l`. -/
theorem vp_valid : ∀ ω ∈ A ∩ Hs l e f s, (Vp Gv (l ω) e s).valid := fun ω hω =>
  ((h ω hω.1).vp (hT ω hω).1 (hT ω hω).2).1

/-- The path read from `l`, off the event the vertical ray. -/
theorem vp_meas' : ∃ Y : Ω → HalfPath, (∀ ω ∈ A ∩ Hs l e f s, Y ω = Vp Gv (l ω) e s) ∧ ∀ v, Measurable fun ω => (Y ω).η v := by
  classical
  refine ⟨fun ω => ⟨(A ∩ Hs l e f s).indicator (fun ω v => (Vp Gv (l ω) e s).η v) ω⟩, fun ω hω => ?_, fun v => ?_⟩
  · show HalfPath.mk _ = _
    rw [indicator_of_mem hω]
  · have h1 := (vp_meas hc hm hGv (e := e) (f := f) (s := s) v).indicator hA
    rw [indicator_indicator] at h1
    convert h1 using 1
    funext ω
    by_cases hω : ω ∈ A ∩ Hs l e f s
    · show (A ∩ Hs l e f s).indicator (fun ω v => (Vp Gv (l ω) e s).η v) ω v = _
      rw [indicator_of_mem hω, indicator_of_mem hω]
    · show (A ∩ Hs l e f s).indicator (fun ω v => (Vp Gv (l ω) e s).η v) ω v = _
      rw [indicator_of_notMem hω, indicator_of_notMem hω]; rfl

/-- **The time is measurable.** -/
theorem tcl_time : Measurable ((A ∩ Hs l e f s).indicator T) := by
  classical
  obtain ⟨Y, hY, hYm⟩ := vp_meas' hc hm hGv hA h hT
  have hE := hA.inter (hs_meas hc hm e f s)
  have h1 := measurable_cap (X := Y) (t := 1) hE (fun ω hω => by rw [hY ω hω]; exact vp_valid hc hm hGv hA h hT ω hω) fun s _ => hYm s
  convert h1.real_toNNReal using 1
  funext ω
  by_cases hω : ω ∈ A ∩ Hs l e f s
  · rw [indicator_of_mem hω]
    simp only [hω, ite_true, Real.toNNReal_coe]
    rw [hY ω hω]; exact (h ω hω.1).time (hT ω hω).1 (hT ω hω).2
  · rw [indicator_of_notMem hω]; simp only [hω, ite_false, Real.toNNReal_zero]

/-- **The path is measurable.** -/
theorem tcl_path (t : ℝ≥0) : Measurable ((A ∩ Hs l e f s).indicator fun ω => (x ω).η (min t (T ω))) := by
  classical
  obtain ⟨Y, hY, hYm⟩ := vp_meas' hc hm hGv hA h hT
  have hE := hA.inter (hs_meas hc hm e f s)
  have hTm := tcl_time hc hm hGv hA h hT
  set B := A ∩ Hs l e f s with hB
  have hYv : ∀ ω ∈ B, (Y ω).valid := fun ω hω => by rw [hY ω hω]; exact vp_valid hc hm hGv hA h hT ω hω
  have hp : ∀ ω ∈ B, Qc (Y ω) (min t (T ω)) ≤ 1 ∧ (x ω).η (min t (T ω)) = (Y ω).η (Qc (Y ω) (min t (T ω))) ∧
      ∀ y ≤ 1, Qc (Y ω) (min t (T ω)) ≤ y ↔ min t (T ω) ≤ (Y ω).cap y := fun ω hω => by
    rw [hY ω hω]; exact (h ω hω.1).path (hT ω hω).1 (hT ω hω).2 (min_le_right _ _)
  -- the clock is measurable
  have hq : Measurable (B.indicator fun ω => Qc (Y ω) (min t (T ω))) := by
    refine measurable_of_Iic fun y => ?_
    have hc1 := measurable_cap (X := Y) (t := y) hE hYv fun s _ => hYm s
    have e1 : B.indicator (fun ω => Qc (Y ω) (min t (T ω))) ⁻¹' Iic y =
        Bᶜ ∪ (B ∩ {ω | 1 ≤ y ∨ ((min t (B.indicator T ω) : ℝ≥0) : ℝ) ≤ if ω ∈ B then ((Y ω).cap y : ℝ) else 0}) := by
      ext ω
      by_cases hω : ω ∈ B
      · simp only [mem_preimage, indicator_of_mem hω, mem_Iic, mem_union, mem_compl_iff, hω, not_true_eq_false, false_or, mem_inter_iff, true_and, mem_ofPred_eq, ite_true,
          NNReal.coe_le_coe]
        rcases le_total y 1 with hy | hy
        · rw [(hp ω hω).2.2 y hy]
          refine ⟨Or.inr, fun h' => h'.elim (fun h1 => ?_) id⟩
          rw [← (hp ω hω).2.2 y hy]; exact (hp ω hω).1.trans h1
        · exact ⟨fun _ => .inl hy, fun _ => (hp ω hω).1.trans hy⟩
      · simp [hω]
    rw [e1]
    refine hE.compl.union (hE.inter ?_)
    by_cases hy : 1 ≤ y
    · simp only [hy, true_or]; exact MeasurableSet.univ
    · simp only [hy, false_or]
      convert measurableSet_le (measurable_const.min hTm).coe_nnreal_real hc1 <;> rfl
  -- evaluation
  let Z : ℝ≥0 → Ω → ℂ := fun v ω => if ω ∈ B then (Y ω).η v else 0
  have hZc : ∀ ω, Continuous fun v => Z v ω := fun ω => by
    by_cases hω : ω ∈ B
    · simp only [Z, hω, ite_true]; exact (hYv ω hω).1
    · simp only [Z, hω, ite_false]; exact continuous_const
  have hZm : ∀ v, Measurable (Z v) := fun v => Measurable.ite hE (hYm v) measurable_const
  have h2 := eval_meas hZc hZm hq
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ B
  · simp only [Z, indicator_of_mem hω, hω, ite_true]; exact (hp ω hω).2.1
  · simp only [Z, indicator_of_notMem hω, hω, ite_false]

end IGBlueprint.Lib.N66_3Fin
