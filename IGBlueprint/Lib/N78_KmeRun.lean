import IGBlueprint.Lib.N78_KmeSol
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N4_5DriverRead

/-!
# Node 78.1, `FlowMeasStmt`: the runs of a word are a Borel set of codes

`IsRun w a`: the clauses of `IsRunOf` without the curve. `meas_runs`: the set of pairs (word, code) with `IsRun w (dcd c)` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint

/-- A run of `w`, along any curve. -/
def IsRun (w : Word) (a : Stage) : Prop := a.toDrive.frozen w ∧ a.generated ∧ E3.ForceFlow w a

/-! ### The time cut at the lifetime -/

/-- `t` cut at `T`. -/
def clip (T : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) T).toNNReal

theorem min_ne (T : ℝ≥0∞) (t : ℝ≥0) : min (t : ℝ≥0∞) T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

theorem coe_clip (T : ℝ≥0∞) (t : ℝ≥0) : (clip T t : ℝ≥0∞) = min (t : ℝ≥0∞) T := ENNReal.coe_toNNReal (min_ne T t)

theorem clip_le (T : ℝ≥0∞) (t : ℝ≥0) : (clip T t : ℝ≥0∞) ≤ T := (coe_clip T t).trans_le (min_le_right _ _)

theorem clip_of_le {T : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ T) : clip T t = t := by
  unfold clip; rw [min_eq_left h, ENNReal.toNNReal_coe]

theorem clip_of_ge {T : ℝ≥0∞} {t : ℝ≥0} (h : T ≤ (t : ℝ≥0∞)) : clip T t = T.toNNReal := by
  unfold clip; rw [min_eq_right h]

theorem cont_clip (T : ℝ≥0∞) : Continuous (clip T) :=
  continuous_iff_continuousAt.2 fun t => (ENNReal.tendsto_toNNReal (min_ne T t)).comp (ENNReal.continuous_coe.min continuous_const).continuousAt

theorem meas_clip (t : ℝ≥0) : Measurable fun T => clip T t := ENNReal.measurable_toNNReal.comp (measurable_const.min measurable_id)

/-- A closed condition up to `T` is read at rational times. -/
theorem forall_clip {T : ℝ≥0∞} {C : Set ℝ≥0} (hC : IsClosed C) : (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → t ∈ C) ↔ ∀ q, clip T (rat q) ∈ C := by
  refine ⟨fun h q => h _ (clip_le _ _), fun h t ht => ?_⟩
  have h1 : clip T ⁻¹' C = univ := by
    refine eq_univ_of_forall fun t => closure_minimal ?_ (hC.preimage (cont_clip T)) (rat_dense t)
    rintro _ ⟨q, rfl⟩
    exact h q
  have h2 : t ∈ clip T ⁻¹' C := h1 ▸ mem_univ t
  rwa [mem_preimage, clip_of_le ht] at h2

/-- A path is constant after `T`. -/
theorem frozen_iff {β : Type*} [TopologicalSpace β] [T2Space β] {T : ℝ≥0∞} {f : ℝ≥0 → β} (hf : Continuous f) :
    (∀ t : ℝ≥0, T ≤ (t : ℝ≥0∞) → f t = f T.toNNReal) ↔ ∀ q, f (rat q) = f (clip T (rat q)) := by
  constructor
  · intro h q
    rcases le_total (rat q : ℝ≥0∞) T with h1 | h1
    · rw [clip_of_le h1]
    · rw [clip_of_ge h1]; exact h _ h1
  · intro h t ht
    have h1 : f = f ∘ clip T := hf.ext_on rat_dense (hf.comp (cont_clip T)) (by rintro _ ⟨q, rfl⟩; exact h q)
    rw [congrFun h1 t, Function.comp_apply, clip_of_ge ht]

/-! ### The clauses -/

theorem forceFlow_iff (w : Word) (a : Stage) : E3.ForceFlow w a ↔ a.W 0 = 0 ∧
    ∀ s : Side, ∀ i : ℕ, i < (w.atSide s).length → Solves s.sign ((w.atSide s).getD i (0, 0)).1 a.life a.W (a.V s i) := by
  have hL : ∀ i : Fin w.left.length, ((w.atSide .left).getD i (0, 0)).1 = w.xL i := fun i => by
    show (w.left.getD i (0, 0)).1 = (w.left.get i).1
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  have hR : ∀ i : Fin w.right.length, ((w.atSide .right).getD i (0, 0)).1 = w.xR i := fun i => by
    show (w.right.getD i (0, 0)).1 = (w.right.get i).1
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    refine ⟨h0, fun s i hi => ?_⟩
    cases s
    · refine ⟨fun t ht => ?_, (h3 ⟨i, hi⟩).trans (hL ⟨i, hi⟩).symm, h5 ⟨i, hi⟩⟩
      obtain ⟨e1, e2, e3⟩ := h1 ⟨i, hi⟩ t ht
      refine ⟨?_, e2, by rw [hL ⟨i, hi⟩]; exact e3⟩
      have e1' : a.V .left i t ≤ a.W t := e1
      show 0 ≤ (-1 : ℝ) * _
      linarith
    · refine ⟨fun t ht => ?_, (h4 ⟨i, hi⟩).trans (hR ⟨i, hi⟩).symm, h6 ⟨i, hi⟩⟩
      obtain ⟨e1, e2, e3⟩ := h2 ⟨i, hi⟩ t ht
      refine ⟨?_, e2, by rw [hR ⟨i, hi⟩]; exact e3⟩
      have e1' : a.W t ≤ a.V .right i t := e1
      show 0 ≤ (1 : ℝ) * _
      linarith
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i t ht => ?_, fun i t ht => ?_, fun i => (h .left i i.2).2.1.trans (hL i), fun i => (h .right i i.2).2.1.trans (hR i),
      fun i => (h .left i i.2).2.2, fun i => (h .right i i.2).2.2⟩
    · obtain ⟨e1, e2, e3⟩ := (h .left i i.2).1 t ht
      rw [hL i] at e3
      refine ⟨?_, e2, e3⟩
      show a.V .left i t ≤ a.W t
      have e1' : 0 ≤ (-1 : ℝ) * (a.V .left i t - a.W t) := e1
      linarith
    · obtain ⟨e1, e2, e3⟩ := (h .right i i.2).1 t ht
      rw [hR i] at e3
      refine ⟨?_, e2, e3⟩
      show a.W t ≤ a.V .right i t
      have e1' : 0 ≤ (1 : ℝ) * (a.V .right i t - a.W t) := e1
      linarith

theorem frozen_dcd (w : Word) (c : Cod) : (dcd c).toDrive.frozen w ↔
    (∀ s i, (w.atSide s).length ≤ i → ∀ q, (dcd c).V s i (rat q) = 0) ∧
    (∀ q, (dcd c).W (rat q) = (dcd c).W (clip (dcd c).life (rat q))) ∧
    ∀ s i q, (dcd c).V s i (rat q) = (dcd c).V s i (clip (dcd c).life (rat q)) := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun s i hi q => congrFun (h1 s i hi) _, (frozen_iff (cont_W c)).1 fun t ht => (h2 t ht).1,
      fun s i => (frozen_iff (cont_V c s i)).1 fun t ht => (h2 t ht).2 s i⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cont_W c, cont_V c, fun s i hi => ?_, fun t ht => ⟨(frozen_iff (cont_W c)).2 h2 t ht, fun s i => (frozen_iff (cont_V c s i)).2 (h3 s i) t ht⟩⟩
    exact (cont_V c s i).ext_on rat_dense continuous_const (by rintro _ ⟨q, rfl⟩; exact h1 s i hi q)

/-- The driver moved to start at `0`. -/
def drv0 (c : Cod) (t : ℝ≥0) : ℝ := (dcd c).W t - (dcd c).W 0

theorem generated_dcd {c : Cod} (h0 : (dcd c).W 0 = 0) : (dcd c).generated ↔
    InteractingSLE.IsGeneratingTrace (drv0 c) (dcd c).life (dcd c).η ∧ (∀ q, 0 ≤ ((dcd c).η (clip (dcd c).life (rat q))).im) ∧
    (∀ q, (dcd c).η (rat q) = (dcd c).η (clip (dcd c).life (rat q))) ∧ dcd c ∈ PathMeasurable.good := by
  have e : drv0 c = (dcd c).W := by funext t; unfold drv0; rw [h0, sub_zero]
  rw [e]
  have hC : IsClosed {t : ℝ≥0 | 0 ≤ ((dcd c).η t).im} := isClosed_le continuous_const (Complex.continuous_im.comp (cont_eta c))
  constructor
  · intro h
    exact ⟨h.1, (forall_clip hC).1 h.2.1, (frozen_iff (cont_eta c)).1 h.2.2.1, PathMeasurable.good_of_generated h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, (forall_clip hC).2 h2, (frozen_iff (cont_eta c)).2 h3, fun hl => ?_⟩
    have h := PathMeasurable.tendsto_of_good h4
    unfold Stage.endPoint at h
    rwa [ite_eq_left hl] at h

/-! ### Measurability -/

/-- A continuous process of codes read at the cut time. -/
theorem meas_at_clip {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]
    {V : Cod → ℝ≥0 → β} (hV : ∀ a, Continuous (V a)) (hVm : ∀ t, Measurable fun a => V a t) (t : ℝ≥0) :
    Measurable fun c => V c (clip (dcd c).life t) :=
  (meas_joint hV hVm).comp (measurable_id.prodMk ((meas_clip t).comp meas_life))

theorem meas_gen : MeasurableSet {c : Cod | (dcd c).W 0 = 0 ∧ (dcd c).generated} := by
  have e : {c : Cod | (dcd c).W 0 = 0 ∧ (dcd c).generated} = {c | (dcd c).W 0 = 0} ∩
      ({c | InteractingSLE.IsGeneratingTrace (drv0 c) (dcd c).life (dcd c).η} ∩ ((⋂ q, {c | 0 ≤ ((dcd c).η (clip (dcd c).life (rat q))).im}) ∩
      ((⋂ q, {c | (dcd c).η (rat q) = (dcd c).η (clip (dcd c).life (rat q))}) ∩ dcd ⁻¹' PathMeasurable.good))) := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact and_congr_right fun h => generated_dcd h
  rw [e]
  refine (measurableSet_eq_fun (meas_W 0) measurable_const).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · exact InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace (w := fun t c => drv0 c t) (fun t => (meas_W t).sub (meas_W 0))
      (fun c => (cont_W c).sub continuous_const) (fun c => sub_self _) meas_life meas_eta cont_eta
  · exact MeasurableSet.iInter fun q => measurableSet_le measurable_const (Complex.measurable_im.comp (meas_at_clip cont_eta meas_eta _))
  · exact MeasurableSet.iInter fun q => measurableSet_eq_fun (meas_eta _) (meas_at_clip cont_eta meas_eta _)
  · exact PathMeasurable.measurableSet_good.preimage meas_dcd

theorem meas_len (s : Side) : Measurable fun w : Word => (w.atSide s).length := by
  cases s
  · exact measurable_fst.comp N42_1WordReads.measurable_lengths
  · exact measurable_snd.comp N42_1WordReads.measurable_lengths

theorem meas_lt_len (s : Side) (i : ℕ) : MeasurableSet {p : Word × Cod | i < (p.1.atSide s).length} :=
  measurableSet_lt measurable_const ((meas_len s).comp measurable_fst)

theorem countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => s = .left) fun s t h => by cases s <;> cases t <;> simp_all

/-- **The runs are a Borel set.** -/
theorem meas_runs : MeasurableSet {p : Word × Cod | IsRun p.1 (dcd p.2)} := by
  have := countable_side
  have e : {p : Word × Cod | IsRun p.1 (dcd p.2)} = (Prod.snd ⁻¹' {c : Cod | (dcd c).W 0 = 0 ∧ (dcd c).generated}) ∩
      ((⋂ s : Side, ⋂ i : ℕ, ({p : Word × Cod | i < (p.1.atSide s).length} ∪ ⋂ q, {p | (dcd p.2).V s i (rat q) = 0})) ∩
      ((⋂ q, {p | (dcd p.2).W (rat q) = (dcd p.2).W (clip (dcd p.2).life (rat q))}) ∩
      ((⋂ s : Side, ⋂ i : ℕ, ⋂ q, {p | (dcd p.2).V s i (rat q) = (dcd p.2).V s i (clip (dcd p.2).life (rat q))}) ∩
      ⋂ s : Side, ⋂ i : ℕ, ({p : Word × Cod | i < (p.1.atSide s).length}ᶜ ∪
        {p | Solves s.sign ((p.1.atSide s).getD i (0, 0)).1 (dcd p.2).life (dcd p.2).W ((dcd p.2).V s i)})))) := by
    ext ⟨w, c⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_union, mem_compl_iff, IsRun, frozen_dcd, forceFlow_iff, ← not_le,
      imp_iff_not_or, not_not]
    tauto
  rw [e]
  refine (meas_gen.preimage measurable_snd).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => (meas_lt_len s i).union
      (MeasurableSet.iInter fun q => measurableSet_eq_fun ((meas_V s i _).comp measurable_snd) measurable_const)
  · exact MeasurableSet.iInter fun q => measurableSet_eq_fun ((meas_W _).comp measurable_snd) ((meas_at_clip cont_W meas_W _).comp measurable_snd)
  · exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      measurableSet_eq_fun ((meas_V s i _).comp measurable_snd)
        ((meas_at_clip (V := fun c => (dcd c).V s i) (fun c => cont_V c s i) (meas_V s i) _).comp measurable_snd)
  · refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => (meas_lt_len s i).compl.union ?_
    exact meas_solves (α := Word × Cod) s.sign (fun p => cont_W p.2) (fun t => (meas_W t).comp measurable_snd) (fun p => cont_V p.2 s i)
      (fun t => (meas_V s i t).comp measurable_snd) (measurable_fst.comp ((N42_1WordReads.measurable_getD s i).comp measurable_fst))
      (meas_life.comp measurable_snd)

end IGBlueprint.Lib.N78_Kme
