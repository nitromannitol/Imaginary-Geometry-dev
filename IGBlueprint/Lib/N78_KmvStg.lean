import IGBlueprint.Lib.N78_KmnOff
import IGBlueprint.Lib.N7_4FinBE
import IGBlueprint.Lib.N43_3FinJoi
import IGBlueprint.Lib.N4_5StageRead
import IGBlueprint.Lib.N18_1FinChrMean

/-!
# Node 78.1, the named mean: the stage of a stopped path

A path stopped on the first visit of a closed set is the path of the stopped stage (`through_stop`), and the stopped
stage of a regular simple stage is again regular and simple (`stop_simple`, `stop_regular`). So the reader of
`N4_5StageRead` finds the stopped stage from the stopped path alone (`stageOf_stop`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {w : Word} {a : Stage} {T : ℝ≥0}

/-- The path of the stage stopped at the first visit of `E` does not visit `E` before its end. -/
theorem stopped_through_inj (hF : Facts w a) {E : Set Sph} (hinj : InjOn a.η (Icc 0 T)) (hTE : ∀ r < T, pt (a.η r) ∉ E) :
    (RootData.stopped a T).path.through E = (RootData.stopped a T).path := by
  have hc := N4_3Start.eta_continuous hF.gen
  set c := (RootData.stopped a T).path with hcd
  rcases (bot_le : (0 : ℝ≥0) ≤ T).eq_or_lt with h0 | h0
  · have hr : ∀ t : ℝ, c.run t = pt (a.η 0) := by
      have h1 : c = Curve.ofFun fun _ => pt (a.η 0) := by
        rw [hcd, N43_3Fin.Joi.path_eq hc, ← h0]
        symm
        refine N1_2.ofFun_eq_ofRaw fun u => ?_
        show pt (a.η (((0 : ℝ≥0) : ℝ) * (u : ℝ)).toNNReal) = _
        simp
      intro t
      have h2 : ∀ t ∈ unitInterval, c.run t = pt (a.η 0) := fun t ht => by
        have h3 : c.run t ∈ c.trace := ⟨t, ht, rfl⟩
        rw [h1, N5_2.trace_ofFun continuousOn_const] at h3
        obtain ⟨_, _, h4⟩ := h3
        rw [← h1] at h4
        exact h4.symm
      by_cases ht : t ∈ unitInterval
      · exact h2 t ht
      · rcases lt_or_ge t 0 with h | h
        · rw [← h2 0 ⟨le_rfl, zero_le_one⟩]
          unfold Curve.run
          rw [dite_eq_right ht, ite_eq_left h, dite_eq_left ⟨le_rfl, zero_le_one⟩]; rfl
        · rw [← h2 1 ⟨zero_le_one, le_rfl⟩]
          unfold Curve.run
          rw [dite_eq_right ht, ite_eq_right (not_lt.2 h), dite_eq_left ⟨zero_le_one, le_rfl⟩]; rfl
    conv_rhs => rw [← N62_7Fin.ofFun_run c]
    show Curve.ofFun (fun s => c.run (0 + (c.firstTime E - 0) * s)) = _
    congr 1; funext s; rw [hr, hr]
  · obtain ⟨hs, -, hfin, htr⟩ := N43_3Fin.Joi.path_facts hc h0 hinj
    have h1 : c.firstTime E = 1 := by
      refine le_antisymm (N4_1.firstTime_mem c E).2 (le_csInf (insert_nonempty _ _) ?_)
      rintro t (rfl | ⟨ht, htE⟩)
      · exact le_rfl
      · have h3 : c.run t ∈ c.trace := ⟨t, ht, rfl⟩
        rw [hcd, htr] at h3
        obtain ⟨s, hsT, h4⟩ := h3
        rcases hsT.2.lt_or_eq with h5 | h5
        · rw [hcd, ← h4] at htE
          exact absurd htE (hTE s h5)
        · refine (hs ht ⟨zero_le_one, le_rfl⟩ ?_).ge
          rw [← h4, h5]
          exact hfin.symm
    show c.part 0 (c.firstTime E) = c
    rw [h1, N1_1.part_zero_one]

theorem stopped_through (hF : Facts w a) {E : Set Sph} (hT : (T : ℝ≥0∞) < a.life) (hTE : ∀ r < T, pt (a.η r) ∉ E) :
    (RootData.stopped a T).path.through E = (RootData.stopped a T).path :=
  stopped_through_inj hF (fun _ hx _ hy e =>
    hF.simple.1 ((ENNReal.coe_le_coe.2 hx.2).trans_lt hT) ((ENNReal.coe_le_coe.2 hy.2).trans_lt hT) e) hTE

/-- **The path stopped at the first visit of a closed set is the path of the stopped stage.** -/
theorem through_stop (hF : Facts w a) {E : Set Sph} (hT : (T : ℝ≥0∞) < a.life) (hTE : ∀ r < T, pt (a.η r) ∉ E)
    (hE : pt (a.η T) ∈ E) : a.path.through E = (RootData.stopped a T).path := by
  have h := N4_1Cut.through_stopSt hF.gen hE hTE le_rfl
  rw [N78_Kmn.path_stopped] at h
  rw [← h, stopped_through hF hT hTE]

/-- A path which does not visit the set before its end is not stopped. -/
theorem through_free (hF : Facts w a) {E : Set Sph} (hE : ∀ r, pt (a.η r) ∉ E) :
    a.path.through E = a.path := by
  have hg := PathMeasurable.good_of_generated hF.gen
  have hc : ContinuousOn a.fromTime (Icc 0 1) := PathMeasurable.fromTime_continuousOn_good hg
  have h1 : N51_4Fin.fst1 a.fromTime E = 1 := by
    refine le_antisymm N51_4Fin.fst1_mem.2 (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | ⟨ht, htE⟩)
    · exact le_rfl
    · by_contra h
      unfold Stage.fromTime at htE
      rw [ite_eq_left (not_le.1 h)] at htE
      exact hE _ htE
  rw [show a.path = Curve.ofFun a.fromTime from rfl, N51_4Fin.through_ofFun hc, h1]
  simp only [one_mul]

/-- A path which does not visit the set before its lifetime is not stopped, even if its end is in the set. -/
theorem through_free' (hF : Facts w a) {E : Set Sph} (hE : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → pt (a.η r) ∉ E) :
    a.path.through E = a.path := by
  by_cases h : ∀ r, pt (a.η r) ∉ E
  · exact through_free hF h
  push Not at h
  obtain ⟨t, ht⟩ := h
  have hlt : a.life ≤ t := not_lt.1 fun h => hE t h ht
  have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hlt
  set T := a.life.toNNReal with hTd
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
  have hTE : pt (a.η T) ∈ E := by rwa [hF.gen.2.2.1 t hlt] at ht
  have hb : ∀ r < T, pt (a.η r) ∉ E := fun r hr => hE r (by rw [← hTl]; exact ENNReal.coe_lt_coe.2 hr)
  have hinj : InjOn a.η (Icc 0 T) := by
    intro x hx y hy e
    rcases hx.2.lt_or_eq with h1 | h1 <;> rcases hy.2.lt_or_eq with h2 | h2
    · exact hF.simple.1 (by rw [← hTl]; exact ENNReal.coe_lt_coe.2 h1) (by rw [← hTl]; exact ENNReal.coe_lt_coe.2 h2) e
    · exact absurd hTE (by rw [← h2, ← e]; exact hb x h1)
    · exact absurd hTE (by rw [← h1, e]; exact hb y h2)
    · rw [h1, h2]
  have h1 := N4_1Cut.through_stopSt hF.gen hTE hb le_rfl
  have h2 := N4_1Cut.path_stopSt_life hF.gen hl
  rw [N78_Kmn.path_stopped] at h1 h2
  rw [← h1, stopped_through_inj hF hinj hb, h2]

/-- The first visit before the lifetime, or none. -/
theorem visit_cases' (hF : Facts w a) {E : Set Sph} (hE : IsClosed E) :
    (∃ T : ℝ≥0, (T : ℝ≥0∞) < a.life ∧ (∀ r < T, pt (a.η r) ∉ E) ∧ pt (a.η T) ∈ E ∧
      a.path.through E = (RootData.stopped a T).path) ∨
      (∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → pt (a.η r) ∉ E) ∧ a.path.through E = a.path := by
  by_cases h : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ E
  · left
    obtain ⟨t, ht, htE⟩ := h
    have hZ : IsClosed {t : ℝ≥0 | pt (a.η t) ∈ E} :=
      hE.preimage (OnePoint.continuous_coe.comp (N4_3Start.eta_continuous hF.gen))
    set σ : ℝ≥0 := sInf {t : ℝ≥0 | pt (a.η t) ∈ E} with hσ
    have hm : pt (a.η σ) ∈ E := hZ.csInf_mem ⟨t, htE⟩ ⟨(0 : ℝ≥0), fun _ _ => bot_le⟩
    have hb : ∀ r < σ, pt (a.η r) ∉ E := fun r hr hrE =>
      absurd (csInf_le (a := r) ⟨(0 : ℝ≥0), fun _ _ => bot_le⟩ hrE) (not_le.2 hr)
    have hσl : (σ : ℝ≥0∞) < a.life :=
      (ENNReal.coe_le_coe.2 (csInf_le (a := t) ⟨(0 : ℝ≥0), fun _ _ => bot_le⟩ htE)).trans_lt ht
    exact ⟨σ, hσl, hb, hm, through_stop hF hσl hb hm⟩
  · push Not at h
    exact Or.inr ⟨h, through_free' hF h⟩

/-- The first visit, or none. -/
theorem visit_cases (hF : Facts w a) (hl : a.life = ⊤) {E : Set Sph} (hE : IsClosed E) :
    (∃ T : ℝ≥0, (∀ r < T, pt (a.η r) ∉ E) ∧ pt (a.η T) ∈ E ∧ a.path.through E = (RootData.stopped a T).path) ∨
      (∀ r, pt (a.η r) ∉ E) ∧ a.path.through E = a.path := by
  by_cases h : ∃ t, pt (a.η t) ∈ E
  · left
    have hZ : IsClosed {t : ℝ≥0 | pt (a.η t) ∈ E} :=
      hE.preimage (OnePoint.continuous_coe.comp (N4_3Start.eta_continuous hF.gen))
    set σ : ℝ≥0 := sInf {t : ℝ≥0 | pt (a.η t) ∈ E} with hσ
    have hm : pt (a.η σ) ∈ E := hZ.csInf_mem h ⟨(0 : ℝ≥0), fun _ _ => bot_le⟩
    have hb : ∀ r < σ, pt (a.η r) ∉ E := fun r hr hrE =>
      absurd (csInf_le (a := r) ⟨(0 : ℝ≥0), fun _ _ => bot_le⟩ hrE) (not_le.2 hr)
    exact ⟨σ, hb, hm, through_stop hF (by rw [hl]; exact ENNReal.coe_lt_top) hb hm⟩
  · push Not at h
    exact Or.inr ⟨h, through_free hF h⟩

/-! ### The stopped stage is regular and simple -/

theorem stop_reg' (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : N42_1Fin.Reg w (RootData.stopped a T) :=
  N7_4Fin.stop_reg hF (N8_2Fin.Pre.of_facts hF) hT

theorem stop_simple (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : N2_8.SimpleStage (RootData.stopped a T) := by
  have hrec : ∀ (s : Side) (t : ℝ≥0), t ≤ T → N2_8.NewRecord a s t → N2_8.NewRecord (RootData.stopped a T) s t := by
    rintro s t ht ⟨h1, h2, h3⟩
    have e : ∀ u ≤ t, (RootData.stopped a T).η u = a.η u := fun u hu => by
      show a.η (min T u) = _
      rw [min_eq_right (hu.trans ht)]
    refine ⟨by rw [e t le_rfl]; exact h1, by rw [e t le_rfl]; exact h2, fun u hu h => ?_⟩
    rw [e u hu.le] at h ⊢
    rw [e t le_rfl]
    exact h3 u hu h
  refine ⟨fun x hx y hy h => (stop_reg' hF hT).inj
    (le_of_lt (show (x : ℝ≥0∞) < _ from hx)) (le_of_lt (show (y : ℝ≥0∞) < _ from hy)) h, fun t h0 ht him => ?_,
    fun s x hx t ht => ?_⟩
  · have ht' : t < T := ENNReal.coe_lt_coe.1 ht
    have e : (RootData.stopped a T).η t = a.η t := by
      show a.η (min T t) = _
      rw [min_eq_right ht'.le]
    rw [e] at him
    obtain ⟨s, hs⟩ := hF.simple.2.1 t h0 ((ENNReal.coe_lt_coe.2 ht').trans hT) him
    exact ⟨s, hrec s t ht'.le hs⟩
  · obtain ⟨h0, h1, h2, h3⟩ := ht
    have h1' : t ≤ T := ENNReal.coe_le_coe.1 h1
    have hex : ∀ v ≤ t, ((RootData.stopped a T).toDrive.exposed x v ↔ a.toDrive.exposed x v) := fun v hv =>
      exists_congr fun u => InteractingSLE.Ito.isForwardSol_iff_of_eqOn (fun r hr => by
        show a.W (min T r.toNNReal) = a.W r.toNNReal
        rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans (hv.trans h1'))]) u
    have h4 := hF.simple.2.2 s x hx t ⟨h0, (ENNReal.coe_le_coe.2 h1').trans hT.le, fun h => h2 ((hex t le_rfl).2 h),
      fun v hv => (hex v hv.le).1 (h3 v hv)⟩
    refine ⟨hrec s t h1' h4.1, ?_⟩
    show |x| ≤ |(a.η (min T t)).re|
    rw [min_eq_right h1']
    exact h4.2

theorem stop_facts (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : Facts w (RootData.stopped a T) :=
  have h := stop_reg' hF hT
  ⟨h.fr, h.gen, stop_simple hF hT, h.zero, h.tr⟩

theorem regular_of_facts (hF : Facts w a) (hl : 0 < a.life) : N2_3.Regular w a := by
  have h := hF.trans 0 (by simpa using hl)
  refine ⟨hF.frozen, hF.gen, hF.zero, fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, he⟩ := h.1 i
    exact (he ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsLeftForceImage.apply_zero hv)
  · obtain ⟨v, hv, he⟩ := h.2 j
    exact (he ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsRightForceImage.apply_zero hv)

theorem stop_regular (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : N2_3.Regular w (RootData.stopped a T) := by
  have h := stop_facts hF hT
  have h1 := regular_of_facts hF (bot_le.trans_lt hT)
  refine ⟨h.frozen, h.gen, h.zero, fun i => ?_, fun j => ?_⟩
  · show a.V .left i (min T 0) = _
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T)]; exact h1.2.2.2.1 i
  · show a.V .right j (min T 0) = _
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T)]; exact h1.2.2.2.2 j

/-! ### The reader -/

/-- The stage of a path, for a word. -/
def stageOf (w : Word) : Curve → Stage := Classical.choose (N4_5StageRead.exists_stage_read w)

theorem measurable_stageOf (w : Word) : Measurable (stageOf w) :=
  (Classical.choose_spec (N4_5StageRead.exists_stage_read w)).1

theorem stageOf_path (hr : N2_3.Regular w a) (hF : Facts w a) : stageOf w a.path = a :=
  (Classical.choose_spec (N4_5StageRead.exists_stage_read w)).2 a hr hF.simple hF.trans

theorem stageOf_stop (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) :
    stageOf w (RootData.stopped a T).path = RootData.stopped a T :=
  stageOf_path (stop_regular hF hT) (stop_facts hF hT)

end IGBlueprint.Lib.N78_Kmv

namespace IGBlueprint.E3
open IGBlueprint.Lib

/-- **The mean of the field given the path `c`**, a function of the path alone: at `z` the limit of the means of the stage of `c`
as the time increases to the end of the path, or to the time at which the path swallows `z`. -/
def obsMean (k : ℝ) (w : Word) (c : Curve) (z : ℂ) : ℝ :=
  if (N78_Kmv.stageOf w c).life = 0 then w.mean k z else N4_5MeanObserve.meanObs k w (z, N78_Kmv.stageOf w c)

end IGBlueprint.E3
