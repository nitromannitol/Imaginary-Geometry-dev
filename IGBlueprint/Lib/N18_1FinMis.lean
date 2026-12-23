import IGBlueprint.Lib.N18_1FinDefs
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_3Visit
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N2_5Every

/-!
# Node 18.1: almost every real point between the end marks is missed

`freshMiss : FreshMiss`. At a positive rational time the rest of the critical path, read in the
centred chart, is the chord of the word with the two weights `crit K` at the images `l ≤ 0 ≤ r` of
the end marks (`N15_3.restart_null`, `N6_3.ae_rker`). A fixed point `x` strictly between `l` and `r`
off zero has no nearer mark on its side, and the weight up to `x` is `0 > crit K`. So node 2.5,
in the form for a point which is not a mark (`N2_5.ae_ne_of_runs_uncovered_good`), says that this
chord misses `x` (`novisit_free`). Fubini gives almost every `x` at once (`section_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov
open QuantumZipper.RS (shiftDrive)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- **A point with no nearer mark is missed** by the whole chord when the critical weight is
negative. -/
theorem novisit_free {K : ℝ} (hK : 0 < K) (hc : crit K < 0) {w : Word} (hw : w.ordered) {s : Side}
    {x : ℝ} (hx : x ∈ s.ray) (hn : ∀ y ∈ w.sites s, |x| < |y|) :
    ∀ᵐ c ∂chordal K w, realPt x ∉ c.trace := by
  have hcum : w.cum s |x| = 0 := by
    unfold Word.cum
    refine Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.2 (hn _ ⟨_, List.get_mem _ i⟩))
  obtain ⟨e, X, hR, -, -⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have h := N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hK hw hx
    (fun ⟨y, hy, hlt⟩ => (hn y hy).not_gt hlt) (by rw [hcum]; exact hc) hR
  rw [N6_3.chordal_eq_raw hK hw hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    (N15_3.measurableSet_mem_trace' _).compl).2 ?_
  filter_upwards [h, hR.2.2] with ω hω hg hmem
  have hgood := PathMeasurable.good_of_generated hg.2
  obtain ⟨u, hu⟩ := (N15_3G1Cut.trace_ofRaw (PathMeasurable.raw (X ω)) ▸ hmem :
    realPt x ∈ range (PathMeasurable.raw (X ω)))
  rw [PathMeasurable.raw_apply, ite_eq_left hgood] at hu
  have key : ∀ t : ℝ≥0, (X ω).η t ≠ (x : ℂ) := fun t => by
    rcases le_or_gt (t : ℝ≥0∞) (X ω).life with ht | ht
    · exact hω t ht
    · rw [hg.2.2.2.1 t ht.le]
      exact hω _ (by rw [ENNReal.coe_toNNReal ht.ne_top])
  unfold Stage.fromTime Stage.endPoint at hu
  split_ifs at hu with h1 h2
  · exact key _ (OnePoint.coe_injective hu)
  · simp [pole, realPt, pt] at hu
  · exact key _ (OnePoint.coe_injective hu)

/-- The two marks of the critical word. -/
abbrev iL (K : ℝ) : Fin (cw K).left.length := ⟨0, Nat.one_pos⟩
abbrev iR (K : ℝ) : Fin (cw K).right.length := ⟨0, Nat.one_pos⟩

/-- Positions, paths and real points: the point is strictly between the marks and visited. -/
def seen (K : ℝ) : Set ((St (cw K).left.length (cw K).right.length × Curve) × ℝ) :=
  {q | q.2 ∈ Ioo (q.1.1.1 (iL K)) (q.1.1.2 (iR K)) ∧ realPt q.2 ∈ q.1.2.trace}

theorem measurableSet_seen (K : ℝ) : MeasurableSet (seen K) := by
  have h1 : Measurable fun q : (St (cw K).left.length (cw K).right.length × Curve) × ℝ =>
      q.1.1.1 (iL K) := (measurable_pi_apply _).comp measurable_fst.fst.fst
  have h2 : Measurable fun q : (St (cw K).left.length (cw K).right.length × Curve) × ℝ =>
      q.1.1.2 (iR K) := (measurable_pi_apply _).comp measurable_fst.fst.snd
  have h3 : Measurable fun q : (St (cw K).left.length (cw K).right.length × Curve) × ℝ =>
      (q.2, q.1.2) := measurable_snd.prodMk measurable_fst.snd
  exact ((measurableSet_lt h1 measurable_snd).inter (measurableSet_lt measurable_snd h2)).inter
    (h3 (N15_3.measurableSet_mem_trace (g := realPt) N61_1.continuous_realPt.measurable))

/-- Positions and paths which visit a set of positive length strictly between the marks. -/
def bad (K : ℝ) : Set (St (cw K).left.length (cw K).right.length × Curve) :=
  {p | volume (Prod.mk p ⁻¹' seen K) ≠ 0}

theorem measurableSet_bad (K : ℝ) : MeasurableSet (bad K) :=
  (measurable_measure_prodMk_left (measurableSet_seen K) (measurableSet_singleton 0)).compl

theorem ordered_wd' {w : Word} {s : St w.left.length w.right.length} (hs : s ∈ GoodStart) :
    (wd w s).ordered := ordered_wd hs

/-- **The restarted chord visits almost no point strictly between the marks.** -/
theorem section_null {K : ℝ} (hK : narrow K) {s : St (cw K).left.length (cw K).right.length}
    (hs : s ∈ GoodStart) : chordal K (wd (cw K) s) (Prod.mk s ⁻¹' bad K) = 0 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : crit K < 0 := by unfold crit; linarith [hK.2]
  have hw := ordered_wd' hs
  have : IsProbabilityMeasure (chordal K (wd (cw K) s)) :=
    StageLaw.isProbabilityMeasure_chordal hK0 hw
  have hm : MeasurableSet {q : Curve × ℝ | ¬ ((s, q.1), q.2) ∈ seen K} :=
    (((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      (measurableSet_seen K)).compl
  have hx : ∀ᵐ x : ℝ, ∀ᵐ c ∂chordal K (wd (cw K) s), ¬ ((s, c), x) ∈ seen K := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx0
    by_cases hI : x ∈ Ioo (s.1 (iL K)) (s.2 (iR K))
    · have hx0 : x ≠ 0 := hx0
      have hvis : ∀ᵐ c ∂chordal K (wd (cw K) s), realPt x ∉ c.trace := by
        rcases lt_or_gt_of_ne hx0 with h | h
        · refine novisit_free hK0 hc hw (s := .left) (by show 0 < (-1 : ℝ) * x; linarith) ?_
          rintro y ⟨b, hy⟩
          obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (show (y, b) ∈ List.ofFn _ from hy)
          have hi' : i = iL K := Subsingleton.elim (α := Fin 1) _ _
          have e : y = s.1 (iL K) := by rw [← hi']; exact (congrArg Prod.fst hi).symm
          rw [abs_of_neg h, e, abs_of_neg (hI.1.trans h)]
          linarith [hI.1]
        · refine novisit_free hK0 hc hw (s := .right) (by show 0 < (1 : ℝ) * x; linarith) ?_
          rintro y ⟨b, hy⟩
          obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (show (y, b) ∈ List.ofFn _ from hy)
          have hi' : i = iR K := Subsingleton.elim (α := Fin 1) _ _
          have e : y = s.2 (iR K) := by rw [← hi']; exact (congrArg Prod.fst hi).symm
          rw [abs_of_pos h, e, abs_of_pos (h.trans hI.2)]
          exact hI.2
      filter_upwards [hvis] with c h1 h2 using h1 h2.2
    · exact ae_of_all _ fun c h => hI h.1
  have h := (Measure.ae_ae_comm (μ := chordal K (wd (cw K) s)) (ν := (volume : Measure ℝ))
    (p := fun c x => ¬ ((s, c), x) ∈ seen K) hm).2 hx
  refine measure_mono_null (fun c (hcb : (s, c) ∈ bad K) => ?_) (ae_iff.1 h)
  exact fun hc' => hcb (measure_eq_zero_iff_ae_notMem.2 hc')

theorem sum_neg (K : ℝ) (hK : narrow K) : -2 < ∑ i, min ((cw K).ρL i) 0 := by
  show -2 < ∑ i : Fin 1, min ((cw K).ρL i) 0
  rw [Fin.sum_univ_one]
  show -2 < min (crit K) 0
  exact lt_min (by unfold crit; linarith [hK.1]) (by norm_num)

theorem sum_neg' (K : ℝ) (hK : narrow K) : -2 < ∑ i, min ((cw K).ρR i) 0 := sum_neg K hK

theorem ordered_cw (K : ℝ) : (cw K).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · exact (congrArg (cw K).xL (Subsingleton.elim (α := Fin 1) i j)).ge
  · rw [show i = iL K from Subsingleton.elim (α := Fin 1) _ _]; exact le_rfl
  · exact (congrArg (cw K).xR (Subsingleton.elim (α := Fin 1) i j)).le
  · rw [show i = iR K from Subsingleton.elim (α := Fin 1) _ _]; exact le_rfl

/-- The marks start at zero. -/
theorem ae_marks_zero {K : ℝ} (hK : 0 < K) :
    ∀ᵐ a ∂stageLaw K (cw K), a.V .left 0 0 = 0 ∧ a.V .right 0 0 = 0 := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, -⟩, -, hlaw⟩ : IsStageLaw K (cw K) (stageLaw K (cw K)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK (ordered_cw K))
  have hm (s : Side) : Measurable fun a : Stage => a.V s 0 0 :=
    (N2_3.measurable_drive_V_at s 0 0).comp N2_3.measurable_toDrive
  have hs (s : Side) : MeasurableSet {a : Stage | a.V s 0 0 = 0} :=
    hm s (measurableSet_singleton 0)
  have h : ∀ᵐ ω ∂e.law, (X ω).V .left 0 0 = 0 ∧ (X ω).V .right 0 0 = 0 := by
    filter_upwards [hEv.2.2.2.2.2] with ω hp
    exact ⟨hp.2.1 (iL K), hp.2.2.1 (iR K)⟩
  have hl : ∀ᵐ a ∂e.law.map X, a.V .left 0 0 = 0 :=
    (ae_map_iff hXm.aemeasurable (hs .left)).2 (h.mono fun _ h => h.1)
  have hr : ∀ᵐ a ∂e.law.map X, a.V .right 0 0 = 0 :=
    (ae_map_iff hXm.aemeasurable (hs .right)).2 (h.mono fun _ h => h.2)
  rw [← hlaw]
  exact hl.and hr

theorem reword_eq (a : Stage) (w : Word) (t : ℝ≥0) : a.reword w t = wd w (stSt w t a) := rfl

/-- **The step `FreshMiss`.** -/
theorem freshMiss : FreshMiss := by
  intro K hK
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := ordered_cw K
  refine ae_all_iff.2 fun q => ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ q) with rfl | hq
  · filter_upwards [ae_marks_zero hK0] with a ha
    refine ae_of_all _ fun x hx => ?_
    exfalso
    have h1 := hx.1.trans hx.2
    simp only [NNRat.cast_zero, ha.1, ha.2] at h1
    exact lt_irrefl _ h1
  have ht : 0 < (q : ℝ≥0) := by exact_mod_cast hq
  filter_upwards [N15_3.restart_null hK0 hw ht (measurableSet_bad K), N6_3.ae_rker hK0 hw ht,
    N6_3.ae_goodStart hK0 hw ht, StrongMarkov.ae_goodSt hK0 hw (sum_neg K hK) (sum_neg' K hK)]
    with a h1 h2 h3 hg
  obtain ⟨hgen, hl, hcont, hW0⟩ := hg
  have hlt : ((q : ℝ≥0) : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have h0 := section_null hK (h3 hlt)
  rw [← reword_eq, h2 hlt] at h0
  have h4 := h1 hlt h0
  have h5 : volume (Prod.mk (stSt (cw K) q a, rpath (cw K) q a) ⁻¹' seen K) = 0 := by
    by_contra h
    exact h4 h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with x hx hI u hu he
  refine hx ⟨hI, ?_⟩
  have hmem := N15_3.mem_rpath_trace (w := cw K) (t := (q : ℝ≥0)) hcont.1 hcont.2 hW0 hgen hl
    ⟨u, hu⟩
  show pt (x : ℂ) ∈ _
  rw [← he]
  exact hmem

end IGBlueprint.Lib.N18_1Fin
