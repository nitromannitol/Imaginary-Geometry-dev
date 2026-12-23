import IGBlueprint.Lib.N47_2FinWalSid
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N16_1FinDrv
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 47.2, universally measurable sets of curves: the paths and the arcs

`um_nice`: the paths of complete generated stages are an analytic set. `um_rough`: having no simple piece is coanalytic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N16_1Fin
open InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The paths of the stages -/

theorem ctrace_nice {a : Stage} (h : Nice a) : StageLaw.ctrace a.toDrive = a.η := by
  rw [← N61_1.ctrace_killed ⟨[], []⟩ h.1 h.2.2.1 h.2.2.2]
  unfold StageLaw.ctrace
  have hW : (a.toDrive.killed ⟨[], []⟩).W = a.W := by
    funext t
    show (if (t : ℝ≥0∞) < a.life then a.W t else 0) = a.W t
    rw [h.2.1]
    simp
  rw [hW]
  rfl

/-- The codes of the complete stages. -/
def nCode : Set N2_3.StageCode :=
  {c | c.1 = ⊤ ∧ (N2_3.decodeDrive c).W 0 = 0 ∧
    IsGeneratingTrace (fun t => (N2_3.decodeDrive c).W t - (N2_3.decodeDrive c).W 0) c.1 (N2_3.decode c).η ∧
    (∀ q : ℚ, 0 ≤ ((N2_3.decode c).η (q : ℝ).toNNReal).im) ∧ N2_3.decode c ∈ PathMeasurable.good}

theorem measurableSet_nCode : MeasurableSet nCode := by
  have hW : ∀ t, Measurable fun c : N2_3.StageCode => (N2_3.decodeDrive c).W t := fun t =>
    (measurable_pi_apply t).comp N2_3.measurable_decodeDrive_W
  have hη : ∀ t, Measurable fun c : N2_3.StageCode => (N2_3.decode c).η t := fun t =>
    (PathMeasurable.measurable_eta_at t).comp N2_3.measurable_decode
  have h1 : MeasurableSet {c : N2_3.StageCode | c.1 = ⊤} := measurable_fst (measurableSet_singleton _)
  have h2 : MeasurableSet {c : N2_3.StageCode | (N2_3.decodeDrive c).W 0 = 0} := hW 0 (measurableSet_singleton _)
  have h3 : MeasurableSet {c : N2_3.StageCode |
      IsGeneratingTrace (fun t => (N2_3.decodeDrive c).W t - (N2_3.decodeDrive c).W 0) c.1 (N2_3.decode c).η} :=
    Restart.RetLeaf.measurableSet_isGeneratingTrace (w := fun t c => (N2_3.decodeDrive c).W t - (N2_3.decodeDrive c).W 0)
      (fun t => (hW t).sub (hW 0)) (fun c => (N2_3.continuous_regC _).sub continuous_const) (fun c => sub_self _)
      measurable_fst hη fun c => StageLaw.continuous_creg _
  have h4 : MeasurableSet {c : N2_3.StageCode | ∀ q : ℚ, 0 ≤ ((N2_3.decode c).η (q : ℝ).toNNReal).im} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_le measurable_const (Complex.measurable_im.comp (hη _))
  exact h1.inter (h2.inter (h3.inter (h4.inter (N2_3.measurable_decode PathMeasurable.measurableSet_good))))

theorem nice_of_code {c : N2_3.StageCode} (h : c ∈ nCode) : Nice (N2_3.decode c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hη : Continuous (N2_3.decode c).η := StageLaw.continuous_creg _
  refine ⟨⟨?_, fun t _ => StrongMarkov.im_nonneg_of_rat hη h4 t, fun t ht => ?_, fun _ => ?_⟩, h1, N2_3.continuous_regC _, h2⟩
  · rw [h2] at h3
    simp only [sub_zero] at h3
    exact h3
  · rw [show (N2_3.decode c).life = ⊤ from h1] at ht
    exact absurd ht (by simp)
  · have h6 := PathMeasurable.tendsto_of_good h5
    have hp : (N2_3.decode c).endPoint = pole := by
      show (if (N2_3.decode c).life = ⊤ then _ else _) = _
      rw [show (N2_3.decode c).life = ⊤ from h1]; simp
    rw [hp] at h6
    exact h6

theorem nice_eq : {T : Curve | ∃ a, Nice a ∧ a.path = T} =
    (fun c => Curve.ofRaw (PathMeasurable.raw (N2_3.decode c))) '' nCode := by
  ext T
  constructor
  · rintro ⟨a, ha, rfl⟩
    let a' : Stage := ⟨⟨a.W, fun _ _ _ => 0, a.life⟩, a.η⟩
    have ha' : Nice a' := ha
    have hG : N2_3.Good a' := ⟨⟨ha.2.2.1, fun _ _ => continuous_const⟩, ha.cont, fun n k => by rw [ctrace_nice ha']⟩
    have hd := N2_3.decode_code hG
    have h7 := PathMeasurable.good_of_generated ha'.1
    refine ⟨N2_3.code a', ⟨ha.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show (N2_3.decode (N2_3.code a')).W 0 = 0
      rw [hd]; exact ha.2.2.2
    · show IsGeneratingTrace (fun t => (N2_3.decode (N2_3.code a')).W t - (N2_3.decode (N2_3.code a')).W 0) a'.life _
      rw [hd]
      show IsGeneratingTrace (fun t => a.W t - a.W 0) a.life a.η
      rw [ha.2.2.2]
      simp only [sub_zero]
      exact ha.1.1
    · intro q
      rw [hd]
      exact ha.1.2.1 _ (by rw [ha.2.1]; exact le_top)
    · rw [hd]; exact h7
    · show Curve.ofRaw (PathMeasurable.raw (N2_3.decode (N2_3.code a'))) = a.path
      rw [hd, ← PathMeasurable.path_eq_raw h7]
      rfl
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, nice_of_code hc, PathMeasurable.path_eq_raw hc.2.2.2.2⟩

/-- **The paths of the complete generated stages are universally measurable.** -/
theorem um_nice : UM {T : Curve | ∃ a, Nice a ∧ a.path = T} := by
  intro μ _
  have := N2_3.standardBorelSpace_stageCode
  rw [nice_eq]
  exact nullMeasurableSet_image_of_measurable (PathMeasurable.measurable_path'.comp N2_3.measurable_decode)
    measurableSet_nCode μ

/-! ### Arcs -/

theorem measurableSet_sub : MeasurableSet {z : Curve × Curve | z.1.trace ⊆ z.2.trace} := by
  have h := N10_9Fin.measurableSet_over (O := univ) (F := ∅) isOpen_univ isClosed_empty
  simpa only [inter_univ, union_empty] using h

theorem rough_iff (T : Curve) : NoSimplePiece T ↔ ∀ p : ℚ × ℚ, 0 ≤ (p.1 : ℝ) → (p.1 : ℝ) < p.2 → (p.2 : ℝ) < 1 →
    ∀ d : Curve, d.Simple → ¬ (T.part p.1 p.2).trace ⊆ d.trace := by
  constructor
  · exact fun h p h1 h2 h3 => h p.1 p.2 h1 h2 h3
  · intro h u v hu huv hv d hd hsub
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
    refine h (q, r) (hu.trans hq1.le) (by exact_mod_cast hr1) (hr2.trans hv) d hd (Subset.trans ?_ hsub)
    rw [N15_1.trace_part T (hu.trans hq1.le) hr1.le (hr2.trans hv).le, N15_1.trace_part T hu huv.le hv.le]
    exact image_mono (Icc_subset_Icc hq1.le hr2.le)

theorem um_rough : UM {T : Curve | NoSimplePiece T} := by
  have e : {T : Curve | NoSimplePiece T} = ⋂ p : ℚ × ℚ, {T | ∀ d : Curve, (T, d) ∈ {z : Curve × Curve | 0 ≤ (p.1 : ℝ) →
      (p.1 : ℝ) < p.2 → (p.2 : ℝ) < 1 → z.2.Simple → ¬ (z.1.part p.1 p.2).trace ⊆ z.2.trace}} := by
    ext T
    rw [mem_iInter]
    exact (rough_iff T).trans ⟨fun h p d h1 h2 h3 hd => h p h1 h2 h3 d hd, fun h p h1 h2 h3 d hd => h p d h1 h2 h3 hd⟩
  rw [e]
  refine UM.iInter fun p => UM.all ?_
  refine measurableSet_setOfPred.2 (measurable_const.imp (measurable_const.imp (measurable_const.imp (Measurable.imp ?_ (Measurable.not ?_)))))
  · exact measurableSet_setOfPred.1 (N4_5I.measurableSet_simple.preimage measurable_snd)
  · exact measurableSet_setOfPred.1 (measurableSet_sub.preimage (((N17_2Step.measurable_part measurable_const measurable_const).comp
      measurable_fst).prodMk measurable_snd))

end IGBlueprint.Lib.N47_2Fin.Wal
