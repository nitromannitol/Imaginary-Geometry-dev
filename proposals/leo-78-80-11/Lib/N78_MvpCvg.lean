import IGBlueprint.Lib.N78_KmeEnd
import IGBlueprint.Lib.N78_KmcFin
import IGBlueprint.Lib.N78_MstStp
import IGBlueprint.Lib.N78_MvpSit

/-!
# Node 78.1, `PathSidesStep`: `flowMean` of the stopped line is a limit of the means of its stage

`Cvg`: along the times `approach`, which tend to the closing time, the means of the stage of the line tend to `flowMean`. `cvg_of`: this holds for each line
of a coupling, stopped or not. `cvg_ae`: it holds for almost every field; the exceptional set is the projection of a Borel set. `env_of`: it gives `Env`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N18_1Fin (toClose MeanConv)
open IGBlueprint.Lib.N4_5ClosingMean (closing approach approach_lt approach_tendsto)
open IGBlueprint.Lib.N4_5MeanObserve (meanStep meanStep_eq closeObs_eq stageMeanObs_eq measurable_meanStep)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Kmv

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- The means of the stage of `c` tend to `flowMean` along the times `approach`. -/
def Cvg (k : ℝ) (w : Word) (c : Curve) : Prop := 0 < (stageOf w c).life → ∀ z ∈ offTr c,
  Tendsto (fun n => meanStep k w n (z, stageOf w c)) atTop (𝓝 (flowMean k w c z))

theorem step_eq (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ offTr a.path) (n : ℕ) :
    meanStep k w n (z, a) = N4_5W.stageMean k w a (approach (closing a z) n) z := by
  have hlt := approach_lt (closing_pos' hF hl hz.1) n
  have hl' := hlt.trans_le (min_le_left _ _)
  have hm := N4_5MeanObserveCorrect.mark_order hF.trans hl'
  rw [meanStep_eq, closeObs_eq hF.frozen.1 hz.1]
  exact stageMeanObs_eq hF.frozen.1 hl' ⟨hz.1, fun h => Set.disjoint_left.1
    (N4_5CompactMeanLimit.disjoint_hull hF.gen isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z) hlt) (mem_singleton z) h⟩ hm.1 hm.2

theorem cvg_stage (hF : Facts w a) (hl : 0 < a.life) (he : stageOf w a.path = a)
    (h : ∀ z ∈ offTr a.path, Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 (flowMean k w a.path z))) : Cvg k w a.path := by
  intro _ z hz
  rw [he]
  simp only [step_eq hF hl hz]
  exact (h z hz).comp (approach_tendsto (closing_pos' hF hl hz.1))

/-- The means of a stopped stage tend to `flowMean` of the stopped path. -/
theorem stop_lim (hF : Facts w a) (h : IsRunOf w a.path a) (hM : MeanConv k w a) (hT : (T : ℝ≥0∞) < a.life) (h0 : 0 < T) {z : ℂ}
    (hz : z ∈ offTr (RootData.stopped a T).path) : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w (RootData.stopped a T) s z) (toClose (RootData.stopped a T) z)
      (𝓝 (flowMean k w (RootData.stopped a T).path z)) := by
  have hz' := (trace_stop hF hT).subset hz
  by_cases hzK : z ∈ QuantumZipper.fwdHull (drv a) T
  · have hle : QuantumZipper.swallowTime (drv a) z ≤ T := by
      have h := hzK.2
      rwa [ENNReal.ofReal_coe_nnreal] at h
    have hcl : closing (RootData.stopped a T) z = closing a z := by
      rw [closing_stop hF hz.1, min_eq_right hle]
      exact (min_eq_right (hle.trans hT.le)).symm
    have hm := conv_lim hF h (bot_le.trans_lt hT) hM (off_whole hF hT isPreconnected_singleton (singleton_subset_iff.2 hz') (mem_singleton z) hzK (mem_singleton z))
    rw [flow_same hF h hM hT hz' hzK]
    unfold toClose at hm ⊢
    rw [hcl]
    refine hm.congr' ?_
    filter_upwards [N18_1Fin.eventually_lt_close (a := a) z] with s hs
    exact (stageMean_stop a (ENNReal.coe_le_coe.1 (hs.le.trans ((min_le_right _ _).trans hle))) z).symm
  · have hlt : (T : ℝ≥0∞) < QuantumZipper.swallowTime (drv a) z := by
      by_contra h
      exact hzK ⟨hz.1, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 h⟩
    have hcl : closing (RootData.stopped a T) z = T := by rw [closing_stop hF hz.1, min_eq_left hlt.le]
    rw [flowMean_open hF h hT hz.1 hzK, ← stageMean_stop a le_rfl z]
    unfold toClose
    rw [hcl]
    exact open_lim hF hT h0 hz.1 hzK

/-- **Each line of a coupling**, stopped at a closed set or not. -/
theorem cvg_of (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hM : MeanConv k w a) {C : Set Sph} (hC : IsClosed C) : Cvg k w (a.path.through C) := by
  rcases visit_cases' hF hC with ⟨T, hT, -, -, he⟩ | ⟨-, he⟩ <;> rw [he]
  · rcases (bot_le : 0 ≤ T).eq_or_lt with h0 | h0
    · intro hl'
      rw [stageOf_stop hF hT] at hl'
      exact absurd (show (0 : ℝ≥0∞) < (T : ℝ≥0∞) from hl') (by rw [← h0]; simp)
    · exact cvg_stage (stop_facts hF hT) (ENNReal.coe_pos.2 h0) (stageOf_stop hF hT) fun z hz => stop_lim hF h hM hT h0 hz
  · exact cvg_stage hF hl (stageOf_path (regular_of_facts hF hl) hF) fun z hz => conv_lim hF h hl hM hz

/-- **`Env` from `Cvg`.** -/
theorem env_of (hF : Facts w a) (hR : Reg w a) (ho : w.ordered) (hl : 0 < a.life) (he : stageOf w a.path = a) (h : Cvg k w a.path) : Env k w a (flowMean k w a.path) := by
  refine ⟨hF, hR, ho, hl, fun z hz => ⟨map (approach (closing a z)) atTop, inferInstance, approach_tendsto (closing_pos' hF hl hz.1), ?_⟩⟩
  have h1 := h (by rw [he]; exact hl) z hz
  rw [he] at h1
  simp only [step_eq hF hl hz] at h1
  exact tendsto_map'_iff.2 h1

/-- The law of the stopped line, from a coupling and from the field. -/
theorem stop_law {q : ℝ} (hq : flowing q) (hw : w.ready) {C : Set Sph} (hC : IsClosed C) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage}
    {h : Ω → HField} (hXh : Measurable fun ω => (X ω, h ω)) (hlaw : P.map (fun ω => (X ω, h ω)) = coupled q w) :
    AEMeasurable (fun ω => (X ω).path.through C) P ∧
      (w.field q).map (fun h => (graphPath q w h).through C) = P.map fun ω => (X ω).path.through C := by
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  have hthr : Measurable fun x : Curve × HField => x.1.through C := (N37_3.measurable_through hC).comp measurable_fst
  have h1 := N37_3.aemeasurable_pathPair hq.1 hw.1
  have h1' := h1
  rw [← hlaw] at h1
  refine ⟨(hthr.comp_aemeasurable h1).comp_measurable hXh, ?_⟩
  have h2 : (paired q w).map (fun x => x.1.through C) = (w.field q).map fun h => (graphPath q w h).through C := by
    rw [N78_Mst.paired_eq hq.1 hw.1 hG]
    exact Measure.map_map hthr (hG.1.prodMk measurable_id)
  rw [← h2]
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable h1', ← hlaw,
    AEMeasurable.map_map_of_aemeasurable (hthr.comp_aemeasurable h1) hXh.aemeasurable]
  rfl

/-- The exceptional pairs. -/
def Bad (q : ℝ) (w : Word) : Set (Curve × ℂ) := {p | p.2 ∈ (offTr p.1 : Set ℂ)} ∩ ({p | 0 < (stageOf w p.1).life} ∩
  {p | Tendsto (fun n => meanStep q w n (p.2, stageOf w p.1)) atTop (𝓝 (flowMean q w p.1 p.2))}ᶜ)

theorem measurable_bad {q : ℝ} (hq : flowing q) (w : Word) : MeasurableSet (Bad q w) := by
  have hs : Measurable fun p : Curve × ℂ => stageOf w p.1 := (measurable_stageOf w).comp measurable_fst
  have h1 : MeasurableSet {p : Curve × ℂ | 0 < (stageOf w p.1).life} := measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp hs)
  have h2 : ∀ n, Measurable fun p : Curve × ℂ => meanStep q w n (p.2, stageOf w p.1) := fun n => (measurable_meanStep q w n).comp (measurable_snd.prodMk hs)
  have h3 : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 := (N78_Kme.flowMeas q hq.1 hq.2).comp (measurable_const.prodMk measurable_id)
  exact measurable_off.inter (h1.inter (measurableSet_tendsto_fun h2 h3).compl)

theorem cvg_iff {q : ℝ} (c : Curve) : Cvg q w c ↔ ¬∃ z, (c, z) ∈ Bad q w := by
  constructor
  · rintro h ⟨z, hz, h0, h'⟩; exact h' (h h0 z hz)
  · exact fun h h0 z hz => by_contra fun h' => h ⟨z, hz, h0, h'⟩

/-- `Cvg` for almost every line, from the space of a coupling. -/
theorem cvg_law {q : ℝ} (hq : flowing q) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Curve} (hZ : AEMeasurable Z P)
    (h : ∀ᵐ ω ∂P, Cvg q w (Z ω)) : ∀ᵐ c ∂P.map Z, Cvg q w c := by
  have hn := proj_null (P.map Z) (measurable_bad hq w)
  rw [ae_iff] at h ⊢
  have e : {c | ¬Cvg q w c} = {c | ∃ z, (c, z) ∈ Bad q w} := by
    ext c; show ¬Cvg q w c ↔ _; rw [cvg_iff, not_not]; rfl
  rw [e, Measure.map_apply₀ hZ hn]
  refine measure_mono_null (fun ω hω => ?_) h
  show ¬Cvg q w (Z ω)
  rw [cvg_iff, not_not]
  exact hω

/-- **`Cvg` for almost every field.** -/
theorem cvg_ae {q : ℝ} (hq : flowing q) (hw : w.ready) {C : Set Sph} (hC : IsClosed C) : ∀ᵐ h ∂w.field q, Cvg q w ((graphPath q w h).through C) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hS⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec (n2_3.1 q hq.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hS.1
  have hF : ∀ᵐ ω ∂e.law, Facts w (X ω) := (ae_facts ⟨hq.1, hq.2.le⟩ hw hS hXm hfg).mono fun _ h => h.1
  have hM := N78_Kmc.mean_conv hq.1 hw hS hF
  obtain ⟨R, -, hRae⟩ := N2_2.announced_of_coupling hq.1 hw hS (N2_2.recordedDrive_of_coupling hS)
  have hl : ∀ᵐ ω ∂e.law, 0 < (X ω).life := by
    filter_upwards [hRae] with ω ⟨_, hl, _⟩ using bot_le.trans_lt (hl 0).1
  have hω : ∀ᵐ ω ∂e.law, Cvg q w ((X ω).path.through C) := by
    filter_upwards [hF, hS.2.1.1.2.2.2.2, hM, hl] with ω a b c d using cvg_of a (run_of a b) d c hC
  obtain ⟨hZ, e1⟩ := stop_law hq hw hC (hXm.prodMk hS.2.1.2.1) hlaw
  have h3 := cvg_law hq hZ hω
  rw [← e1] at h3
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  exact ae_of_ae_map ((N37_3.measurable_through hC).comp hG.1).aemeasurable h3

end IGBlueprint.Lib.N78_Mvp
