import IGBlueprint.Lib.N9_3FinWalks
import IGBlueprint.Lib.N10_7FinRet

/-!
# Node 10.7: one piece of a pass at a time

`piece_le`: a measurable event for the piece launched at the cursor `m`, given the state of the cursor and
an earlier observation, has at most the probability that it has for a chord with the word of the cursor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (St st chain_of_fresh given_lint fill_bk emb_congr bk)
open IGBlueprint.Lib.N9_3Fin (sampled_path lint_ind)
open IGBlueprint.Lib.PathMeasurable (raw path_eq_raw measurable_path' measurableSet_good good_of_generated)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The path of the piece launched at the cursor `m`. -/
def pth (p : Pass) (m : ℕ) : Curve := (sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path

/-- The piece launched at the cursor `m` is a stage. -/
def Act (p : Pass) (m : ℕ) : Prop := (p.cursor m).done = false ∧ (p.cursor m).w.ready

variable {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **One piece of a pass.** -/
theorem piece_le {k : ℝ} (hk : ordinary k) {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
    {prior : Ω → X₀} {F : Ω → Pass} (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k)
    (hFs : ∀ ω, (F ω).side = s) {e : X₀ → Z} (he : Measurable e) {U : Set ((Z × St) × Curve)}
    (hU : MeasurableSet U) {ε : ℝ≥0∞} (m : ℕ)
    (hae : ∀ᵐ ω ∂P, Regular (F ω) ∧ (Act (F ω) m →
      chordal k ((F ω).cursor m).w {c | ((e (prior ω), st ((F ω).cursor m)), c) ∈ U} ≤ ε)) :
    P {ω | Act (F ω) m ∧ ((e (prior ω), st ((F ω).cursor m)), pth (F ω) m) ∈ U} ≤ ε := by
  have hS := N42_1Fin.sampler
  have hchain := chain_of_fresh hk hS hF hFk hFs he
  have hg := hchain.gv m
  set V : Set ((Z × St) × HField) := {z | z.1.2.2.1.ready ∧
    sampleStage (k, z.1.2.2.1, z.2) ∈ PathMeasurable.good ∧
    (z.1, Curve.ofRaw (raw (sampleStage (k, z.1.2.2.1, z.2)))) ∈ U} with hV
  have hw : Measurable fun z : (Z × St) × HField => z.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hsam : Measurable fun z : (Z × St) × HField => sampleStage (k, z.1.2.2.1, z.2) :=
    hS.1.comp (measurable_const.prodMk (hw.prodMk measurable_snd))
  have hVm : MeasurableSet V :=
    (N42_1Fin.measurableSet_ready hw).inter ((hsam measurableSet_good).inter
      ((measurable_fst.prodMk (measurable_path'.comp hsam)) hU))
  set D : Set Ω := {ω | ¬ ((F ω).cursor m).done = true} with hD
  have hDm : NullMeasurableSet D P := (hchain.dm m).compl
  have hΛ : AEMeasurable (fun ω => V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
      ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h)) (P.restrict D) :=
    (measurable_one.indicator hVm).comp_aemeasurable (hg.1.prodMk hg.2.1)
  have h2 := (given_lint hg hΛ).2.2
  have h3 : P {ω | ω ∈ D ∧ ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ V} =
      ∫⁻ ω, V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∂P.restrict D := by
    have hnull : NullMeasurableSet {ω | ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ V}
        (P.restrict D) := (hg.1.prodMk hg.2.1).nullMeasurableSet_preimage hVm
    have h4 : ∫⁻ ω, V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∂P.restrict D =
        (P.restrict D) {ω | ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ V} :=
      lintegral_indicator_one₀ hnull
    rw [h4, Measure.restrict_apply₀' hDm]
    congr 1
    ext ω
    exact and_comm
  refine le_trans (measure_mono_ae ?_) (le_trans (le_of_eq h3) ?_)
  · filter_upwards [hae] with ω ⟨hR, _⟩ ⟨⟨hd, hr⟩, hu⟩
    have hfit := hR m hd (by exact hr)
    rw [hFk] at hfit
    have hgood := good_of_generated hfit.gen
    refine ⟨by rw [hD]; exact Bool.eq_false_iff.1 hd, hr, hgood, ?_⟩
    have hp : pth (F ω) m = Curve.ofRaw (raw (sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h))) := by
      unfold pth
      rw [hFk]
      exact path_eq_raw hgood
    exact hp ▸ hu
  · rw [← h2]
    have h5 : ∀ᵐ ω ∂P.restrict D, ∫⁻ y, V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) ≤ ε := by
      rw [ae_restrict_iff'₀ hDm]
      filter_upwards [hae] with ω ⟨_, a5⟩ hd
      have hd' : ((F ω).cursor m).done = false := Bool.eq_false_iff.2 hd
      have hmk : Measurable fun y : HField => ((e (prior ω), st ((F ω).cursor m)), y) :=
        measurable_prodMk_left
      rw [show ∫⁻ y, V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
          ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) =
          ((F ω).cursor m).w.field k {y | ((e (prior ω), st ((F ω).cursor m)), y) ∈ V} from
        lint_ind hmk hVm]
      by_cases hz : ((F ω).cursor m).w.ready
      · refine le_trans (measure_mono ?_) ((sampled_path hk hz
          (H := {c | ((e (prior ω), st ((F ω).cursor m)), c) ∈ U})
          (measurable_prodMk_left hU)).trans (a5 ⟨hd', hz⟩))
        rintro y ⟨-, h6, h7⟩
        exact ⟨h6, h7⟩
      · rw [show {y | ((e (prior ω), st ((F ω).cursor m)), y) ∈ V} = ∅ from
          eq_empty_of_forall_notMem fun y hy => hz hy.1, measure_empty]
        exact bot_le
    calc ∫⁻ ω, ∫⁻ y, V.indicator (1 : (Z × St) × HField → ℝ≥0∞)
          ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) ∂P.restrict D
        ≤ ∫⁻ _, ε ∂P.restrict D := lintegral_mono_ae h5
      _ = ε * P D := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ε * 1 := mul_le_mul_right prob_le_one _
      _ = ε := mul_one _

end IGBlueprint.Lib.N10_7Fin
