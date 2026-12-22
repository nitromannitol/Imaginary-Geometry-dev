import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_FreshFrame
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N24_2_HistRecord

/-! The stopped branch history at a later time is glued measurably from the history at an
earlier time and the stopped history of the continuation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

def tailHist (s t : ℝ≥0) (z : RadialCode) :=
  stopRadialCode t (encodeRadial ((decodeRadial z).rest s))

private theorem stopAngleCode_enc (t : ℝ≥0) {f : Angle} (hf : Continuous f) :
    stopAngleCode t (enc f) = enc (fun u => f (min t u)) := by
  unfold stopAngleCode
  rw [decodeAngle_enc hf]

private theorem decode_stop (n : ℝ≥0) (c : RadialCode) (hc : (decodeRadial c).life = ⊤) :
    (decodeRadial (stopRadialCode n c)).W = (fun u => (decodeRadial c).W (min n u)) ∧
      (∀ i, (decodeRadial (stopRadialCode n c)).V i =
        fun u => (decodeRadial c).V i (min n u)) ∧
      (decodeRadial (stopRadialCode n c)).life = ⊤ := by
  have hcont := decodeRadial_continuous c
  have hmin : Continuous fun u : ℝ≥0 => min n u := continuous_const.min continuous_id
  refine ⟨decodeAngle_enc (hcont.1.comp hmin),
    fun i => decodeAngle_enc ((hcont.2 i).comp hmin), ?_⟩
  have h : c.2.2 = ⊤ := hc
  change (if c.2.2 ≤ (n : ℝ≥0∞) then c.2.2 else ⊤) = ⊤
  rw [h, if_neg (by simp)]

private theorem tail_eq (s t : ℝ≥0) (c : RadialCode) (hc : (decodeRadial c).life = ⊤) :
    tailHist s t c = (enc (fun u => (decodeRadial c).W (s + min t u)),
      (fun i => enc (fun u => (decodeRadial c).V i (s + min t u)), ⊤)) := by
  have hcont := decodeRadial_continuous c
  have hadd : Continuous fun u : ℝ≥0 => s + u := continuous_const.add continuous_id
  have hl : (decodeRadial c).life - (s : ℝ≥0∞) = ⊤ := by rw [hc, ENNReal.top_sub_coe]
  unfold tailHist stopRadialCode encodeRadial
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact stopAngleCode_enc t (hcont.1.comp hadd)
  · funext i
    exact stopAngleCode_enc t ((hcont.2 i).comp hadd)
  · change (if (decodeRadial c).life - (s : ℝ≥0∞) ≤ (t : ℝ≥0∞)
      then (decodeRadial c).life - (s : ℝ≥0∞) else ⊤) = ⊤
    rw [hl, if_neg (by simp)]

private def glueCode (s : ℝ≥0) (c d : RadialCode) : RadialCode :=
  (enc (fun u => if u ≤ s then (decodeRadial c).W u else (decodeRadial d).W (u - s)),
    (fun i => enc (fun u => if u ≤ s then (decodeRadial c).V i u else (decodeRadial d).V i (u - s)),
      ⊤))

private theorem measurable_glueCode (s : ℝ≥0) :
    Measurable (Function.uncurry (glueCode s)) := by
  have hW (u : ℝ≥0) : Measurable fun c : RadialCode => (decodeRadial c).W u :=
    measurable_decodeRadial_W.comp (measurable_id.prodMk measurable_const)
  have hV (i : ℕ) (u : ℝ≥0) : Measurable fun c : RadialCode => (decodeRadial c).V i u :=
    (measurable_decodeRadial_V i).comp (measurable_id.prodMk measurable_const)
  have h1 : Measurable fun p : RadialCode × RadialCode => fun u : ℝ≥0 =>
      if u ≤ s then (decodeRadial p.1).W u else (decodeRadial p.2).W (u - s) :=
    Measurable.of_eval fun u => by
      by_cases hu : u ≤ s
      · simp only [if_pos hu]
        exact (hW u).comp measurable_fst
      · simp only [if_neg hu]
        exact (hW (u - s)).comp measurable_snd
  have h2 (i : ℕ) : Measurable fun p : RadialCode × RadialCode => fun u : ℝ≥0 =>
      if u ≤ s then (decodeRadial p.1).V i u else (decodeRadial p.2).V i (u - s) :=
    Measurable.of_eval fun u => by
      by_cases hu : u ≤ s
      · simp only [if_pos hu]
        exact (hV i u).comp measurable_fst
      · simp only [if_neg hu]
        exact (hV i (u - s)).comp measurable_snd
  exact (IGBlueprint.Lib.OneStrong.measurable_enc.comp h1).prodMk
    ((Measurable.of_eval fun i => IGBlueprint.Lib.OneStrong.measurable_enc.comp (h2 i)).prodMk
      measurable_const)

theorem split_hist (s t : ℝ≥0) :
    Measurable (tailHist s t) ∧
    ∃ glue : RadialCode → RadialCode → RadialCode,
      Measurable (Function.uncurry glue) ∧
      ∀ x : Run, (decodeRadial x.1).life = ⊤ →
        tailHist s t (hist (s+t) x) = tailHist s t x.1 ∧
        glue (hist s x) (tailHist s t x.1) = hist (s+t) x ∧
        (decodeRadial (hist (s+t) x)).dom (s+t) = (decodeRadial x.1).dom (s+t) := by
  refine ⟨(measurable_stopRadialCode t).comp (measurable_encodeRadial.comp
      (measurable_restRadial_eval.comp (measurable_id.prodMk measurable_const))),
    glueCode s, measurable_glueCode s, fun x hx => ?_⟩
  have hcont := decodeRadial_continuous x.1
  obtain ⟨hW, hV, hl⟩ := decode_stop (s+t) x.1 hx
  change tailHist s t (stopRadialCode (s+t) x.1) = tailHist s t x.1 ∧
    glueCode s (stopRadialCode s x.1) (tailHist s t x.1) = stopRadialCode (s+t) x.1 ∧
    (decodeRadial (stopRadialCode (s+t) x.1)).dom (s+t) = (decodeRadial x.1).dom (s+t)
  have hmin (u : ℝ≥0) : min (s+t) (s + min t u) = s + min t u :=
    min_eq_right (add_le_add le_rfl (min_le_left t u))
  refine ⟨?_, ?_, ?_⟩
  · rw [tail_eq s t _ hl, tail_eq s t _ hx]
    simp only [hW, hV, hmin]
  · obtain ⟨hWs, hVs, _⟩ := decode_stop s x.1 hx
    have hadd : Continuous fun u : ℝ≥0 => s + min t u :=
      continuous_const.add (continuous_const.min continuous_id)
    have hTW : (decodeRadial (tailHist s t x.1)).W =
        fun u => (decodeRadial x.1).W (s + min t u) := by
      rw [tail_eq s t _ hx]
      exact decodeAngle_enc (hcont.1.comp hadd)
    have hTV (i : ℕ) : (decodeRadial (tailHist s t x.1)).V i =
        fun u => (decodeRadial x.1).V i (s + min t u) := by
      rw [tail_eq s t _ hx]
      exact decodeAngle_enc ((hcont.2 i).comp hadd)
    have key (f : ℝ≥0 → ℝ) :
        (fun u => if u ≤ s then f (min s u) else f (s + min t (u - s))) =
          fun u => f (min (s+t) u) := by
      funext u
      split_ifs with hu
      · rw [min_eq_right hu, min_eq_right (hu.trans le_self_add)]
      · rw [← min_add_add_left, add_tsub_cancel_of_le (not_le.1 hu).le]
    have hst : stopRadialCode (s+t) x.1 =
        (enc (fun u => (decodeRadial x.1).W (min (s+t) u)),
          (fun i => enc (fun u => (decodeRadial x.1).V i (min (s+t) u)), ⊤)) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact hl
    rw [hst]
    unfold glueCode
    simp only [hWs, hVs, hTW, hTV]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact congrArg enc (key (decodeRadial x.1).W)
    · funext i
      exact congrArg enc (key ((decodeRadial x.1).V i))
  · refine N27_1.DiskCongr.radialDomain_congr fun u hu => ?_
    rw [hW]
    exact congrArg (decodeRadial x.1).W (min_eq_right hu)

end IGBlueprint.Lib.N24_2
