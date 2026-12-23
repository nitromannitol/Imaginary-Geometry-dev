import IGBlueprint.Lib.N72_3FinRooMea
import IGBlueprint.Lib.N72_7FinFnrPar
import IGBlueprint.Lib.N35_2FinMarkov
import IGBlueprint.Lib.N40_2RepTiltB
import IGBlueprint.Lib.N21_2FinRec

/-!
# Node 72.7, `MarkovStep`: the landing of a level is a stop

`Cm u`: the lifted tip at the time `u` as a Borel function of the driver; on a generated path it is read from the past (`Cm_eq`). `ob s`: the distance of the lifted tip to the
real points up to the level `s`; it is read from the past at EVERY path (`obs_ob`), and almost surely it is continuous. So the first zero up to the time `n` is a stop
(`N35_2Fin.recordStop_visitStop`), and it is the landing `t` of `s` if `t < n` (`lan_stop`). `stb`: a Borel version of this stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fmk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin N20_1Z
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM tipM_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N72_3Fin.Roo (pl lgs lgs_eq cv gs gs_zero)
open IGBlueprint.Lib.N72_7Fin.Fnr (Lan)

variable {r : Radial} {s : ℝ} {t u : ℝ≥0}

/-- The sum of the small logarithms, read on the driver. -/
def Lm (u : ℝ≥0) (n : ℕ) (g : ℝ≥0 → ℝ) : ℂ :=
  (g 0 : ℂ) + ∑ i ∈ Finset.range n, -Complex.I * Complex.log (tipM (pl u n (i + 1)) g / tipM (pl u n i) g)

/-- The lifted tip in turns, read on the driver. -/
def Cm (u : ℝ≥0) (g : ℝ≥0 → ℝ) : ℂ := (limUnder atTop (fun n => Lm u n g) - g 0) / fullTurn

theorem measurable_Lm (u : ℝ≥0) (n : ℕ) : Measurable (Lm u n) := by
  have h0 : Measurable fun g : ℝ≥0 → ℝ => (g 0 : ℂ) := Complex.measurable_ofReal.comp (measurable_pi_apply 0)
  unfold Lm
  exact h0.add (Finset.measurable_sum _ fun i _ => (Complex.measurable_log.comp ((measurable_tipM _).div (measurable_tipM _))).const_mul _)

theorem measurable_Cm (u : ℝ≥0) : Measurable (Cm u) := by
  have h0 : Measurable fun g : ℝ≥0 → ℝ => (g 0 : ℂ) := Complex.measurable_ofReal.comp (measurable_pi_apply 0)
  have h1 : Measurable fun g => limUnder atTop (fun n => Lm u n g) :=
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n g => Lm u n g) fun n => (measurable_Lm u n).stronglyMeasurable).measurable
  exact (h1.sub h0).div_const _

/-- The tip is read on the stopped driver. -/
theorem tipM_past (hA : AllGen r.W) (h : u ≤ t) : tipM u (r.past t).1 = r.tip u := by
  have h1 : EqOn (r.past t).1 r.W (Icc 0 u) := fun v hv => by
    show r.W (min t v) = r.W v
    rw [min_eq_right (hv.2.trans h)]
  have h3 : Continuous (r.past t).1 := hA.cont.comp (continuous_const.min continuous_id)
  rw [tipM_eq h3 ((N30_1PastRadial.diskGenerated_congr_past h1).2 (hA.gen0 u))]
  exact (N30_1PastRadial.radial_congr_past h1).2.2.2

theorem Cm_eq (hA : AllGen r.W) (h : u ≤ t) : Cm u (r.past t).1 = cv r u := by
  have h1 : ∀ᶠ n in atTop, Lm u n (r.past t).1 = radialCoverTip r.W u := by
    filter_upwards [lgs_eq hA u, eventually_ge_atTop 1] with n hn hn1
    rw [← hn]
    have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn1
    have hmem : ∀ i ≤ n, pl u n i ≤ t := fun i hi => (show pl u n i ≤ u by
      unfold pl; exact mul_le_of_le_one_right bot_le ((div_le_one hn0).2 (by exact_mod_cast hi))).trans h
    unfold Lm lgs
    congr 1
    · show ((r.W (min t 0) : ℝ) : ℂ) = _
      rw [min_eq_right (zero_le (a := t))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [tipM_past hA (by exact_mod_cast hmem (i + 1) hi'), tipM_past hA (hmem i hi'.le)]
  unfold Cm cv
  rw [(tendsto_const_nhds.congr' (h1.mono fun n hn => hn.symm)).limUnder_eq, show (r.past t).1 0 = r.W 0 from congrArg r.W (min_eq_right (zero_le (a := t)))]

/-- The distance of the lifted tip to the real points up to `s`. -/
def ob (s : ℝ) (r : Radial) : Angle := fun u => gs s (Cm u (r.past u).1)

theorem continuous_gs (s : ℝ) : Continuous (gs s) := by unfold gs; fun_prop

/-- **It is read from the past.** -/
theorem obs_ob (s : ℝ) : Obs (ob s) := fun u t h => by
  refine ⟨fun H => gs s (Cm u fun v => H.1 (min u v)), ?_, fun r => ?_⟩
  · refine (continuous_gs s).measurable.comp ((measurable_Cm u).comp (Measurable.of_eval fun v => ?_))
    exact (measurable_pi_apply _).comp measurable_fst
  · have e : (r.past u).1 = fun v => (r.past t).1 (min u v) := funext fun v => by
      show r.W (min u v) = r.W (min t (min u v))
      rw [min_eq_right ((min_le_left u v).trans h)]
    unfold ob
    rw [e]

theorem ob_eq (hA : AllGen r.W) (s : ℝ) : ob s r = fun u => gs s (cv r u) := funext fun u => by
  unfold ob; rw [Cm_eq hA le_rfl]

theorem ob_cont (hA : AllGen r.W) (s : ℝ) : Continuous (ob s r) := by
  rw [ob_eq hA]
  exact (continuous_gs s).comp (((continuous_coverTip hA).sub continuous_const).div_const _)

theorem ob_zero (hA : AllGen r.W) : ob s r u = 0 ↔ ∃ y : ℝ, y ≤ s ∧ cv r u = y := by
  rw [ob_eq hA]
  refine gs_zero.trans ⟨fun ⟨h1, h2⟩ => ⟨_, h2, Complex.ext (by simp) (by simpa using h1)⟩, ?_⟩
  rintro ⟨y, h1, h2⟩
  rw [h2]; exact ⟨by simp, by simpa using h1⟩

/-- **The landing of the level is the stop.** -/
theorem lan_stop (hA : AllGen r.W) (h : Lan r s t) {n : ℝ≥0} (hn : t < n) : visitStop (ob s) 0 0 n r = t := by
  have hc := ob_cont hA s
  refine le_antisymm ((visitStop_le_iff hc hn).2 ⟨t, ⟨bot_le, le_rfl⟩, (ob_zero hA).2 h.1⟩) (not_lt.1 fun hlt => ?_)
  obtain ⟨y, h1, h2⟩ := (ob_zero hA).1 (visitStop_val hc (hlt.trans hn))
  exact absurd (h.2 _ hlt y h2) (not_lt.2 h1)

/-! ### A Borel version of the stop -/

/-- The stop, by the rational times. -/
def stb (s : ℝ) (n : ℝ≥0) (r : Radial) : ℝ≥0 := ⨅ q : ℚ, if r ∈ visitEv (ob s) 0 0 (q : ℝ).toNNReal then min n (q : ℝ).toNNReal else n

theorem measurable_stb (s : ℝ) (n : ℝ≥0) : Measurable (stb s n) :=
  Measurable.iInf fun _ => Measurable.ite (measurableSet_visitEv (obs_ob s) _ _ _) measurable_const measurable_const

theorem stb_eq (hA : AllGen r.W) (s : ℝ) (n : ℝ≥0) : stb s n r = visitStop (ob s) 0 0 n r := by
  have hc := ob_cont hA s
  set τ := visitStop (ob s) 0 0 n r
  have hτ : τ ≤ n := visitStop_le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun v hv => ?_) (le_ciInf fun q => ?_)
  · rcases hτ.eq_or_lt with h | h
    · refine (ciInf_le (OrderBot.bddBelow _) 0).trans ?_
      rw [h] at hv
      split_ifs
      · exact (min_le_left _ _).trans hv.le
      · exact hv.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hv)
      have hq0 : (0 : ℝ) ≤ q := τ.2.trans hq1.le
      have e : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have h1 : τ ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, e]; exact hq1.le
      refine (ciInf_le (OrderBot.bddBelow _) q).trans ?_
      rw [ite_eq_left ((mem_visitEv hc (zero_le (a := (q : ℝ).toNNReal))).2 ⟨τ, ⟨bot_le, h1⟩, visitStop_val hc h⟩)]
      refine (min_le_right _ _).trans ?_
      rw [← NNReal.coe_le_coe, e]; exact hq2.le
  · split_ifs with h
    · refine le_min hτ ?_
      rcases lt_or_ge (q : ℝ).toNNReal n with h1 | h1
      · exact (visitStop_le_iff hc h1).2 ((mem_visitEv hc bot_le).1 h)
      · exact hτ.trans h1
    · exact hτ

end IGBlueprint.Lib.N72_7Fin.Fmk
