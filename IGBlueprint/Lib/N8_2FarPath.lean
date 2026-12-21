import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N8_2FarGap

/-!
# Node 8.2, C1: the path of a changed word from the path of the original word (TiltData 10T.9)

`vpath_of_thr` is Lib `N6_1Path.vpath` with its two uses of the box comparison made explicit
premises: the changed word `v` is ordered, and the threshold conditions of `v` and `w` at the
geometric images agree before `σ`. The proof is the Lib proof with those two substitutions. For a far
left mark (`v = N8_2Up.farLeft w x c`) the threshold premise comes from
`N8_2FarGap.thresholdCondition_castSucc_iff`: the far image never meets the driver in the window.

* `thr_farLeft_iff`: at a state where the far image is off the driver, the thresholds of
  `farLeft w x c` and `w` agree (list form, via `N8_2Wall.sum_get` as in `N8_2Up.thresholdSum_append`);
* `limg_le_start`: a left geometric image never moves right of its start (`N6_1.limg_eq` and Leo's
  `le_rightImg`);
* `vpath_farLeft`: **TiltData 10T.9** — the w-path with geometric images, with a far left mark that
  stays left of the driver, gives the path of `farLeft w x c` driven by `btil`;
* `hull_subset_closedBall` (bridge (H)): a generated trace within `R` up to `t` has its hull in
  `closedBall 0 R`. It mirrors the end of Lib `N37_3Cross.hull_subset_closure_cap`, which is not
  importable here because it reaches S08, with Lib `N15_3P.isPreconnected_farReg` (file N15_3Good);
* `window_bounds`: in such a window, `2 t ≤ R²` and `|W| ≤ 7R` (`N8_2FarGap.driver_time_of_hull`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarPath

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow
open IGBlueprint.Lib.N6_1

variable {q : ℝ} {w v : Word} {a : Stage}

/-- **The path of a changed word** from the path of `w` with geometric images, the two seed images
without singular part, the order of `v` and the agreement of thresholds before `σ`. -/
theorem vpath_of_thr (hq : 0 < q) (hvo : v.ordered) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR a.W (imgL w a.realDriver) (imgR w a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hthr : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ →
      (ForceWord.ThresholdCondition v.ρL v.ρR (a.realDriver t)
          (fun i => limg a.realDriver (v.xL i) t) (fun i => rightImg a.realDriver (v.xR i) t) ↔
        ForceWord.ThresholdCondition w.ρL w.ρR (a.realDriver t)
          (fun i => limg a.realDriver (w.xL i) t) (fun i => rightImg a.realDriver (w.xR i) t))) :
    IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      (btil q w v a.realDriver b) σ := by
  set g := a.realDriver with hgdef
  have hgc : Continuous g := continuous_realDriver hW
  have hg0 : g 0 = 0 := realDriver_zero hW0
  have hWg : ∀ t : ℝ≥0, a.W t = g t := fun t => (realDriver_coe a.toDrive t).symm
  have hWf : (fun t : ℝ≥0 => g t) = a.W := realDriver_fun a.toDrive
  have hord := hvo
  have hxL : ∀ i, v.xL i ≤ 0 := hord.2.1
  have hxR : ∀ j, 0 ≤ v.xR j := hord.2.2.2
  have hpR : ∀ y, IsForcePath a.W (fun t : ℝ≥0 => rightImg g y t) := fun y =>
    hWf ▸ isForcePath_rightImg hgc y
  have hpL : ∀ x, IsForcePath a.W (fun t : ℝ≥0 => limg g x t) := fun x =>
    hWf ▸ isForcePath_limg hgc x
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < σ → ∀ u ≤ t, (u : ℝ≥0∞) < σ := fun ht u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht
  refine ⟨hp.w_zero, fun i => ?_, fun j => ?_, hp.continuousOn_w,
    fun i => (hpL _).1.continuousOn, fun j => (hpR _).1.continuousOn, fun {t} _ i j hij => ?_,
    fun {t} _ i => ?_, fun {t} _ j => ?_, fun {t} _ i j hij => ?_, fun {t} _ i => ?_,
    fun {t} _ j => ?_, fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_, fun i => ?_,
    fun j => ?_, fun {t} ht => ?_⟩
  · -- vL_zero
    show limg g (v.xL i) ((0 : ℝ≥0) : ℝ) = v.xL i
    rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0])
      (neg_nonneg.2 (hxL i)), neg_neg]
  · show rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ) = v.xR j
    rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
  · -- antitone_vL
    show limg g (v.xL j) t ≤ limg g (v.xL i) t
    simp only [limg]
    exact neg_le_neg (rightImg_mono_index hgc.neg t.2 (neg_le_neg (hord.1 hij)))
  · show limg g (v.xL i) t ≤ a.W t
    rw [hWg]; simp only [limg]
    have : -g t ≤ rightImg (fun s => -g s) (-v.xL i) t := le_rightImg hgc.neg (-v.xL i) t.2
    linarith
  · show a.W t ≤ rightImg g (v.xR j) t
    rw [hWg]; exact le_rightImg hgc _ t.2
  · show rightImg g (v.xR i) t ≤ rightImg g (v.xR j) t
    exact rightImg_mono_index hgc t.2 (hord.2.2.1 hij)
  · exact (hpL _).intervalIntegrable_inv_sub t
  · exact (hpR _).intervalIntegrable_inv_sub t
  · -- w_eq
    have hw := hp.w_eq ht
    rw [add_assoc, sum_integral_eq_wdrift hgc w hWg t] at hw
    have e2 := sum_integral_eq_wdrift hgc v hWg t
    rw [add_assoc, e2]
    have hsq : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hθ : √q * ∫ s in (0 : ℝ)..t, thetaRaw q w v g s =
        (∫ s in (0 : ℝ)..t, wdrift w g s) - ∫ s in (0 : ℝ)..t, wdrift v g s := by
      unfold thetaRaw
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_wdrift hgc w t) (intervalIntegrable_wdrift hgc v t)]
      field_simp
    unfold btil
    rw [mul_add, hθ]
    linarith
  · -- vL_eq
    have e := limg_eq hgc hg0 (hxL i) fun u hu => hsL u (hlt ht u hu)
    show limg g (v.xL i) t = v.xL i + ∫ s in (0 : ℝ)..t,
      2 / (limg g (v.xL i) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]
    exact e
  · have e := img_eq hgc hg0 (hxR j) fun u hu => hsR u (hlt ht u hu)
    show rightImg g (v.xR j) t = v.xR j + ∫ s in (0 : ℝ)..t,
      2 / (rightImg g (v.xR j) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]
    exact e
  · refine measure_mono_null ?_ (hpL (v.xL i)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · refine measure_mono_null ?_ (hpR (v.xR j)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · -- not_threshold
    have hT := hthr t ht
    simp only [hgdef, realDriver_coe] at hT
    intro hv
    exact hp.not_threshold ht (hT.1 hv)

/-- **Thresholds with a far left image off the driver.** -/
theorem thr_farLeft_iff (w : Word) (x c : ℝ) (g : ℝ → ℝ) (t : ℝ) (hx : limg g x t ≠ g t) :
    ForceWord.ThresholdCondition (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR (g t)
        (fun i => limg g ((N8_2Up.farLeft w x c).xL i) t)
        (fun i => rightImg g ((N8_2Up.farLeft w x c).xR i) t) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (g t) (fun i => limg g (w.xL i) t)
        (fun i => rightImg g (w.xR i) t) := by
  unfold ForceWord.ThresholdCondition
  have hL : (∑ i ∈ Finset.univ.filter (fun i => limg g ((N8_2Up.farLeft w x c).xL i) t = g t),
        (N8_2Up.farLeft w x c).ρL i) =
      ∑ i ∈ Finset.univ.filter (fun i => limg g (w.xL i) t = g t), w.ρL i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine ((N8_2Wall.sum_get (N8_2Up.farLeft w x c).left
        (fun p => if limg g p.1 t = g t then p.2 else 0)).trans ?_).trans
      (N8_2Wall.sum_get w.left (fun p => if limg g p.1 t = g t then p.2 else 0)).symm
    simp [N8_2Up.farLeft, hx]
  rw [hL]
  rfl

/-- **A left geometric image never moves right of its start.** -/
theorem limg_le_start {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : g 0 = 0) {x : ℝ} (hx : x ≤ 0)
    {T : ℝ≥0} (h0 : ∀ u ≤ T, forceDefect (fun t : ℝ≥0 => -g t)
      (fun t : ℝ≥0 => rightImg (fun s => -g s) 0 t) u = 0) :
    limg g x T ≤ x := by
  rw [limg_eq hgc hg0 hx h0]
  have hn : 0 ≤ ∫ s in (0 : ℝ)..T, -(2 / (limg g x (s.toNNReal : ℝ) - g (s.toNNReal : ℝ))) := by
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) fun s _ => ?_
    have h1 : -g (s.toNNReal : ℝ) ≤ rightImg (fun s => -g s) (-x) (s.toNNReal : ℝ) :=
      le_rightImg hgc.neg (-x) (NNReal.coe_nonneg _)
    have h2 : limg g x (s.toNNReal : ℝ) ≤ g (s.toNNReal : ℝ) := by
      unfold limg
      linarith
    exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
  rw [intervalIntegral.integral_neg] at hn
  linarith

/-- **TiltData 10T.9: the path of the word with a far left mark.** -/
theorem vpath_farLeft (hq : 0 < q) {x c : ℝ} (hvo : (N8_2Up.farLeft w x c).ordered) (hx0 : x ≤ 0)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR a.W (imgL w a.realDriver) (imgR w a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hfar : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → x < a.realDriver t) :
    IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
      (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
      (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
      (btil q w (N8_2Up.farLeft w x c) a.realDriver b) σ := by
  refine vpath_of_thr hq hvo hW hW0 hp hsR hsL fun t ht => ?_
  have hle : limg a.realDriver x t ≤ x :=
    limg_le_start (continuous_realDriver hW) (realDriver_zero hW0) hx0 fun u hu =>
      hsL u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht)
  exact thr_farLeft_iff w x c a.realDriver t (ne_of_lt (lt_of_le_of_lt hle (hfar t ht)))

/-- **Bridge (H): a trace within `R` keeps its hull within `R`.** -/
theorem hull_subset_closedBall {a : Stage} (hg : a.generated) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ u ≤ t, ‖a.η u‖ ≤ R) :
    QuantumZipper.fwdHull a.realDriver t ⊆ Metric.closedBall 0 R := by
  set Tr := a.η '' Icc 0 t with hTr
  obtain ⟨⟨z₁, hz₁, hcc⟩, hunb⟩ := hg.1.2.2 t ht
  have hSsub : N15_3P.farReg R ⊆ QuantumZipper.H \ Tr := fun z hz =>
    ⟨hz.1, fun hzT => by
      obtain ⟨u, hu, hzu⟩ := hzT
      have h1 := hb u hu.2
      rw [hzu] at h1
      exact absurd hz.2 (not_lt.2 h1)⟩
  obtain ⟨w', hwK, hwR⟩ : ∃ w' ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.realDriver t,
      R < ‖w'‖ := by
    by_contra hno
    push Not at hno
    exact hunb ((Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨R, fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hno z hz⟩)
  have hwS : w' ∈ N15_3P.farReg R := ⟨hwK.1, hwR⟩
  intro z hzK
  by_contra hz
  have hz' : R < ‖z‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hz
  have hzS : z ∈ N15_3P.farReg R := ⟨hzK.1, hz'⟩
  have hsub := (N15_3P.isPreconnected_farReg hR).subset_connectedComponentIn hwS hSsub
  have hw' : w' ∈ connectedComponentIn (QuantumZipper.H \ Tr) z₁ := by rw [hcc]; exact hwK
  rw [← connectedComponentIn_eq hw', hcc] at hsub
  exact (hsub hzS).2 hzK

/-- **The window bounds**: while a generated trace stays within `R > 0`, the capacity time is at
most `R² / 2` and the driver stays within `7R`. -/
theorem window_bounds {a : Stage} (hg : a.generated) (hW : Continuous a.realDriver)
    (hW0 : a.realDriver 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 < R)
    (hb : ∀ u ≤ t, ‖a.η u‖ ≤ R) :
    2 * (t : ℝ) ≤ R ^ 2 ∧ ∀ s ∈ Icc (0 : ℝ) t, |a.realDriver s| ≤ 7 * R :=
  N8_2FarGap.driver_time_of_hull hW hW0 (NNReal.coe_nonneg t) hR
    (hull_subset_closedBall hg ht hR.le hb)

end IGBlueprint.Lib.N8_2FarPath
