import IGBlueprint.Lib.N78_MotOne
import IGBlueprint.Lib.N78_MotMsr
import IGBlueprint.Lib.N78_Thn
import QuantumZipper.Proofs.RS.OnePointFinalKoebe
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 78.1, `ContThinStep`: the one-point estimate for the trace

`alive_near`: a trace which comes within `r ≤ Im z` of `z` does so at a time at which `z` is not yet swallowed. With the covering theorem of Koebe the
conformal radius is then small (`small_lcr`). So `chordal_point`: a boundary line passes within `δ Im u` of `u` with probability at most `C δ ^ a`, for all
points `u` of the half-plane with the same constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE InteractingSLE.Ito QuantumZipper QuantumZipper.FwdClock
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mot

/-- A trace near `z` is near `z` before `z` is swallowed. -/
theorem alive_near {a : Stage} (hc : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated) {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hrz : r ≤ z.im)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (hd : dist z (a.η t) < r) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < a.life ∧ z ∉ fwdHull (rpath a.W) s ∧ dist z (a.η s) < r := by
  by_contra hcon
  push Not at hcon
  have hr0 : 0 < r := dist_nonneg.trans_lt hd
  have hW : Continuous (rpath a.W) := hc.comp continuous_real_toNNReal
  have hηc : ContinuousOn a.η {t | (t : ℝ≥0∞) ≤ a.life} := hg.1.2.1
  have hη0 : a.η 0 = 0 := hg.1.1
  have hdc : ∀ {u : ℝ≥0}, 0 < u → (u : ℝ≥0∞) ≤ a.life → (∀ s < u, r ≤ dist z (a.η s)) → r ≤ dist z (a.η u) := fun {u} hu hul h => by
    have hcw : ContinuousWithinAt (fun s => dist z (a.η s)) (Iio u) u :=
      continuousWithinAt_const.dist ((hηc u hul).mono fun s (hs : s < u) => (ENNReal.coe_le_coe.2 hs.le).trans hul)
    have hcl : u ∈ closure (Iio u) := by rw [closure_Iio' (a := u) ⟨0, hu⟩]; exact mem_Iic.2 le_rfl
    exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const hcw h
  have h00 : r ≤ dist z (a.η 0) := by
    rw [hη0, dist_zero_right]; exact hrz.trans (Complex.im_le_norm z)
  -- it is enough to treat the times before the lifetime
  suffices hall : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → r ≤ dist z (a.η s) by
    rcases ht.lt_or_eq with h | h
    · exact absurd hd (not_lt.2 (hall t h))
    · rcases (zero_le : 0 ≤ t).eq_or_lt with h1 | h1
      · rw [← h1] at hd; exact absurd hd (not_lt.2 h00)
      · exact absurd hd (not_lt.2 (hdc h1 ht fun s hs => hall s (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) ht)))
  intro s hs
  by_cases hzs : z ∈ fwdHull (rpath a.W) s
  swap
  · exact hcon s hs hzs
  have hTle : swallowTime (rpath a.W) z ≤ ENNReal.ofReal s := hzs.2
  set σ : ℝ≥0 := (swallowTime (rpath a.W) z).toNNReal with hσd
  have hTσ : (σ : ℝ≥0∞) = swallowTime (rpath a.W) z := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTle)
  have hσs : σ ≤ s := by rw [← ENNReal.coe_le_coe, hTσ]; simpa using hTle
  have hσl : (σ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσs) hs
  have hσ0 : 0 < σ := by
    have h := swallowTime_pos (z := z) hW hz
    rw [← hTσ] at h; exact_mod_cast h
  have hzσ : z ∈ fwdHull (rpath a.W) σ := ⟨hz, by rw [← hTσ]; simp⟩
  have hbef : ∀ u < σ, r ≤ dist z (a.η u) := fun u hu => by
    refine hcon u (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hu) hσl.le) fun h => ?_
    have h1 : swallowTime (rpath a.W) z ≤ ENNReal.ofReal u := h.2
    rw [← hTσ, ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe] at h1
    exact absurd h1 (not_le.2 hu)
  have hat : r ≤ dist z (a.η σ) := hdc hσ0 hσl.le hbef
  -- the disc is in the hull at the time of swallowing
  have hballH : ball z r ⊆ QuantumZipper.H := fun w hw => by
    have h1 : |w.im - z.im| < r := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hw)
    show 0 < w.im
    linarith [(abs_lt.1 h1).1]
  have hbt : ball z r ⊆ QuantumZipper.H \ a.η '' Icc 0 σ := fun w hw => by
    refine ⟨hballH hw, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rw [mem_ball, dist_comm] at hw
    rcases hu.2.lt_or_eq with h | h
    · exact absurd hw (not_lt.2 (hbef u h))
    · rw [h] at hw; exact absurd hw (not_lt.2 hat)
  have hball : ball z r ⊆ fwdHull (rpath a.W) σ := by
    intro w hw
    by_contra hwK
    obtain ⟨⟨z₀, -, hz₀⟩, -⟩ := hg.1.2.2 σ hσl
    have hw' : w ∈ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 σ) z₀ := by rw [hz₀]; exact ⟨hballH hw, hwK⟩
    have h1 := isPreconnected_ball.subset_connectedComponentIn hw hbt
    rw [← connectedComponentIn_eq hw', hz₀] at h1
    exact (h1 (mem_ball_self hr0)).2 hzσ
  -- the tips after it are limits of points off the hull
  have hlim := IsGeneratingTrace.tendsto_fwdMapInv_mul_I hg.1 hc.continuousOn h0 hs
  have hW0 : rpath a.W 0 = 0 := by simp [rpath, h0]
  refine ge_of_tendsto (tendsto_const_nhds.dist hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hmem : fwdMapInv (rpath a.W) s (y * Complex.I) ∈ QuantumZipper.H \ fwdHull (rpath a.W) s := by
    rw [← RS.image_fwdMapInv_H hW hW0 s.coe_nonneg]
    exact mem_image_of_mem _ (show 0 < ((y : ℂ) * Complex.I).im by simpa using hy)
  by_contra hlt
  push Not at hlt
  exact hmem.2 (fwdHull_mono.1 (NNReal.coe_le_coe.2 hσs) (hball (by rw [mem_ball, dist_comm]; exact hlt)))

/-- A trace near `z` makes the conformal radius small. -/
theorem small_lcr {a : Stage} (hc : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated) {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hrz : r ≤ z.im)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (hd : dist z (a.η t) < r) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < a.life ∧ (∃ v, IsForwardSol (rpath a.W) z s v) ∧ fwdLogCR (rpath a.W) s z ≤ Real.log (r / CA.Koebe.koebeCovConst) := by
  obtain ⟨s, hs, hz', hd'⟩ := alive_near hc h0 hg hz hrz ht hd
  have hr0 : 0 < r := dist_nonneg.trans_lt hd
  have hW : Continuous (rpath a.W) := hc.comp continuous_real_toNNReal
  have hW0 : rpath a.W 0 = 0 := by simp [rpath, h0]
  have hzm : z ∈ QuantumZipper.H \ fwdHull (rpath a.W) s := ⟨hz, hz'⟩
  refine ⟨s, hs, exists_isForwardSol_of_mem s.coe_nonneg hzm, ?_⟩
  have htr : trace (rpath a.W) s = a.η s := IsGeneratingTrace.trace_eq hg.1 hc.continuousOn h0 hs
  have hk := RS.koebe_logCR_le_dist hW hW0 s.coe_nonneg (by rw [htr]; exact IsGeneratingTrace.tendsto_fwdMapInv_mul_I hg.1 hc.continuousOn h0 hs) hzm
  rw [htr] at hk
  have hp := CA.Koebe.koebeCovConst_pos
  rw [Real.le_log_iff_exp_le (div_pos hr0 hp), le_div_iff₀ hp, mul_comm]
  exact hk.trans hd'.le

/-- **The one-point estimate for a boundary line.** -/
theorem chordal_point {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {w : Word} (hr : w.ready) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ u : ℂ, 0 < u.im → ∀ δ : ℝ, 0 < δ → chordal k w {c | Near c u (δ * u.im)} ≤ ENNReal.ofReal (C * δ ^ a) := by
  obtain ⟨e, X, hR, hX⟩ : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hr.1)
  have hp : AEMeasurable Stage.path (e.law.map X) := by rw [hX.2]; exact PathMeasurable.aemeasurable_path hk hr.1
  have hlaw : chordal k w = e.law.map (Stage.path ∘ X) := by
    rw [chordal, ← AEMeasurable.map_map_of_aemeasurable hp hX.1, hX.2]
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  have : IsProbabilityMeasure e.law := hP
  set a := expo k w.ρL w.ρR
  have ha : 0 < a := expo_pos hk hk4 _ _
  have hc := CA.Koebe.koebeCovConst_pos
  have ht : 0 < top w.ρL w.ρR := by linarith [top_pos w.ρL w.ρR]
  set A := top w.ρL w.ρR * (2 / CA.Koebe.koebeCovConst) ^ a
  have hA : 0 ≤ A := by positivity
  refine ⟨a, A + 2 ^ a, ha, by positivity, fun u hu δ hδ => ?_⟩
  rw [hlaw, Measure.map_apply_of_aemeasurable (hp.comp_aemeasurable hX.1) (measurable_near_at u _)]
  rcases le_or_gt δ (1 / 2) with h2 | h2
  · refine le_trans (measure_mono_ae ?_) ((one_point hk hk4 hE hr.2 hu (δ := 2 / CA.Koebe.koebeCovConst * δ) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hfg, hE.2.2.2.2] with ω h1 h3 ⟨y, hy, hd⟩
      obtain ⟨t, ht, rfl⟩ := (N72_7Fin.Fpl.mem_trace_iff h1.2).1 hy
      have hδu : 0 < δ * u.im := mul_pos hδ hu
      obtain ⟨s, h4, h5, h6⟩ := small_lcr h1.1.1 h3.1 h1.2 hu (r := 2 * δ * u.im) (by nlinarith) ht (by linarith)
      refine ⟨s, h4, h5, h6.trans (le_of_eq ?_)⟩
      congr 1; ring
    · rw [Real.mul_rpow (by positivity) hδ.le, add_mul, ← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ (2 * δ) ^ a := Real.one_le_rpow (by linarith) ha.le
    rw [Real.mul_rpow (by norm_num) hδ.le] at h3
    rw [add_mul]
    exact h3.trans (le_add_of_nonneg_left (by positivity))

end IGBlueprint.Lib.N78_Mot
