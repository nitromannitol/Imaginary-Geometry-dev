import IGBlueprint.Lib.N5_4FinLog
import IGBlueprint.Lib.N6_1Stop
import IGBlueprint.Lib.N5_4Transfer
import InteractingSLE.Spec.ZhanGT4.CrosscutShift
import InteractingSLE.Spec.Supplement.LPTrace
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import QuantumZipper.Proofs.Zipper.TipXE0Hcap

/-!
# Node 5.4: the trace of a stage, its driver and its alive points

* `eta_ne_of_alive`: the trace does not visit a point that is alive.
* `abs_W_le_of_trace`, `time_le_of_trace`: a trace in the ball of radius `R` bounds the driver by
  `5 R` and the time by `R²/2`.
* `eta_congr`: two generated stages whose drivers agree on `[0, s₀)` have the same trace on
  `[0, s₀]`, the endpoint included.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open InteractingSLE

variable {a : Stage}

/-- **The trace does not visit an alive point.** -/
theorem eta_ne_of_alive (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) {z : ℂ} (h : Alive a.realDriver z s) : a.η s ≠ z := by
  intro he
  obtain ⟨u, hu⟩ := h
  have htip := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hg.1 hW.continuousOn hW0 hs
  rw [he] at htip
  exact Supp8.GB6.not_isForwardSol_of_tip (U := a.realDriver) (N6_1.continuous_realDriver hW)
    (N6_1.realDriver_zero hW0) s.coe_nonneg htip hu

theorem hull_subset_ball (hg : a.generated) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) {R : ℝ}
    (hR : a.η '' Icc 0 s ⊆ closedBall 0 R) : fwdHull a.realDriver s ⊆ closedBall 0 R := by
  have hc : IsCompact (a.η '' Icc 0 s) := isCompact_Icc.image_of_continuousOn
    (hg.1.2.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hs.le)
  have hK := (fillH_eq_iff_isFilling_of_isClosed hc.isBounded hc.isClosed
    (Exist.fwdHull_subset_H s.coe_nonneg)).1 (hg.1.2.2 s hs)
  rw [show fwdHull a.realDriver s = fillH (a.η '' Icc 0 s) from hK]
  exact fillH_subset_closedBall_zero (by rwa [hc.isClosed.closure_eq])

theorem alive_of_far (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : fwdHull a.realDriver s ⊆ closedBall 0 R) {x : ℝ} (hx : R < |x|) :
    Alive a.realDriver x s := by
  refine Alive.of_real (N6_1.continuous_realDriver hW) ?_ s.coe_nonneg fun h => ?_
  · rw [N6_1.realDriver_zero hW0]
    rintro rfl
    rw [abs_zero] at hx
    linarith
  · have := closure_minimal hK isClosed_closedBall h
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
    linarith

theorem abs_W_le_of_hull (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : fwdHull a.realDriver s ⊆ closedBall 0 R) : |a.W s| ≤ 5 * R := by
  have hU := N6_1.continuous_realDriver hW
  have hU0 := N6_1.realDriver_zero hW0
  have hWs : a.realDriver s = a.W s := by simp [Drive.realDriver]
  have hmap := isMapOut_fwdMap hU hU0 s.coe_nonneg
  have key : ∀ x : ℝ, |x| = 4 * R → ‖fwdMap a.realDriver s x + a.W s - x‖ ≤ R := by
    intro x hx
    have hal := alive_of_far hW hW0 hR hK (x := x) (by rw [hx]; linarith)
    have hc : ContinuousAt (fun z : ℂ => ‖fwdMap a.realDriver s z + a.W s - z‖) x :=
      ((hal.differentiableAt hU s.coe_nonneg).continuousAt.add continuousAt_const
        |>.sub continuousAt_id).norm
    have hseq : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
        (𝓝 (x : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have := (h1.mul_const I).const_add (x : ℂ)
      simpa using this
    refine le_of_tendsto (hc.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have him : ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im = 1 / ((n : ℝ) + 1) := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, mul_one, zero_add,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
    have hre : ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).re = x := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hmem : (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I ∈ H := by
      show 0 < ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im
      rw [him]; exact hn
    have := hmap.norm_sub_le_of_four_mul_le (isHPHull_fwdHull hU s.coe_nonneg) (x := 0) hR
      (by simpa using hK) (w := (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
      hmem (by
        rw [Complex.ofReal_zero, sub_zero]
        have := Complex.abs_re_le_norm ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
        rw [hre, hx] at this
        exact this)
    simpa only [Function.comp, hWs] using this
  have hre : ∀ x : ℝ, |x| = 4 * R → |(fwdMap a.realDriver s x).re + a.W s - x| ≤ R := by
    intro x hx
    have := (Complex.abs_re_le_norm _).trans (key x hx)
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] using this
  have h4 : |4 * R| = 4 * R := abs_of_pos (by linarith)
  have h4' : |-(4 * R)| = 4 * R := by rw [abs_neg, h4]
  obtain ⟨u, hu⟩ := alive_of_far hW hW0 hR hK (x := 4 * R) (by rw [h4]; linarith)
  obtain ⟨u', hu'⟩ := alive_of_far hW hW0 hR hK (x := -(4 * R)) (by rw [h4']; linarith)
  have h1 := re_fwdMap_pos hU hU0 (by linarith) hu ⟨s.coe_nonneg, le_rfl⟩
  have h2 := ZhanGT4.re_fwdMap_neg hU hU0 (by linarith) hu' ⟨s.coe_nonneg, le_rfl⟩
  have h3 := (abs_le.1 (hre _ h4)).2
  have h5 := (abs_le.1 (hre _ h4')).1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A trace in a ball bounds the driver.** -/
theorem abs_W_le_of_trace (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 < R)
    (hη : ∀ t ≤ s, a.η t ∈ closedBall 0 R) : |a.W s| ≤ 5 * R :=
  abs_W_le_of_hull hW hW0 hR (hull_subset_ball hg hs (by rintro _ ⟨t, ht, rfl⟩; exact hη t ht.2))

/-- **A trace in a ball bounds the time.** -/
theorem time_le_of_trace (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 < R)
    (hη : ∀ t ≤ s, a.η t ∈ closedBall 0 R) : 2 * (s : ℝ) ≤ R ^ 2 :=
  QuantumZipper.TipXE.two_mul_le_sq_of_fwdHull_subset (N6_1.continuous_realDriver hW)
    (N6_1.realDriver_zero hW0) s.coe_nonneg hR
    (hull_subset_ball hg hs (by rintro _ ⟨t, ht, rfl⟩; exact hη t ht.2))

/-! ### Two stages with the same driver -/

variable {b : Stage}

theorem eta_congr_lt (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hg' : b.generated) (hW' : Continuous b.W) (hW0' : b.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (hs' : (s : ℝ≥0∞) < b.life) (h : ∀ t ≤ s, a.W t = b.W t) :
    a.η s = b.η s := by
  have h1 := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hg.1 hW.continuousOn hW0 hs
  have h2 := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hg'.1 hW'.continuousOn hW0' hs'
  have : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (N5_4.mem_closure_H (by simp [QuantumZipper.Hbar]))
  have h3 : Tendsto (fwdMapInv b.realDriver s) (𝓝[H] (0 : ℂ)) (𝓝 (a.η s)) := by
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_) h1
    exact LP.fwdMapInv_eq_of_eqOn_Icc (N6_1.continuous_realDriver hW)
      (N6_1.continuous_realDriver hW') (N6_1.realDriver_zero hW0) (N6_1.realDriver_zero hW0')
      s.coe_nonneg (fun r hr => h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)) hz
  exact tendsto_nhds_unique h3 h2

/-- **Same driver, same trace**, the endpoint included. -/
theorem eta_congr (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hg' : b.generated) (hW' : Continuous b.W) (hW0' : b.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ a.life) (hs' : (s : ℝ≥0∞) ≤ b.life) (h : ∀ t < s, a.W t = b.W t) :
    ∀ t ≤ s, a.η t = b.η t := by
  have hlt : ∀ t < s, a.η t = b.η t := fun t ht => by
    have ht' : (t : ℝ≥0∞) < s := ENNReal.coe_lt_coe.2 ht
    exact eta_congr_lt hg hW hW0 hg' hW' hW0' (ht'.trans_le hs) (ht'.trans_le hs')
      fun r hr => h r (hr.trans_lt ht)
  intro t ht
  rcases ht.lt_or_eq with ht | rfl
  · exact hlt t ht
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
  · rw [← h0, hg.1.1, hg'.1.1]
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hsub : ∀ {c : Stage}, (t : ℝ≥0∞) ≤ c.life → Iio t ⊆ {r : ℝ≥0 | (r : ℝ≥0∞) ≤ c.life} :=
    fun hc r hr => (ENNReal.coe_le_coe.2 (le_of_lt hr)).trans hc
  have h1 : Tendsto a.η (𝓝[<] t) (𝓝 (a.η t)) := (hg.1.2.1 t hs).mono (hsub hs)
  have h2 : Tendsto b.η (𝓝[<] t) (𝓝 (b.η t)) := (hg'.1.2.1 t hs').mono (hsub hs')
  have h3 : a.η =ᶠ[𝓝[<] t] b.η := eventually_nhdsWithin_of_forall fun r hr => hlt r hr
  exact tendsto_nhds_unique (h1.congr' h3) h2

end IGBlueprint.Lib.N5_4Fin
