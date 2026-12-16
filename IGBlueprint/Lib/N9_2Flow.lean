import IGBlueprint.Lib.N9_2Path

/-!
# Node 9.2: driver facts and the two-point quantities

* `ae_driver`: a running stage is almost surely generated, with a continuous driver starting at `0`
  (Leo's `IsIntegratedSLEPath`, field `w_zero`, and `Drive.frozen`).
* For two unswallowed real points `0 < y < x` with forward real solutions `ux, uy` (that is
  `g_τ(x) - W_τ`, `g_τ(y) - W_τ`), the gap `H = ux - uy` does not see the driver:
  `log H_τ = log (x - y) - ∫₀^τ 2/(ux uy)` (`log_gap`). With `g_τ'(x) = exp(-∫ 2/ux²)` the quantity
  `Q = g_τ'(x)/H` of IG.tex 3590 is `exp(∫ (2/(ux uy) - 2/ux²))/(x - y)` (`Q_eq`); it is
  nondecreasing (`Q_mono`) and at most `1/H` (`Q_le`), the bound `Q ≤ e^s` of IG.tex 3606.
* `approach_Q`: on the approach event, `Q` exceeds `c₀/(h x)` at some time before the lifetime,
  for every unswallowed `y` (IG.tex 3594-3597 with the Koebe step of `N9_2Path`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Flow

open IGBlueprint IGBlueprint.Lib.N9_2Unhit

/-- **Driver facts.** -/
theorem ae_driver {q : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Stage} (hR : Runs q w P X) :
    ∀ᵐ ω ∂P, (X ω).generated ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
  obtain ⟨-, ⟨F, B, hE⟩, hfg⟩ := hR
  filter_upwards [hE.2.2.2.2.2, hfg] with ω h1 h2
  exact ⟨h2.2, h2.1.1, h1.1⟩

variable {W : ℝ → ℝ} {x y t : ℝ} {ux uy : ℝ → ℝ}

theorem FwdSol.mono {u : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (h : FwdSol W x t u) :
    FwdSol W x s u :=
  ⟨h.1.mono (Icc_subset_Icc_right hs.2), fun r hr => h.2 r ⟨hr.1, hr.2.trans hs.2⟩⟩

theorem pos_on (hW0 : W 0 = 0) (hx0 : 0 < x) {u : ℝ → ℝ} (h : FwdSol W x t u) :
    ∀ s ∈ Icc (0 : ℝ) t, 0 < u s := fun s hs => (FwdSol.mono hs h).pos hW0 hs.1 hx0

theorem lt_on (hW : Continuous W) (hW0 : W 0 = 0) (hx : FwdSol W x t ux) (hy : FwdSol W y t uy)
    (hyx : y < x) : ∀ s ∈ Icc (0 : ℝ) t, uy s < ux s := fun s hs =>
  FwdSol.lt hW hW0 hs.1 (FwdSol.mono hs hy) (FwdSol.mono hs hx) hyx

theorem continuousOn_div {u : ℝ → ℝ} (h : FwdSol W x t u) (c : ℝ) :
    ContinuousOn (fun r => c / u r) (Icc 0 t) :=
  continuousOn_const.div h.1 fun r hr => (h.2 r hr).1

theorem ii {u : ℝ → ℝ} (h : FwdSol W x t u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (c : ℝ) :
    IntervalIntegrable (fun r => c / u r) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.1]
  exact (continuousOn_div h c).mono (Icc_subset_Icc_right hs.2)

/-- The gap does not see the driver. -/
theorem gap_eq (hx : FwdSol W x t ux) (hy : FwdSol W y t uy) :
    ∀ s ∈ Icc (0 : ℝ) t,
      ux s - uy s = x - y + ∫ r in (0 : ℝ)..s, (2 / ux r - 2 / uy r) := by
  intro s hs
  rw [integral_sub (ii hx hs 2) (ii hy hs 2), (hx.2 s hs).2, (hy.2 s hs).2]
  ring

/-- **The logarithm of the gap.** -/
theorem log_gap (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y) (hyx : y < x)
    (hx : FwdSol W x t ux) (hy : FwdSol W y t uy) :
    Real.log (ux t - uy t) = Real.log (x - y) - ∫ r in (0 : ℝ)..t, 2 / (ux r * uy r) := by
  have hpx := pos_on hW0 (hy0.trans hyx) hx
  have hpy := pos_on hW0 hy0 hy
  have hlt := lt_on hW hW0 hx hy hyx
  set f : ℝ → ℝ := fun r => 2 / ux r - 2 / uy r with hf
  have hfc : ContinuousOn f (Icc 0 t) := (continuousOn_div hx 2).sub (continuousOn_div hy 2)
  have hHc : ContinuousOn (fun s => ux s - uy s) (Icc 0 t) := hx.1.sub hy.1
  have hHd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s => ux s - uy s) (f s) s := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hs
    have hint : IntervalIntegrable f volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hsI.1]
      exact hfc.mono (Icc_subset_Icc_right hsI.2)
    have h1 : HasDerivAt (fun s => x - y + ∫ r in (0 : ℝ)..s, f r) (f s) s := by
      have := integral_hasDerivAt_right hint
        ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hfc.continuousAt (Icc_mem_nhds hs.1 hs.2))
      simpa using this.const_add (x - y)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact gap_eq hx hy r (Ioo_subset_Icc_self hr)
  have hHpos : ∀ s ∈ Icc (0 : ℝ) t, 0 < ux s - uy s := fun s hs => sub_pos.2 (hlt s hs)
  have hlogd : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun s => Real.log (ux s - uy s)) (-(2 / (ux s * uy s))) s := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have h := (hHd s hs).log (hHpos s hsI).ne'
    have e : f s / (ux s - uy s) = -(2 / (ux s * uy s)) := by
      have h1 := (hpx s hsI).ne'
      have h2 := (hpy s hsI).ne'
      have h3 := (hHpos s hsI).ne'
      rw [hf]
      field_simp
      ring
    rwa [e] at h
  have hlogc : ContinuousOn (fun s => Real.log (ux s - uy s)) (Icc 0 t) :=
    hHc.log fun s hs => (hHpos s hs).ne'
  have hgc : ContinuousOn (fun r => -(2 / (ux r * uy r))) (Icc 0 t) :=
    (continuousOn_const.div (hx.1.mul hy.1) fun r hr =>
      (mul_pos (hpx r hr) (hpy r hr)).ne').neg
  have hgi : IntervalIntegrable (fun r => -(2 / (ux r * uy r))) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hgc
  have key := integral_eq_sub_of_hasDerivAt_of_le ht hlogc hlogd hgi
  have h0 : ux 0 - uy 0 = x - y := by
    rw [FwdSol.zero hW0 ht hx, FwdSol.zero hW0 ht hy]
  rw [h0, intervalIntegral.integral_neg] at key
  linarith

/-- `Q = g'(x)/H` in closed form. -/
theorem Q_eq (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y) (hyx : y < x)
    (hx : FwdSol W x t ux) (hy : FwdSol W y t uy) :
    Real.exp (-∫ r in (0 : ℝ)..t, 2 / (ux r) ^ 2) / (ux t - uy t) =
      Real.exp (∫ r in (0 : ℝ)..t, (2 / (ux r * uy r) - 2 / (ux r) ^ 2)) / (x - y) := by
  have hpx := pos_on hW0 (hy0.trans hyx) hx
  have hpy := pos_on hW0 hy0 hy
  have hH : 0 < ux t - uy t := sub_pos.2 (lt_on hW hW0 hx hy hyx t ⟨ht, le_rfl⟩)
  have hxy : 0 < x - y := sub_pos.2 hyx
  have hl := log_gap hW hW0 ht hy0 hyx hx hy
  have e : ux t - uy t = (x - y) * Real.exp (-∫ r in (0 : ℝ)..t, 2 / (ux r * uy r)) := by
    rw [← Real.exp_log hH, hl, sub_eq_add_neg, Real.exp_add, Real.exp_log hxy]
  have hi1 : IntervalIntegrable (fun r => 2 / (ux r * uy r)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (hx.1.mul hy.1) fun r hr => (mul_pos (hpx r hr) (hpy r hr)).ne'
  have hi2 : IntervalIntegrable (fun r => 2 / (ux r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (hx.1.pow 2) fun r hr => (pow_pos (hpx r hr) 2).ne'
  rw [e, integral_sub hi1 hi2, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have hE1 := (Real.exp_pos (∫ r in (0 : ℝ)..t, 2 / (ux r * uy r))).ne'
  have hE2 := (Real.exp_pos (∫ r in (0 : ℝ)..t, 2 / (ux r) ^ 2)).ne'
  have hxy' := hxy.ne'
  field_simp

/-- `Q ≤ 1/H` (IG.tex 3606). -/
theorem Q_le (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y) (hyx : y < x)
    (hx : FwdSol W x t ux) (hy : FwdSol W y t uy) :
    Real.exp (-∫ r in (0 : ℝ)..t, 2 / (ux r) ^ 2) / (ux t - uy t) ≤ 1 / (ux t - uy t) := by
  have hpx := pos_on hW0 (hy0.trans hyx) hx
  have hH : 0 < ux t - uy t := sub_pos.2 (lt_on hW hW0 hx hy hyx t ⟨ht, le_rfl⟩)
  refine div_le_div_of_nonneg_right ?_ hH.le
  rw [Real.exp_le_one_iff, neg_nonpos]
  refine integral_nonneg ht fun r hr => ?_
  exact div_nonneg zero_le_two (sq_nonneg _)

/-- **`Q` is nondecreasing.** -/
theorem Q_mono (hW : Continuous W) (hW0 : W 0 = 0) (hy0 : 0 < y) (hyx : y < x)
    (hx : FwdSol W x t ux) (hy : FwdSol W y t uy) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Real.exp (-∫ r in (0 : ℝ)..s, 2 / (ux r) ^ 2) / (ux s - uy s) ≤
      Real.exp (-∫ r in (0 : ℝ)..t, 2 / (ux r) ^ 2) / (ux t - uy t) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  have hpx := pos_on hW0 (hy0.trans hyx) hx
  have hpy := pos_on hW0 hy0 hy
  have hlt := lt_on hW hW0 hx hy hyx
  rw [Q_eq hW hW0 hs.1 hy0 hyx (FwdSol.mono hs hx) (FwdSol.mono hs hy),
    Q_eq hW hW0 ht hy0 hyx hx hy]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (sub_pos.2 hyx).le
  set g : ℝ → ℝ := fun r => 2 / (ux r * uy r) - 2 / (ux r) ^ 2 with hg
  have hgc : ContinuousOn g (Icc 0 t) :=
    (continuousOn_const.div (hx.1.mul hy.1) fun r hr => (mul_pos (hpx r hr) (hpy r hr)).ne').sub
      (continuousOn_const.div (hx.1.pow 2) fun r hr => (pow_pos (hpx r hr) 2).ne')
  have hgi : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) t → b ∈ Icc (0 : ℝ) t →
      IntervalIntegrable g volume a b := fun a b ha hb =>
    (hgc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hg0 : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ g r := by
    intro r hr
    have h1 := hpx r hr
    have h2 := hpy r hr
    have h3 := hlt r hr
    rw [hg, sub_nonneg, div_le_div_iff₀ (pow_pos h1 2) (mul_pos h1 h2)]
    nlinarith
  have t0 : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have tt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  rw [← integral_add_adjacent_intervals (hgi 0 s t0 hs) (hgi s t hs tt)]
  have : 0 ≤ ∫ r in s..t, g r :=
    integral_nonneg hs.2 fun r hr => hg0 r ⟨hs.1.trans hr.1, hr.2⟩
  linarith

/-- **The ratio `N = (g(z) - g(y))/(g(x) - g(y))` is nondecreasing** for `0 < y < x < z`
(IG.tex 3602-3606, `N ≥ 2` for `x = 1`, `z = 2`, `y ↓ 0`). -/
theorem N_mono (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {z : ℝ} {uz : ℝ → ℝ}
    (hy0 : 0 < y) (hyx : y < x) (hxz : x < z) (hx : FwdSol W x t ux) (hy : FwdSol W y t uy)
    (hz : FwdSol W z t uz) :
    (z - y) / (x - y) ≤ (uz t - uy t) / (ux t - uy t) := by
  have hpx := pos_on hW0 (hy0.trans hyx) hx
  have hpy := pos_on hW0 hy0 hy
  have hxz' := lt_on hW hW0 hz hx hxz
  have tt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have h1 : 0 < ux t - uy t := sub_pos.2 (lt_on hW hW0 hx hy hyx t tt)
  have h2 : 0 < uz t - uy t := sub_pos.2 (lt_on hW hW0 hz hy (hyx.trans hxz) t tt)
  rw [← Real.log_le_log_iff (div_pos (sub_pos.2 (hyx.trans hxz)) (sub_pos.2 hyx))
    (div_pos h2 h1), Real.log_div (sub_pos.2 (hyx.trans hxz)).ne' (sub_pos.2 hyx).ne',
    Real.log_div h2.ne' h1.ne', log_gap hW hW0 ht hy0 (hyx.trans hxz) hz hy,
    log_gap hW hW0 ht hy0 hyx hx hy]
  have hpz : ∀ r ∈ Icc (0 : ℝ) t, 0 < uz r := fun r hr => (hpx r hr).trans (hxz' r hr)
  have hc : ∀ {u : ℝ → ℝ} {p : ℝ}, FwdSol W p t u → (∀ r ∈ Icc (0 : ℝ) t, 0 < u r) →
      IntervalIntegrable (fun r => 2 / (u r * uy r)) volume 0 t := fun hu hpu => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (hu.1.mul hy.1) fun r hr => (mul_pos (hpu r hr) (hpy r hr)).ne'
  have hle : (∫ r in (0 : ℝ)..t, 2 / (uz r * uy r)) ≤ ∫ r in (0 : ℝ)..t, 2 / (ux r * uy r) :=
    integral_mono_on ht (hc hz hpz) (hc hx hpx) fun r hr =>
      div_le_div_of_nonneg_left zero_le_two (mul_pos (hpx r hr) (hpy r hr))
        (mul_le_mul_of_nonneg_right (hxz' r hr).le (hpy r hr).le)
  linarith

/-- **On the approach event `Q` is large** at some time before the lifetime, for every
unswallowed `0 < y < x`. -/
theorem approach_Q {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x h : ℝ} (hx : 0 < x) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hc : (a.path.finiteTrace ∩ ball (x : ℂ) (h * |x|)).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ ∀ (y : ℝ) (vx vy : ℝ → ℂ), 0 < y → y < x →
      QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t vx →
      QuantumZipper.IsForwardSol a.realDriver (y : ℂ) t vy →
      QuantumZipper.CA.Koebe.koebeCovConst / (h * x) <
        Real.exp (-∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2) / ((vx t).re - (vy t).re) := by
  obtain ⟨t, ht, hk⟩ := N9_2Path.approach_koebe hg hW hW0 hx hh1 hc
  refine ⟨t, ht, fun y vx vy hy0 hyx hvx hvy => ?_⟩
  have hk' := hk y vx vy hy0 hyx hvx hvy
  have hcont := N9_2Track.continuous_realDriver hW
  have hW0' := N9_2Track.realDriver_zero hW0
  have Fx := fwdSol_of_isForwardSol hcont t.2 hvx
  have Fy := fwdSol_of_isForwardSol hcont t.2 hvy
  have hD : 0 < (vx t).re - (vy t).re := sub_pos.2 (FwdSol.lt hcont hW0' t.2 Fy Fx hyx)
  have hE := Real.exp_pos (∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2)
  rw [Real.exp_neg, div_lt_div_iff₀ (mul_pos hh0 hx) hD]
  rw [inv_mul_eq_div, lt_div_iff₀ hE]
  nlinarith

end IGBlueprint.Lib.N9_2Flow
