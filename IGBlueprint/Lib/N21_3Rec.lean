import IGBlueprint.Lib.N21_3Drift

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Interval

/-! # Node 21.3: the separator is an explicit limit of functionals of the driver

IG.tex 9300-9311: "Starting with fixed gap at `-n` instead gives a function of the driver with error
at most `2π e^{-(t+n)/2}` by (contract)." For an arbitrary continuous driver the passive equation
need not have a solution from a fixed gap, so we start the regularized equation (`sDrift`) from `π`
at the cut `u - n`. Against a true passive separator `X`:

* the regularized solution from `X(u-n)` is within `∫|sDrift - cot|(X)` of `X` (antitone
  comparison), which tends to `0` as the regularization is removed (dominated convergence);
* the regularized solutions from `π` and from `X(u-n)` contract at rate `1/2` (`abs_sub_le_exp`).

Hence `X u = limsup_n limsup_k (regularized solution from π at u-n, level k, read at u)`
(`recover_eq`), a deterministic statement. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib.GapPath

/-! ### Comparison lemmas -/

/-- Antitone comparison when the second drift is only integrable along the second path. -/
theorem abs_sub_le_of_antitone' {b₁ b₂ : ℝ → ℝ} {x : ℝ} {w : ℝ → ℝ} (hb₁ : Antitone b₁)
    (hc₁ : Continuous b₁) {T : ℝ} {X Y : ℝ → ℝ} (hXc : ContinuousOn X (Icc 0 T))
    (hYc : ContinuousOn Y (Icc 0 T)) (h2 : IntervalIntegrable (fun s => b₂ (Y s)) volume 0 T)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, X t = x + w t + ∫ s in (0 : ℝ)..t, b₁ (X s))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = x + w t + ∫ s in (0 : ℝ)..t, b₂ (Y s)) :
    ∀ t ∈ Icc (0 : ℝ) T, |X t - Y t| ≤ ∫ s in (0 : ℝ)..t, |b₁ (Y s) - b₂ (Y s)| := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : IntervalIntegrable (fun s => b₁ (X s)) volume 0 T :=
    (hc₁.comp_continuousOn hXc).intervalIntegrable_of_Icc hT
  have h1Y : IntervalIntegrable (fun s => b₁ (Y s)) volume 0 T :=
    (hc₁.comp_continuousOn hYc).intervalIntegrable_of_Icc hT
  have he : IntervalIntegrable (fun s => |b₁ (Y s) - b₂ (Y s)|) volume 0 T := (h1Y.sub h2).abs
  have hsub : ∀ u ∈ Icc (0 : ℝ) T, ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 T →
      IntervalIntegrable f volume 0 u := fun u hu f hf => hf.mono_set (by
    rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
  set E : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, |b₁ (Y s) - b₂ (Y s)|
  have hEc : ContinuousOn E (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => |b₁ (Y s) - b₂ (Y s)|) (a := 0) (b := T)
      (by rw [← intervalIntegrable_iff']; exact he)
    rwa [uIcc_of_le hT] at this
  have hE0 : E 0 = 0 := by simp [E]
  have hE0' : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ E u := fun u hu =>
    intervalIntegral.integral_nonneg hu.1 fun _ _ => abs_nonneg _
  have hdiff : ∀ u ∈ Icc (0 : ℝ) T,
      X u - Y u = ∫ s in (0 : ℝ)..u, (b₁ (X s) - b₂ (Y s)) := by
    intro u hu
    rw [hX u hu, hY u hu, intervalIntegral.integral_sub (hsub u hu _ h1) (hsub u hu _ h2)]
    ring
  have hup := InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => X u - Y u) (Y := E)
    (f := fun s => b₁ (X s) - b₂ (Y s)) (h := fun s => |b₁ (Y s) - b₂ (Y s)|)
    (hXc.sub hYc) hEc (h1.sub h2) he
    (by show X 0 - Y 0 ≤ E 0; rw [hdiff 0 ⟨le_rfl, hT⟩, hE0]; simp)
    (fun u hu => by
      show X u - Y u - E u = X 0 - Y 0 - E 0 + ∫ s in (0 : ℝ)..u,
        (b₁ (X s) - b₂ (Y s) - |b₁ (Y s) - b₂ (Y s)|)
      rw [hdiff u hu, hdiff 0 ⟨le_rfl, hT⟩, hE0, intervalIntegral.integral_same,
        intervalIntegral.integral_sub (hsub u hu _ (h1.sub h2)) (hsub u hu _ he)]
      ring)
    (Eventually.of_forall fun s hs hlt => by
      have hpos : Y s < X s := by linarith [hE0' s hs]
      have := hb₁ hpos.le
      linarith [le_abs_self (b₁ (Y s) - b₂ (Y s))])
  have hdn := InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => Y u - X u) (Y := E)
    (f := fun s => b₂ (Y s) - b₁ (X s)) (h := fun s => |b₁ (Y s) - b₂ (Y s)|)
    (hYc.sub hXc) hEc (h2.sub h1) he
    (by show Y 0 - X 0 ≤ E 0; have := hdiff 0 ⟨le_rfl, hT⟩; rw [hE0]; simp at this; linarith)
    (fun u hu => by
      show Y u - X u - E u = Y 0 - X 0 - E 0 + ∫ s in (0 : ℝ)..u,
        (b₂ (Y s) - b₁ (X s) - |b₁ (Y s) - b₂ (Y s)|)
      have h0 := hdiff 0 ⟨le_rfl, hT⟩
      simp only [intervalIntegral.integral_same] at h0
      have hu' : Y u - X u = ∫ s in (0 : ℝ)..u, (b₂ (Y s) - b₁ (X s)) := by
        rw [hX u hu, hY u hu, intervalIntegral.integral_sub (hsub u hu _ h2) (hsub u hu _ h1)]
        ring
      rw [hu', show Y 0 - X 0 = 0 by linarith, hE0,
        intervalIntegral.integral_sub (hsub u hu _ (h2.sub h1)) (hsub u hu _ he)]
      ring)
    (Eventually.of_forall fun s hs hlt => by
      have hpos : X s < Y s := by linarith [hE0' s hs]
      have := hb₁ hpos.le
      linarith [neg_abs_le (b₁ (Y s) - b₂ (Y s))])
  have a1 := hup t ht
  have a2 := hdn t ht
  rw [abs_le]; constructor <;> linarith

/-- Exponential contraction of two solutions with the same driver and a drift that is strongly
decreasing along them. -/
theorem abs_sub_le_exp {b : ℝ → ℝ} (hb : Continuous b) {w : ℝ → ℝ} {T κ x y : ℝ} (hκ : 0 ≤ κ)
    {Z Y : ℝ → ℝ} (hZc : ContinuousOn Z (Icc 0 T)) (hYc : ContinuousOn Y (Icc 0 T))
    (hZ : ∀ t ∈ Icc (0 : ℝ) T, Z t = x + w t + ∫ s in (0 : ℝ)..t, b (Z s))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = y + w t + ∫ s in (0 : ℝ)..t, b (Y s))
    (hs : ∀ s ∈ Icc (0 : ℝ) T, (b (Z s) - b (Y s)) * (Z s - Y s) ≤ -κ * (Z s - Y s) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, |Z t - Y t| ≤ Real.exp (-κ * t) * |x - y| := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set g : ℝ → ℝ := fun s => b (Z s) - b (Y s)
  have hgc : ContinuousOn g (Icc 0 T) := (hb.comp_continuousOn hZc).sub (hb.comp_continuousOn hYc)
  set D : ℝ → ℝ := fun u => (x - y) + ∫ s in (0 : ℝ)..u, g s
  have hsub : ∀ u ∈ Icc (0 : ℝ) T, ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) →
      IntervalIntegrable f volume 0 u := fun u hu f hf =>
    (hf.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have hD : ∀ u ∈ Icc (0 : ℝ) T, Z u - Y u = D u := by
    intro u hu
    rw [hZ u hu, hY u hu]
    simp only [D, g]
    rw [intervalIntegral.integral_sub (hsub u hu (fun s => b (Z s)) (hb.comp_continuousOn hZc))
      (hsub u hu (fun s => b (Y s)) (hb.comp_continuousOn hYc))]
    ring
  have hDd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt D (g u) (Icc 0 T) u := fun u hu =>
    (hasDerivWithinAt_integral_Icc hgc hu).const_add _
  set F : ℝ → ℝ := fun u => Real.exp (2 * κ * u) * (D u * D u)
  have hFd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt F
      (Real.exp (2 * κ * u) * (2 * κ) * (D u * D u) + Real.exp (2 * κ * u) *
        (g u * D u + D u * g u)) (Icc 0 T) u := by
    intro u hu
    have h1 : HasDerivWithinAt (fun u => Real.exp (2 * κ * u)) (Real.exp (2 * κ * u) * (2 * κ))
        (Icc 0 T) u := by
      have := ((hasDerivAt_id u).const_mul (2 * κ)).exp
      simpa using this.hasDerivWithinAt
    exact h1.mul ((hDd u hu).mul (hDd u hu))
  have hFc : ContinuousOn F (Icc 0 T) := fun u hu => (hFd u hu).continuousWithinAt
  have hanti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hFc (f' := fun u =>
      Real.exp (2 * κ * u) * (2 * κ) * (D u * D u) + Real.exp (2 * κ * u) *
        (g u * D u + D u * g u))
      (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hFd u (Ioo_subset_Icc_self hu)).mono interior_subset
    · rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      have h := hs u hu'
      rw [hD u hu'] at h
      simp only [g] at h ⊢
      have he := Real.exp_pos (2 * κ * u)
      nlinarith
  have hF := hanti ⟨le_rfl, hT⟩ ht ht.1
  simp only [F, mul_zero, Real.exp_zero, one_mul] at hF
  have hD0 : D 0 = x - y := by simp [D]
  rw [hD0] at hF
  have hprod : Real.exp (-κ * t) * Real.exp (-κ * t) * Real.exp (2 * κ * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
  have hsq : (Z t - Y t) ^ 2 ≤ (Real.exp (-κ * t) * |x - y|) ^ 2 := by
    rw [hD t ht, mul_pow, sq_abs]
    have he := Real.exp_pos (2 * κ * t)
    have hm : Real.exp (-κ * t) ^ 2 * (Real.exp (2 * κ * t) * (D t * D t)) ≤
        Real.exp (-κ * t) ^ 2 * (x - y) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    calc D t ^ 2 = Real.exp (-κ * t) ^ 2 * (Real.exp (2 * κ * t) * (D t * D t)) := by
          linear_combination (-(D t * D t)) * hprod
      _ ≤ _ := hm
  have h0 : 0 ≤ Real.exp (-κ * t) * |x - y| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h0] at this

theorem antitone_mul_le {b : ℝ → ℝ} (hb : Antitone b) (y z : ℝ) :
    (b y - b z) * (y - z) ≤ -0 * (y - z) ^ 2 := by
  rcases le_total y z with h | h
  · have := hb h; nlinarith
  · have := hb h; nlinarith

/-! ### One window -/

/-- On a window of length `T`, the regularized solution from `π` is within
`π e^{-T/2} + ∫|sDrift - cot|(Y)` of a true passive solution `Y`, once that integral is at most one. -/
theorem window_bound {ε L : ℝ} (hε : 0 < ε) (hεπ : ε < π) (hL : 2 * π ≤ L) {w : ℝ → ℝ}
    (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → ℝ} (hYc : ContinuousOn Y (Icc 0 T))
    (hYm : ∀ s ∈ Icc (0 : ℝ) T, Y s ∈ Icc 0 (2 * π))
    (hYi : IntervalIntegrable (fun s => Real.cot (Y s / 2)) volume 0 T)
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = Y 0 + w t + ∫ s in (0 : ℝ)..t, Real.cot (Y s / 2))
    (hE : ∫ s in (0 : ℝ)..T, |sDrift ε L (Y s) - Real.cot (Y s / 2)| ≤ 1) :
    |pathSol (sDrift ε L) π w T - Y T| ≤
      π * Real.exp (-(1 / 2) * T) + ∫ s in (0 : ℝ)..T, |sDrift ε L (Y s) - Real.cot (Y s / 2)| := by
  have hpi := Real.pi_gt_three
  have hadm := admissible_sDrift (L := L) (by linarith) hε hεπ
  have hbc : Continuous (sDrift ε L) := continuous_sDrift hε hεπ
  set b := sDrift ε L with hbdef
  set Xh := pathSol b (Y 0) w
  set Z := pathSol b π w
  have hXh : ∀ t ∈ Icc (0 : ℝ) T, Xh t = Y 0 + w t + ∫ s in (0 : ℝ)..t, b (Xh s) :=
    fun t ht => pathSol_eq hadm hw ht.1
  have hZ : ∀ t ∈ Icc (0 : ℝ) T, Z t = π + w t + ∫ s in (0 : ℝ)..t, b (Z s) :=
    fun t ht => pathSol_eq hadm hw ht.1
  have hXhc : ContinuousOn Xh (Icc 0 T) := continuousOn_pathSol hadm hw hT
  have hZc : ContinuousOn Z (Icc 0 T) := continuousOn_pathSol hadm hw hT
  have hint : IntervalIntegrable (fun s => |b (Y s) - Real.cot (Y s / 2)|) volume 0 T :=
    (((hbc.comp_continuousOn hYc).intervalIntegrable_of_Icc hT).sub hYi).abs
  have hB := abs_sub_le_of_antitone' (b₂ := fun y => Real.cot (y / 2))
    (antitone_sDrift hε hεπ.le) hbc hXhc hYc hYi hXh hY
  have hBT : ∀ t ∈ Icc (0 : ℝ) T, |Xh t - Y t| ≤
      ∫ s in (0 : ℝ)..T, |b (Y s) - Real.cot (Y s / 2)| := by
    intro t ht
    refine (hB t ht).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => abs_nonneg _) hint
  have hY0 := hYm 0 ⟨le_rfl, hT⟩
  have hd0 : |π - Y 0| ≤ π := by rw [abs_le]; constructor <;> linarith [hY0.1, hY0.2]
  have hweak := abs_sub_le_exp hbc le_rfl hZc hXhc hZ hXh
    (fun s _ => antitone_mul_le (antitone_sDrift hε hεπ.le) _ _)
  have hbox : ∀ s ∈ Icc (0 : ℝ) T, Z s ∈ Icc (-L) (2 * π + L) ∧ Xh s ∈ Icc (-L) (2 * π + L) := by
    intro s hs
    have h1 := hBT s hs
    have h2 := hweak s hs
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at h2
    have hYs := hYm s hs
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith [h1.1, h2.1, hYs.1], by linarith [h1.2, h2.2, hYs.2]⟩,
      ⟨by linarith [h1.1, hYs.1], by linarith [h1.2, hYs.2]⟩⟩
  have hstrong := abs_sub_le_exp hbc (by norm_num : (0 : ℝ) ≤ 1 / 2) hZc hXhc hZ hXh
    (fun s hs => sDrift_strong hε hεπ (hbox s hs).1 (hbox s hs).2)
  have hT' : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have a1 := hstrong T hT'
  have a2 := hBT T hT'
  calc |Z T - Y T| ≤ |Z T - Xh T| + |Xh T - Y T| := abs_sub_le _ _ _
    _ ≤ Real.exp (-(1 / 2) * T) * π + ∫ s in (0 : ℝ)..T, |b (Y s) - Real.cot (Y s / 2)| := by
        have := mul_le_mul_of_nonneg_left hd0 (Real.exp_pos (-(1 / 2) * T)).le
        linarith
    _ = _ := by ring

/-- Removing the regularization: dominated convergence. -/
theorem tendsto_window_err {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → ℝ} (hYc : ContinuousOn Y (Icc 0 T))
    (hYi : IntervalIntegrable (fun s => Real.cot (Y s / 2)) volume 0 T)
    (hae : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → Y s ∈ Ioo 0 (2 * π)) {L : ℝ} (hL : 0 ≤ L)
    {εs : ℕ → ℝ} (h0 : ∀ k, 0 < εs k) (h1 : ∀ k, εs k < π) (hlim : Tendsto εs atTop (𝓝 0)) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..T, |sDrift (εs k) L (Y s) - Real.cot (Y s / 2)|) atTop
      (𝓝 0) := by
  have hI : Ι (0 : ℝ) T = Ioc 0 T := uIoc_of_le hT
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun k s => |sDrift (εs k) L (Y s) - Real.cot (Y s / 2)|) (f := fun _ => (0 : ℝ))
    (l := atTop) (μ := volume) (a := 0) (b := T)
    (fun s => 2 * |Real.cot (Y s / 2)| + 2 * π)
    (Eventually.of_forall fun k => by
      rw [hI]
      have hc : ContinuousOn (fun s => sDrift (εs k) L (Y s)) (Ioc 0 T) :=
        ((continuous_sDrift (h0 k) (h1 k)).comp_continuousOn hYc).mono Ioc_subset_Icc_self
      have hm1 := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hm2 : AEStronglyMeasurable (fun s => Real.cot (Y s / 2)) (volume.restrict (Ioc 0 T)) :=
        hYi.1.aestronglyMeasurable
      exact (hm1.sub hm2).norm)
    (Eventually.of_forall fun k => by
      filter_upwards [hae] with s hs hsI
      rw [hI] at hsI
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_sDrift_sub_le hL (h0 k) (h1 k) (hs (Ioc_subset_Icc_self hsI)))
    (((hYi.abs).const_mul 2).add intervalIntegrable_const)
    (by
      filter_upwards [hae] with s hs hsI
      rw [hI] at hsI
      have hm := hs (Ioc_subset_Icc_self hsI)
      have hpos : 0 < min (Y s) (2 * π - Y s) := lt_min hm.1 (by linarith [hm.2])
      have hev : ∀ᶠ k in atTop, εs k < min (Y s) (2 * π - Y s) :=
        hlim.eventually (gt_mem_nhds hpos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have hmem : Y s ∈ Icc (εs k) (2 * π - εs k) :=
        ⟨(hk.trans_le (min_le_left _ _)).le, by linarith [min_le_right (Y s) (2 * π - Y s)]⟩
      rw [sDrift_of_mem hL (h0 k) hmem, sub_self, abs_zero])
  simpa using h

/-! ### The recovery limit -/

/-- Regularization levels. -/
def epsK (k : ℕ) : ℝ := π / (k + 2)

theorem epsK_pos (k : ℕ) : 0 < epsK k := div_pos Real.pi_pos (by positivity)

theorem epsK_lt (k : ℕ) : epsK k < π := by
  unfold epsK
  rw [div_lt_iff₀ (by positivity)]
  have : (1 : ℝ) < k + 2 := by have := k.cast_nonneg (α := ℝ); linarith
  nlinarith [Real.pi_pos]

theorem tendsto_epsK : Tendsto epsK atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact h.const_div_atTop π

/-- The regularized solution from `π`, driven by the `n`-th driver, at time `n`. -/
def recSeq (wf : ℕ → ℝ → ℝ) (n k : ℕ) : ℝ :=
  pathSol (sDrift (epsK k) (2 * π)) π (wf n) n

/-- The recovered value. -/
def recVal (wf : ℕ → ℝ → ℝ) : ℝ :=
  limsup (fun n => limsup (fun k => recSeq wf n k) atTop) atTop

theorem abs_limsup_sub_le {a : ℕ → ℝ} {c r : ℝ}
    (h : ∀ δ > 0, ∀ᶠ k in atTop, |a k - c| ≤ r + δ) : |limsup a atTop - c| ≤ r := by
  have hb := h 1 one_pos
  have hup : IsBoundedUnder (· ≤ ·) atTop a := ⟨c + (r + 1), eventually_map.2 (hb.mono
    fun k hk => by rw [abs_le] at hk; linarith [hk.2])⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop a := ⟨c - (r + 1), eventually_map.2 (hb.mono
    fun k hk => by rw [abs_le] at hk; linarith [hk.1])⟩
  have h1 : limsup a atTop ≤ c + r := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine Filter.limsup_le_of_le hlo.isCoboundedUnder_flip ?_
    exact (h δ hδ).mono fun k hk => by rw [abs_le] at hk; linarith [hk.2]
  have h2 : c - r ≤ limsup a atTop := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have : c - r - δ ≤ limsup a atTop := Filter.le_limsup_of_frequently_le
      ((h δ hδ).mono fun k hk => by rw [abs_le] at hk; linarith [hk.1]).frequently hup
    linarith
  rw [abs_le]; constructor <;> linarith

/-- The passive equation from a cut, read on a window of real times. -/
theorem passive_window {U X : ℝ → ℝ} {c : ℝ} (hP : PassiveFrom U X c) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s => X (c + s)) (Icc 0 T) ∧
    (∀ s ∈ Icc (0 : ℝ) T, X (c + s) ∈ Icc 0 (2 * π)) ∧
    IntervalIntegrable (fun s => Real.cot (X (c + s) / 2)) volume 0 T ∧
    (∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → X (c + s) ∈ Ioo 0 (2 * π)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, X (c + t) = X c + -(U (c + t) - U c) +
      ∫ s in (0 : ℝ)..t, Real.cot (X (c + s) / 2) := by
  obtain ⟨hGc, -, hall⟩ := hP
  set G : Angle := fun t => X (c + t) with hG
  have key : ∀ s : ℝ, 0 ≤ s → X (c + s) = G s.toNNReal := fun s hs => by
    simp [G, Real.coe_toNNReal _ hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hGc.comp continuous_real_toNNReal).continuousOn.congr fun s hs => key s hs.1
  · intro s hs
    rw [key s hs.1]; exact (hall _).1
  · have h := GapContraction.intervalIntegrable_cot hGc (hall T.toNNReal).2.1
    rw [Real.coe_toNNReal _ hT] at h
    refine h.congr fun s hs => ?_
    rw [uIoc_of_le hT] at hs
    show Real.cot (G s.toNNReal / 2) = Real.cot (X (c + s) / 2)
    rw [key s hs.1.le]
  · have h := (hall T.toNNReal).2.1.1
    rw [Real.coe_toNNReal _ hT, ae_restrict_iff' measurableSet_Icc] at h
    filter_upwards [h] with s hs hsI
    rw [key s hsI.1]; exact hs hsI
  · intro t ht
    have h := (hall t.toNNReal).2.2
    rw [Real.coe_toNNReal _ ht.1] at h
    have hcot : cotInt G t.toNNReal = ∫ s in (0 : ℝ)..t, Real.cot (X (c + s) / 2) := by
      unfold cotInt
      rw [Real.coe_toNNReal _ ht.1]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      show Real.cot (G s.toNNReal / 2) = Real.cot (X (c + s) / 2)
      rw [key s hs.1]
    have h0 : G 0 = X c := by simp [G]
    rw [hcot, h0, ← key t ht.1] at h
    rw [h]
    simp [Real.coe_toNNReal _ ht.1]

/-- **Recovery.** A separator that solves the passive equation from every cut is, at each time `u`,
the double limit `recVal` of regularized solutions driven by the driver increments on
`[u - n, u]`. -/
theorem recover_eq {U X : ℝ → ℝ} (hX : ∀ c, PassiveFrom U X c) (u : ℝ) {wf : ℕ → ℝ → ℝ}
    (hwc : ∀ n, Continuous (wf n))
    (hw : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) n, wf n s = -(U (u - n + s) - U (u - n))) :
    recVal wf = X u := by
  have hn : ∀ n : ℕ, |limsup (fun k => recSeq wf n k) atTop - X u| ≤
      π * Real.exp (-(1 / 2) * (n : ℝ)) := by
    intro n
    apply abs_limsup_sub_le
    intro δ hδ
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨hYc, hYm, hYi, hae, heq⟩ := passive_window (hX (u - n)) hn0
    have hlim := tendsto_window_err hn0 hYc hYi hae (L := 2 * π) (by positivity) epsK_pos epsK_lt
      tendsto_epsK
    filter_upwards [hlim.eventually (Iic_mem_nhds (lt_min one_pos hδ))] with k hk
    have hk' : ∫ s in (0 : ℝ)..n, |sDrift (epsK k) (2 * π) (X (u - n + s)) -
        Real.cot (X (u - n + s) / 2)| ≤ min 1 δ := hk
    have hY' : ∀ t ∈ Icc (0 : ℝ) n, X (u - n + t) = X (u - n + 0) + wf n t +
        ∫ s in (0 : ℝ)..t, Real.cot (X (u - n + s) / 2) := by
      intro t ht
      rw [heq t ht, hw n t ht, add_zero]
    have hwb := window_bound (epsK_pos k) (epsK_lt k) le_rfl (hwc n) hn0 hYc hYm hYi hY'
      (hk'.trans (min_le_left _ _))
    have hu : u - n + n = u := by ring
    rw [hu] at hwb
    show |pathSol (sDrift (epsK k) (2 * π)) π (wf n) n - X u| ≤ _
    linarith [min_le_right (1 : ℝ) δ]
  have h0 : Tendsto (fun n : ℕ => π * Real.exp (-(1 / 2) * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(1 / 2) * (n : ℝ)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).comp
        tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul π
  have ht : Tendsto (fun n => limsup (fun k => recSeq wf n k) atTop) atTop (𝓝 (X u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hn n) h0
  exact ht.limsup_eq

end IGBlueprint.Lib.N21_3
