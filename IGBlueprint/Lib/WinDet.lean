import IGBlueprint.Lib.RadCoverE
import IGBlueprint.Lib.GapPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

/-! # The canonical Schramm–Wilson window of a driver path

For a continuous driver `w`, the relative pole angle `Y = θ - w` solves
`Y = y₀ - (w - w 0) + ∫ cot(Y/2)`. With the cotangent clamped at level `ε` this is
`GapPath.pathSol`, defined for every path. `Ap`, `Cp` and `up` are the chart parameters and the clock,
given by explicit integrals of `Zp = cot(clamp Y / 2)`. While `Y` stays in `[ε, 2π - ε]` they form a
Schramm–Wilson window (`isWindow_of_inside`). Every pole path with clearance on `[0, T]` is
the canonical one for small `ε` (`eq_Yp_of_pole`). -/

namespace IGBlueprint.Lib.WinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.GapPath

/-- The relative pole angle, clamped at level `ε`. -/
def Yp (ε y0 : ℝ) (w : ℝ → ℝ) : ℝ → ℝ := pathSol (gDrift 1 0 ε) y0 (fun r => -(w r - w 0))

/-- The clamped Cayley coordinate `cot(clamp Y / 2)`. -/
def Zp (ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ := gDrift 1 0 ε (Yp ε y0 w r)

/-- The chart scale. -/
def Ap (A0 ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  A0 * Real.exp (-(1 / 2) * ∫ v in (0 : ℝ)..r, (Zp ε y0 w v ^ 2 + 1))

/-- The chart translation. -/
def Cp (A0 ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(A0 * Zp ε y0 w 0) -
    (1 / 2) * ∫ v in (0 : ℝ)..r, Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v

/-- The chordal clock. -/
def up (A0 ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..r, Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / 4

/-- The pole angle. -/
def θp (x ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ := w r + Yp ε y0 w r + (x - w 0 - y0)

variable {ε y0 A0 x : ℝ} {w : ℝ → ℝ}

theorem admissible_one (hε : 0 < ε) (hεπ : ε < π) : Admissible (gDrift 1 0 ε) :=
  admissible_gDrift zero_le_one hε hεπ

theorem continuous_gDrift_one (hε : 0 < ε) (hεπ : ε < π) : Continuous (gDrift 1 0 ε) :=
  continuous_gDrift zero_le_one hε hεπ

theorem continuous_shift (hw : Continuous w) : Continuous fun r => -(w r - w 0) :=
  (hw.sub continuous_const).neg

theorem continuousOn_Yp (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Yp ε y0 w) (Icc 0 T) :=
  continuousOn_pathSol (admissible_one hε hεπ) (continuous_shift hw) hT

theorem continuousOn_Zp (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Zp ε y0 w) (Icc 0 T) :=
  (continuous_gDrift_one hε hεπ).comp_continuousOn (continuousOn_Yp hw hε hεπ hT)

theorem Yp_zero (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) : Yp ε y0 w 0 = y0 := by
  rw [Yp, pathSol, uncSol_zero (admissible_one hε hεπ) (continuous_shift hw)]
  simp

/-- The pole angle is `uncSol` plus a constant, hence differentiable. -/
theorem θp_eq (x : ℝ) (r : ℝ) :
    θp x ε y0 w r = uncSol (gDrift 1 0 ε) y0 (fun r => -(w r - w 0)) r + (x - y0) := by
  simp only [θp, Yp, pathSol]; ring

theorem hasDerivWithinAt_θp (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (θp x ε y0 w) (Zp ε y0 w r) (Icc 0 T) r := by
  have h := uncSol_hasDerivWithinAt (x := y0) (admissible_one hε hεπ) (continuous_shift hw) hT r hr
  have e : θp x ε y0 w = fun r => uncSol (gDrift 1 0 ε) y0 (fun r => -(w r - w 0)) r + (x - y0) :=
    funext fun r => θp_eq x r
  rw [e]
  exact h.add_const _

theorem θp_zero (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) : θp x ε y0 w 0 = x := by
  simp only [θp, Yp_zero hw hε hεπ]; ring

theorem θp_sub (x : ℝ) (r : ℝ) : θp x ε y0 w r - w r = Yp ε y0 w r + (x - w 0 - y0) := by
  simp only [θp]; ring

/-! ### The cotangent is `π`-periodic in the half angle -/

theorem cot_add_int_mul_pi (a : ℝ) (k : ℤ) : Real.cot (a + k * π) = Real.cot a := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_pi,
    Real.cos_add_int_mul_pi]
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, one_mul, one_mul]
  · rw [h.neg_one_zpow, neg_one_mul, neg_one_mul, neg_div_neg_eq]

theorem sin_add_int_mul_pi_ne {a : ℝ} (k : ℤ) : Real.sin (a + k * π) ≠ 0 ↔ Real.sin a ≠ 0 := by
  rw [Real.sin_add_int_mul_pi]
  constructor
  · intro h h0; rw [h0, mul_zero] at h; exact h rfl
  · intro h; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) h

theorem half_add (y : ℝ) (k : ℤ) : (y + 2 * π * k) / 2 = y / 2 + k * π := by ring

/-! ### The window on the inside event -/

theorem zc_eq_of_inside {W : Angle} (hwW : ∀ r, 0 ≤ r → w r = W r.toNNReal) {k : ℤ}
    (hk : x - w 0 - y0 = 2 * π * k) {r : ℝ} (hr : 0 ≤ r)
    (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    zc (θp x ε y0 w) W r = Zp ε y0 w r := by
  rw [zc, ← hwW r hr, θp_sub, hk, half_add, cot_add_int_mul_pi, Zp, gDrift_of_mem hin]
  ring

theorem sin_ne_of_inside {W : Angle} (hwW : ∀ r, 0 ≤ r → w r = W r.toNNReal) {k : ℤ}
    (hk : x - w 0 - y0 = 2 * π * k) (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r)
    (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    Real.sin ((θp x ε y0 w r - W r.toNNReal) / 2) ≠ 0 := by
  rw [← hwW r hr, θp_sub, hk, half_add, sin_add_int_mul_pi_ne]
  have hpi := Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hin.1]) (by linarith [hin.2])).ne'

theorem continuousOn_Ap (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Ap A0 ε y0 w) (Icc 0 T) := by
  have hf : ContinuousOn (fun v => Zp ε y0 w v ^ 2 + 1) (Icc 0 T) :=
    ((continuousOn_Zp hw hε hεπ hT).pow 2).add continuousOn_const
  have hI : ContinuousOn (fun r => ∫ v in (0 : ℝ)..r, (Zp ε y0 w v ^ 2 + 1)) (Icc 0 T) :=
    fun r hr => (GapPath.hasDerivWithinAt_integral_Icc hf hr).continuousWithinAt
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul hI))

theorem hasDerivWithinAt_Ap (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (Ap A0 ε y0 w) (-(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) / 2)
      (Icc 0 T) r := by
  have hf : ContinuousOn (fun v => Zp ε y0 w v ^ 2 + 1) (Icc 0 T) :=
    ((continuousOn_Zp hw hε hεπ hT).pow 2).add continuousOn_const
  have hI := GapPath.hasDerivWithinAt_integral_Icc hf hr
  have h := ((hI.const_mul (-(1 / 2))).exp).const_mul A0
  refine h.congr_deriv ?_
  simp only [Ap]; ring

theorem hasDerivWithinAt_Cp (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (Cp A0 ε y0 w)
      (-(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) * Zp ε y0 w r / 2) (Icc 0 T) r := by
  have hZ := continuousOn_Zp (y0 := y0) hw hε hεπ hT
  have hf : ContinuousOn (fun v => Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v)
      (Icc 0 T) :=
    ((continuousOn_Ap hw hε hεπ hT).mul ((hZ.pow 2).add continuousOn_const)).mul hZ
  have h := ((GapPath.hasDerivWithinAt_integral_Icc hf hr).const_mul (1 / 2)).const_sub
    (-(A0 * Zp ε y0 w 0))
  refine h.congr_deriv ?_
  ring

theorem hasDerivWithinAt_up (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (up A0 ε y0 w)
      (Ap A0 ε y0 w r ^ 2 * (Zp ε y0 w r ^ 2 + 1) ^ 2 / 4) (Icc 0 T) r := by
  have hZ := continuousOn_Zp (y0 := y0) hw hε hεπ hT
  have hf : ContinuousOn (fun v => Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / 4)
      (Icc 0 T) :=
    (((continuousOn_Ap hw hε hεπ hT).pow 2).mul (((hZ.pow 2).add continuousOn_const).pow 2)).div_const
      4
  exact GapPath.hasDerivWithinAt_integral_Icc hf hr

theorem Ap_zero : Ap A0 ε y0 w 0 = A0 := by simp [Ap]

theorem Cp_zero : Cp A0 ε y0 w 0 = -(A0 * Zp ε y0 w 0) := by simp [Cp]

theorem Ap_pos (hA0 : 0 < A0) (r : ℝ) : 0 < Ap A0 ε y0 w r :=
  mul_pos hA0 (Real.exp_pos _)

/-- **The canonical window.** While the clamped pole keeps clearance `ε` on `[0, T]`, the pole
angle, chart parameters and clock form a Schramm–Wilson window. -/
theorem isWindow_of_inside {W : Angle} (hW : Continuous W) (hw : Continuous w)
    (hwW : ∀ r, 0 ≤ r → w r = W r.toNNReal) {k : ℤ} (hk : x - w 0 - y0 = 2 * π * k)
    (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0) {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ r ∈ Icc 0 T, Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    IsWindow W T (θp x ε y0 w) (Ap A0 ε y0 w) (Cp A0 ε y0 w) (up A0 ε y0 w) := by
  have hz : ∀ r ∈ Icc 0 T, zc (θp x ε y0 w) W r = Zp ε y0 w r := fun r hr =>
    zc_eq_of_inside hwW hk hr.1 (hin r hr)
  refine ⟨hT, (hW.comp continuous_real_toNNReal).continuousOn, fun r hr => ?_, fun r hr => ?_,
    fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have := hz r hr
    rw [zc] at this
    rw [this]
    exact hasDerivWithinAt_θp hw hε hεπ hT hr
  · exact sin_ne_of_inside hwW hk hε hr.1 (hin r hr)
  · rw [hz r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
  · rw [hz r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
  · rw [udot, hz r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  · simp [up]

/-! ### Pole uniqueness -/

/-- A continuous half angle avoiding the zeros of `sin` stays in one interval `(kπ, (k+1)π)`. -/
theorem exists_int_strip {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hs : ∀ r ∈ Icc 0 T, Real.sin (g r) ≠ 0) :
    ∃ k : ℤ, ∀ r ∈ Icc 0 T, k * π < g r ∧ g r < (k + 1) * π := by
  have hpi := Real.pi_pos
  set k : ℤ := ⌊g 0 / π⌋ with hk
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hk1 : (k : ℝ) * π ≤ g 0 := by
    have := Int.floor_le (g 0 / π)
    rw [le_div_iff₀ hpi] at this; exact this
  have hk2 : g 0 < (k + 1) * π := by
    have := Int.lt_floor_add_one (g 0 / π)
    rw [div_lt_iff₀ hpi] at this; exact this
  have hnz : ∀ j : ℤ, ∀ r ∈ Icc 0 T, g r ≠ j * π := fun j r hr he =>
    hs r hr (by rw [he, Real.sin_int_mul_pi])
  have hk1' : (k : ℝ) * π < g 0 := lt_of_le_of_ne hk1 (fun he => hnz k 0 h0 he.symm)
  have hpc : IsPreconnected (Icc (0 : ℝ) T) := isPreconnected_Icc
  refine ⟨k, fun r hr => ⟨?_, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨c, hc, hce⟩ := hpc.intermediate_value hr h0 hg ⟨hc, hk1'.le⟩
    exact hnz k c hc hce
  · by_contra hc
    push_neg at hc
    obtain ⟨c, hc, hce⟩ := hpc.intermediate_value h0 hr hg ⟨hk2.le, hc⟩
    exact hnz (k + 1) c hc (by rw [hce]; push_cast; ring)

/-- A positive continuous function on `[0, T]` has a positive lower bound `1/(n+1)`. -/
theorem exists_nat_lower {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn h (Icc 0 T))
    (hp : ∀ r ∈ Icc 0 T, 0 < h r) : ∃ n : ℕ, ∀ r ∈ Icc 0 T, 1 / ((n : ℝ) + 1) < h r := by
  obtain ⟨r0, hr0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hp r0 hr0)
  exact ⟨n, fun r hr => hn.trans_le (hmin hr)⟩

/-- **Pole uniqueness.** A pole path with clearance on `[0, T]` is the canonical pole `θp` for
some clamp level `1/(n+1)` and winding `k`, and the canonical relative pole keeps that clearance. -/
theorem pole_canon (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) {θ : ℝ → ℝ} (h0 : θ 0 = x)
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - w r) / 2)) (Icc 0 T) r)
    (hs : ∀ r ∈ Icc 0 T, Real.sin ((θ r - w r) / 2) ≠ 0) :
    ∃ k : ℤ, ∃ n : ℕ, ∀ r ∈ Icc 0 T,
      θ r = θp x (1 / ((n : ℝ) + 1) / 4) (x - w 0 - 2 * π * k) w r ∧
      Yp (1 / ((n : ℝ) + 1) / 4) (x - w 0 - 2 * π * k) w r
        ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1)) := by
  have hpi := Real.pi_pos
  have hθc : ContinuousOn θ (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hgc : ContinuousOn (fun r => (θ r - w r) / 2) (Icc 0 T) :=
    (hθc.sub hw.continuousOn).div_const 2
  obtain ⟨k, hk⟩ := exists_int_strip hT hgc hs
  set Y : ℝ → ℝ := fun r => θ r - w r - 2 * π * k with hY
  have hYin : ∀ r ∈ Icc 0 T, 0 < Y r ∧ Y r < 2 * π := fun r hr => by
    have := hk r hr
    simp only [hY]
    constructor <;> nlinarith [this.1, this.2]
  have hYc : ContinuousOn Y (Icc 0 T) := (hθc.sub hw.continuousOn).sub continuousOn_const
  obtain ⟨n, hn⟩ := exists_nat_lower (h := fun r => min (Y r) (2 * π - Y r)) hT
    (hYc.inf (continuousOn_const.sub hYc))
    (fun r hr => lt_min (hYin r hr).1 (by linarith [(hYin r hr).2]))
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hεπ : ε < π := hε1.trans_lt (by linarith [Real.pi_gt_three])
  have hYε : ∀ r ∈ Icc 0 T, Y r ∈ Icc ε (2 * π - ε) := fun r hr => by
    have := hn r hr
    exact ⟨(this.trans_le (min_le_left _ _)).le, by linarith [this.trans_le (min_le_right _ _)]⟩
  set y0 := x - w 0 - 2 * π * k with hy0
  set εc : ℝ := ε / 4 with hεc
  have hεc0 : 0 < εc := by positivity
  have hεcπ : εc < π := by linarith
  have hYεc : ∀ r ∈ Icc 0 T, Y r ∈ Icc εc (2 * π - εc) := fun r hr =>
    ⟨by linarith [(hYε r hr).1], by linarith [(hYε r hr).2]⟩
  -- the unconstrained part
  set V : ℝ → ℝ := fun r => θ r - w 0 - 2 * π * k with hV
  have hV0 : V 0 = y0 := by simp only [hV, hy0, h0]
  have hVd : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt V
      (gDrift 1 0 εc (V r + (fun r => -(w r - w 0)) r)) (Icc 0 T) r := by
    intro r hr
    have e1 : V r + (fun r => -(w r - w 0)) r = Y r := by simp only [hV, hY]; ring
    rw [e1, gDrift_of_mem (hYεc r hr)]
    have e2 : Real.cot ((θ r - w r) / 2) = 1 * Real.cot (Y r / 2) - 0 := by
      have : (θ r - w r) / 2 = Y r / 2 + k * π := by simp only [hY]; ring
      rw [this, cot_add_int_mul_pi]; ring
    rw [← e2]
    exact ((hd r hr).sub_const (w 0)).sub_const (2 * π * k)
  have hU := uncSol_eq_of_sol (admissible_one hεc0 hεcπ) (continuous_shift hw) hV0 hVd
  refine ⟨k, n, fun r hr => ?_⟩
  have hYp : Yp εc y0 w r = Y r := by
    rw [Yp, pathSol, hU r hr]; simp only [hV, hY]; ring
  refine ⟨?_, by rw [hYp]; exact hYε r hr⟩
  rw [θp, hYp]; simp only [hY]; ring

end IGBlueprint.Lib.WinDet
