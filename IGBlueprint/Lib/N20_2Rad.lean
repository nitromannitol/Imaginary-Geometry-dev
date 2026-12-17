import IGBlueprint.Lib.N20_2WinC
import IGBlueprint.Lib.ChartFinC
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Node 20.2: landing in the canonical windows of the radial driver

`LandTraced W g s T x`: every canonical window of `W` from time `s` with pole `x` (as in
`WinDet.CanonTraced`) whose pole lies on the far side of the force point (`g` is the gap from
`s`) is traced by a chordal trace that sits at the chart force point `1` at the first zero of
`sin (g / 2)`. `ae_landTraced` gives it almost surely for the radial construction, from
`ae_landW_event` exactly as `ChartInst.ae_canonTraced` comes from `ChartFinB.ae_canonW`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew IGBlueprint.Lib.ChartInst

/-- **Canonical windows with landing**: the windows of `CanonTraced` with the pole beyond the
force point, normalised by `aOf`, are traced and the trace is at `1` at the first zero of the
gap. -/
def LandTraced (W : Angle) (g : ℝ → ℝ) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ,
    (∀ r ∈ Icc 0 T, Yp (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) r
      ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
    g 0 ∈ Ioo 0 (2 * π) → 0 < Real.sin ((x - wOf W s 0 - 2 * π * k - g 0) / 2) →
    ∃ η : ℝ → ℂ,
      IsLoewnerTraceLT
        (chD (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) T)
        (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) T) η ∧
      ContinuousOn η (Icc 0 (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) T)) ∧
      ∀ r ∈ Icc 0 T, Real.sin (g r / 2) = 0 → (∀ r' ∈ Ico 0 r, Real.sin (g r' / 2) ≠ 0) →
        η (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) r) = 1

section Radial

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- **Landing in the canonical windows of the radial driver**, almost surely, for every window
from `s` (low case `ρ ≤ q/2 − 4`). -/
theorem ae_landTraced (hq : 0 < q) (hρ : -2 < ρ) (hland : RightLanding q ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, LandTraced (radProc q ρ μ w x B ω).W (rp (gS q ρ μ w x B s) ω) s T z := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s (wS q ρ μ w x B s) := fun r =>
    (measurable_wS hBm hBc hρ s r).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s (gS q ρ μ w x B s) := fun r =>
    (measurable_gS hBm hBc hρ s r).stronglyMeasurable
  set cap : ℝ≥0 := T.toNNReal + 1 with hcap
  have hcap0 : 0 < cap := by positivity
  have hTc : T < (cap : ℝ) := by
    rw [hcap, NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]; linarith
  have hε : ∀ n : ℕ, ∀ k : ℤ, 0 < (prmOf z k n).ε := fun n k => by simp only [prmOf]; positivity
  have h1n : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hAll : ∀ k : ℤ, ∀ n m : ℕ, ∀ᵐ ω ∂P,
      ω ∈ EvW (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) Nᶜ m (decide ((0 : ℕ) < 1)) 1 →
      WinHyp.LandW (prmOf z k n) cap (a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s))
        (wS q ρ μ w x B s) (gS q ρ μ w x B s) 1 ω := fun k n m => by
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]; linarith [Real.pi_gt_three, h1n n]
    exact ae_landW_event (𝓗 := 𝓗s) (μ := μ) hq (hε n k) hε4 hρ hland hcap0 hwm
      (continuous_wS hBc hρ s) hgm (continuous_gS hBc hρ s)
      (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) s)
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) s hT) m (decide ((0 : ℕ) < 1)) one_pos
      (fun ω hω => by simpa using hω.2.2.2.1)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun m => hAll k n m,
    hNc] with ω hall hω k n hin hg0 hside
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) s z k n ω
  have h4 : 4 * (1 / ((n : ℝ) + 1) / 4) = 1 / ((n : ℝ) + 1) := by ring
  have hin' : ∀ r ∈ Icc 0 T, Yp (prmOf z k n).ε (y0 (prmOf z k n) (wS q ρ μ w x B s) ω)
      (rp (wS q ρ μ w x B s) ω) r ∈
        Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := fun r hr => by
    rw [hy0, rp_wS]
    show Yp (1 / ((n : ℝ) + 1) / 4) _ _ r ∈
      Icc (4 * (1 / ((n : ℝ) + 1) / 4)) (2 * π - 4 * (1 / ((n : ℝ) + 1) / 4))
    rw [h4]
    exact hin r hr
  have hεπ : (prmOf z k n).ε < π := by
    simp only [prmOf]; linarith [Real.pi_gt_three, h1n n]
  have hy4 : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    rwa [Yp_zero (continuous_wS hBc hρ s) (hε n k) hεπ] at this
  have hyI : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1, hε n k], by linarith [hy4.2, hε n k]⟩
  have hy' : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (prmOf z k n).ε (2 * π - (prmOf z k n).ε) :=
    ⟨by linarith [hy4.1, hε n k], by linarith [hy4.2, hε n k]⟩
  rw [rp_zero] at hg0 hside ⊢
  have hsin : 0 < Real.sin ((y0 (prmOf z k n) (wS q ρ μ w x B s) ω -
      gS q ρ μ w x B s 0 ω) / 2) := by rw [hy0]; exact hside
  have hv := vOf_eq (hε n k) hy' (Ioo_subset_Icc_self hg0) hsin.ne'
  rw [if_pos hg0, if_pos hsin] at hv
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc (aOf_pos (g := gS q ρ μ w x B s 0 ω) hyI)
  have hE : ω ∈ EvW (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s)
      Nᶜ m (decide ((0 : ℕ) < 1)) 1 :=
    ⟨hω, hy4, hm, by simpa using hsin, hv⟩
  obtain ⟨η', h1, h2, h3⟩ := hall k n m hE T hT hTc hin'
  have ha : a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω =
      aOf (z - wOf (radProc q ρ μ w x B ω).W s 0 - 2 * π * k) (gS q ρ μ w x B s 0 ω) := by
    rw [a0F, hy0]
  rw [ha, hy0, rp_wS] at h1 h2 h3
  exact ⟨η', h1, h2, h3⟩

end Radial

section Path

open IGBlueprint.Lib.SW

/-- `cis` is `2π`-periodic. -/
theorem cis_sub_int_mul (z : ℝ) (k : ℤ) : cis (z - 2 * π * k) = cis z := by
  unfold cis
  rw [show ((z - 2 * π * k : ℝ) : ℂ) * Complex.I =
      (z : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The chart value of the force point** at the start of a canonical window: with the scale
`aOf y₀ g₀`, the force point `cis (w₀ + g₀)` is sent to `vOf ε y₀ g₀`. -/
theorem mob_force_eq {A0 ε y0 w0 g0 : ℝ} {w : ℝ → ℝ} (hy : y0 ∈ Icc ε (2 * π - ε))
    (hyw : Yp ε y0 w 0 = y0) (hs : Real.sin ((y0 - g0) / 2) ≠ 0) :
    mob (Ap A0 ε y0 w 0) (Cp A0 ε y0 w 0) (cis (y0 + w0)) (cis (w0 + g0)) =
      (A0 * (Real.cot ((y0 - g0) / 2) - gDrift 1 0 ε y0) : ℝ) := by
  have hs' : Real.sin ((y0 + w0 - (w0 + g0)) / 2) ≠ 0 := by
    rwa [show y0 + w0 - (w0 + g0) = y0 - g0 by ring]
  have hc := cay_cis hs'
  rw [show y0 + w0 - (w0 + g0) = y0 - g0 by ring] at hc
  rw [mob, Ap_zero, Cp_zero, Zp, hyw]
  unfold cay at hc
  rw [hc]
  push_cast
  ring

/-- **Landing of the shifted radial tip at the force point.** Through a canonical window of `W`
from `s` with the pole beyond the force point, a landing trace (`LandTraced`) puts the radial
tip of the shifted driver at the first zero `t` of the gap at the force point `cis (W s + g₀)`. -/
theorem radialTip_eq_force {W : Angle} (hW : Continuous W) {g : ℝ → ℝ} {s : ℝ≥0} {T z : ℝ}
    (hT : 0 ≤ T) (h : LandTraced W g s T z) {θ : ℝ → ℝ} (h0 : θ 0 = z)
    (hd : ∀ r ∈ Icc 0 T,
      HasDerivWithinAt θ (Real.cot ((θ r - shiftW W s r.toNNReal) / 2)) (Icc 0 T) r)
    (hs : ∀ r ∈ Icc 0 T, Real.sin ((θ r - shiftW W s r.toNNReal) / 2) ≠ 0)
    (hg0 : g 0 ∈ Ioo 0 (2 * π))
    (hside : ∀ k : ℤ, z - W s - 2 * π * k ∈ Ioo 0 (2 * π) → g 0 < z - W s - 2 * π * k)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (hz : Real.sin (g t / 2) = 0)
    (hne : ∀ r' ∈ Ico 0 (t : ℝ), Real.sin (g r' / 2) ≠ 0) :
    radialTip (shiftW W s) t = cis (W s + g 0) ∧
      ContinuousOn (radialInv (shiftW W s) t) (closure D) := by
  have hw := continuous_wOf hW s
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf W s) hw hT h0 hd hs
  set ε0 : ℝ := 1 / ((n : ℝ) + 1) with hε0def
  set ε : ℝ := ε0 / 4 with hεdef
  set y0 := z - wOf W s 0 - 2 * π * k with hy0
  have hε0 : 0 < ε0 := by positivity
  have hε01 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hε : 0 < ε := by positivity
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hin0 : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε0 (2 * π - ε0) := fun r hr =>
    (hkn r hr).2
  have hin : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε (2 * π - ε) := fun r hr =>
    ⟨by linarith [(hin0 r hr).1], by linarith [(hin0 r hr).2]⟩
  have hY0 : Yp ε y0 (wOf W s) 0 = y0 := WinDet.Yp_zero hw hε hεπ
  have hyI : y0 ∈ Icc ε (2 * π - ε) := by
    have := hin 0 ⟨le_rfl, hT⟩
    rwa [hY0] at this
  have hws : wOf W s 0 = W s := by
    show W (s + (0 : ℝ).toNNReal) = W s
    rw [Real.toNNReal_zero, add_zero]
  have hyO : y0 ∈ Ioo 0 (2 * π) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  have hgy : g 0 < y0 := by
    have := hside k (by rw [← hws]; exact hyO)
    rw [← hws] at this
    exact this
  have hsin : 0 < Real.sin ((y0 - g 0) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hg0.1, hyO.2])
  obtain ⟨η, hη, hηc, hland⟩ := h k n hin0 hg0 hsin
  set A0 := aOf y0 (g 0) with hA0def
  have hA0 : 0 < A0 := aOf_pos hyO
  have hk : z - wOf W s 0 - y0 = 2 * π * k := by rw [hy0]; ring
  have hwW : ∀ r, 0 ≤ r → wOf W s r = shiftW W s r.toNNReal := fun r _ => rfl
  have hzc : ∀ r ∈ Icc 0 T, zc θ (shiftW W s) r = Zp ε y0 (wOf W s) r := fun r hr => by
    have := zc_eq_of_inside (x := z) hwW hk hr.1 (hin r hr)
    rw [zc] at this ⊢
    rw [(hkn r hr).1]
    exact this
  have hwin : IsWindow (shiftW W s) T θ (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s))
      (up A0 ε y0 (wOf W s)) := by
    refine ⟨hT, hw.continuousOn, hd, hs, fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_, by simp [up]⟩
    · rw [hzc r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
    · rw [hzc r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
    · rw [udot, hzc r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  have hcd : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T = chD A0 ε y0 (wOf W s) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 ε y0 (wOf W s)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hzc _ hmem, chD]
  have hc0 : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T 0 = 0 := by
    rw [hwin.chordDriver_zero, wch, hzc 0 ⟨le_rfl, hT⟩, Ap_zero, Cp_zero]; ring
  -- the pole at time `0` and the force point
  have hθ0 : cis (θ 0) = cis (y0 + W s) := by
    rw [h0, ← cis_sub_int_mul z k]; congr 1; rw [hy0, hws]; ring
  have hmob := mob_force_eq (A0 := A0) (w0 := W s) hyI hY0 hsin.ne'
  have hv := vOf_eq hε hyI (Ioo_subset_Icc_self hg0) hsin.ne'
  rw [if_pos hg0, if_pos hsin] at hv
  rw [show A0 * (Real.cot ((y0 - g 0) / 2) - gDrift 1 0 ε y0) = vOf ε y0 (g 0) from rfl, hv]
    at hmob
  have hp : cis (θ 0) - cis (W s + g 0) ≠ 0 := by
    rw [hθ0, sub_ne_zero]
    intro he
    have hn := norm_cis_sub_cis (w := W s + g 0) (v := y0 + W s)
      (by rw [show (y0 + W s - (W s + g 0)) / 2 = (y0 - g 0) / 2 by ring]; exact hsin.le)
    rw [he, sub_self, norm_zero,
      show (y0 + W s - (W s + g 0)) / 2 = (y0 - g 0) / 2 by ring] at hn
    linarith
  have hη' : IsLoewnerTraceLT (chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ
      (shiftW W s) (up A0 ε y0 (wOf W s)) T) (up A0 ε y0 (wOf W s) T) η := by rw [hcd]; exact hη
  refine ⟨radialTip_eq_of_chord hwin hc0 hη' hηc ht hp ?_,
    hwin.continuousOn_radialInv_closure hc0 hη' hηc ht⟩
  rw [hland t ⟨t.coe_nonneg, ht⟩ hz hne, Ap_zero, Cp_zero, hθ0]
  rw [Ap_zero, Cp_zero] at hmob
  rw [hmob]
  simp

end Path

section Late

open IGBlueprint.Lib.SW

/-- **A late window** (path by path). If the gap `G` (with values in `[0, 2π]`) first vanishes
at `τ > 0`, there are rationals `s < τ < s + T` and `z` and a pole `θ` from `z` on `[0, T]`
for the driver from `s`: the gap stays below `π/4` on `[s, τ]` and the driver moves less than
`π/8`, the pole starts opposite the driver, and the side conditions of `LandTraced` hold. -/
theorem late_window {W : Angle} (hW : Continuous W) {G : ℝ≥0 → ℝ} (hGc : Continuous G)
    (hG : ∀ t, G t ∈ Icc 0 (2 * π)) {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : G τ = 0)
    (hfirst : ∀ t < τ, G t ≠ 0) :
    ∃ s T z : ℚ, ∃ θ : ℝ → ℝ, 0 ≤ s ∧ (s : ℝ) < τ ∧ (0 : ℝ) < T ∧ (τ : ℝ) - s < T ∧
      θ 0 = z ∧
      (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
        (Real.cot ((θ r - shiftW W (s : ℝ).toNNReal r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r) ∧
      (∀ r ∈ Icc 0 (T : ℝ), Real.sin ((θ r - shiftW W (s : ℝ).toNNReal r.toNNReal) / 2) ≠ 0) ∧
      (fun u : ℝ => G ((s : ℝ).toNNReal + u.toNNReal)) 0 ∈ Ioo 0 (2 * π) ∧
      (∀ k : ℤ, (z : ℝ) - W (s : ℝ).toNNReal - 2 * π * k ∈ Ioo 0 (2 * π) →
        (fun u : ℝ => G ((s : ℝ).toNNReal + u.toNNReal)) 0 <
          z - W (s : ℝ).toNNReal - 2 * π * k) ∧
      ∀ r' ∈ Ico 0 ((τ - (s : ℝ).toNNReal : ℝ≥0) : ℝ),
        Real.sin ((fun u : ℝ => G ((s : ℝ).toNNReal + u.toNNReal)) r' / 2) ≠ 0 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun r => W r.toNNReal with hgdef
  have hg : Continuous g := continuous_toNNReal_comp hW
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := τ + 2)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ1, hδ1, hδ1c⟩ := Metric.uniformContinuousOn_iff.1 huc (π / 8) (by positivity)
  obtain ⟨δ2, hδ2, hδ2c⟩ := Metric.tendsto_nhds_nhds.1 (hGc.tendsto τ) (π / 4) (by positivity)
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (show (0 : ℝ) < min δ1 (min 1 (π / 16)) by positivity)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTδ : (T : ℝ) < δ1 := hT2.trans_le (min_le_left _ _)
  have hT1' : (T : ℝ) ≤ 1 := hT2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTπ : (T : ℝ) ≤ π / 16 := hT2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ0
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max 0 ((τ : ℝ) - min (T : ℝ) δ2) < τ by
    rw [max_lt_iff]; exact ⟨hτr, by linarith [lt_min hT0 hδ2]⟩)
  have hs0 : (0 : ℝ) ≤ s := (le_max_left _ _).trans hs1.le
  have hsT : (τ : ℝ) - s < T := by
    linarith [(le_max_right _ _).trans_lt hs1, min_le_left (T : ℝ) δ2]
  have hsδ : (τ : ℝ) - s < δ2 := by
    linarith [(le_max_right _ _).trans_lt hs1, min_le_right (T : ℝ) δ2]
  set s' : ℝ≥0 := (s : ℝ).toNNReal with hs'
  have hs'r : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hs'τ : s' ≤ τ := by rw [← NNReal.coe_le_coe, hs'r]; exact hs2.le
  -- the gap is small on `[s, τ]`
  have hGsmall : ∀ t : ℝ≥0, (s : ℝ) ≤ t → t ≤ τ → G t < π / 4 := fun t h1 h2 => by
    have hd : dist t τ < δ2 := by
      rw [NNReal.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
    have := hδ2c hd
    rw [hτ, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  -- the window driver moves less than `π/8`
  set W' := shiftW W s'
  have hcl : ∀ r ∈ Icc (0 : ℝ) T, |W (s' + r.toNNReal) - W s'| < π / 8 := fun r hr => by
    have e1 : W (s' + r.toNNReal) = g (s + r) := by
      simp only [hgdef]; rw [← hs'r, RadSew.toNNReal_add hr.1]
    have e2 : W s' = g s := rfl
    rw [e1, e2, ← Real.dist_eq]
    refine hδ1c _ ⟨by linarith [hr.1], by linarith [hr.2, hs2]⟩ _ ⟨hs0, by linarith⟩ ?_
    rw [Real.dist_eq, show (s : ℝ) + r - s = r by ring, abs_of_nonneg hr.1]
    linarith [hr.2]
  -- the pole, opposite the driver
  obtain ⟨z, hz1, hz2⟩ := exists_rat_btwn (show W s' - π - π / 8 < W s' - π + π / 8 by linarith)
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0.le hW'c hk (z : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - z| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W' r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have e : W' r.toNNReal - θ r - π =
        (W (s' + r.toNNReal) - W s') + ((W s' - π) - z) + (z - θ r) := by
      simp only [W', shiftW]; ring
    rw [e]
    have hz : |(W s' - π) - z| < π / 8 := by rw [abs_lt]; constructor <;> linarith
    calc |(W (s' + r.toNNReal) - W s') + ((W s' - π) - z) + (z - θ r)|
        ≤ |W (s' + r.toNNReal) - W s'| + |(W s' - π) - z| + |z - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm (z : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W' r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W' r.toNNReal) / 2 = -((W' r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  -- the hypotheses of `radialTip_eq_force`
  have hGs : G s' < π / 4 := hGsmall s' (by rw [hs'r]) hs'τ
  have hGs0 : G s' ≠ 0 := hfirst s' (by rw [← NNReal.coe_lt_coe, hs'r]; exact hs2)
  have hg0 : (fun u : ℝ => G (s' + u.toNNReal)) 0 ∈ Ioo 0 (2 * π) := by
    simp only [Real.toNNReal_zero, add_zero]
    exact ⟨lt_of_le_of_ne (hG s').1 (Ne.symm hGs0), by linarith⟩
  have hside : ∀ k : ℤ, (z : ℝ) - W s' - 2 * π * k ∈ Ioo 0 (2 * π) →
      (fun u : ℝ => G (s' + u.toNNReal)) 0 < z - W s' - 2 * π * k := by
    intro k hk
    simp only [Real.toNNReal_zero, add_zero]
    by_contra hle
    rw [not_lt] at hle
    have h1 : (k : ℝ) < 0 := by nlinarith [hk.1, hle]
    have h2 : (-1 : ℝ) < k := by nlinarith [hk.1, hle]
    have h1' : k < 0 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  set t : ℝ≥0 := τ - s' with htdef
  have htr : (t : ℝ) = τ - s := by rw [htdef, NNReal.coe_sub hs'τ, hs'r]
  have hst : s' + t = τ := add_tsub_cancel_of_le hs'τ
  have hne : ∀ r' ∈ Ico 0 (t : ℝ), Real.sin ((fun u : ℝ => G (s' + u.toNNReal)) r' / 2) ≠ 0 := by
    intro r' hr'
    have hlt : s' + r'.toNNReal < τ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ hr'.1, hs'r]
      linarith [hr'.2]
    have h0 := hfirst _ hlt
    have hsm := hGsmall (s' + r'.toNNReal)
      (by rw [NNReal.coe_add, hs'r]
          linarith [(s' + r'.toNNReal).coe_nonneg, r'.toNNReal.coe_nonneg])
      hlt.le
    have hpos := lt_of_le_of_ne (hG (s' + r'.toNNReal)).1 (Ne.symm h0)
    exact (Real.sin_pos_of_pos_of_lt_pi (by simp only; linarith) (by simp only; linarith)).ne'
  exact ⟨s, T, z, θ, by exact_mod_cast hs0, hs2, hT0, hsT, hθ0, hpole, hsep, hg0, hside, hne⟩

/-- **Landing from a late window** (path by path). If every rational window has landing traces,
the gap `G` (with values in `[0, 2π]`) first vanishes at `τ > 0`, then for some rational `s < τ`
the tip at `τ` is the image under the inverse map at `s` of the force point at `s`. The window
starts close enough to `τ` that the gap stays below `π/4` and the driver moves less than `π/8`;
its pole starts opposite the driver. -/
theorem tip_eq_inv_force {W : Angle} (hW : Continuous W) (hgen : ∀ t, diskGenerated W t)
    {G : ℝ≥0 → ℝ} (hGc : Continuous G)
    (hG : ∀ t, G t ∈ Icc 0 (2 * π))
    (hL : ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
      LandTraced W (fun u => G ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z)
    {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : G τ = 0) (hfirst : ∀ t < τ, G t ≠ 0) :
    ∃ s : ℚ, 0 ≤ s ∧ (s : ℝ) < τ ∧
      radialTip W τ =
        radialInv W (s : ℝ).toNNReal (cis (W (s : ℝ).toNNReal + G (s : ℝ).toNNReal)) := by
  obtain ⟨s, T, z, θ, hs0, hs2, hT0, hsT, hθ0, hpole, hsep, hg0, hside, hne⟩ :=
    late_window hW hGc hG hτ0 hτ hfirst
  have hs0r : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  set s' : ℝ≥0 := (s : ℝ).toNNReal with hs'
  have hs'r : (s' : ℝ) = s := Real.coe_toNNReal _ hs0r
  have hs'τ : s' ≤ τ := by rw [← NNReal.coe_le_coe, hs'r]; exact hs2.le
  set t : ℝ≥0 := τ - s' with htdef
  have htr : (t : ℝ) = τ - s := by rw [htdef, NNReal.coe_sub hs'τ, hs'r]
  have hst : s' + t = τ := add_tsub_cancel_of_le hs'τ
  have hzero : Real.sin ((fun u : ℝ => G (s' + u.toNNReal)) t / 2) = 0 := by
    simp only [Real.toNNReal_coe, hst, hτ, zero_div, Real.sin_zero]
  have hland := radialTip_eq_force hW hT0.le (hL s T z hs0
    (by exact_mod_cast hT0.le)) hθ0 hpole hsep hg0 hside (by rw [htr]; linarith) hzero hne
  obtain ⟨h1, h2⟩ := hland
  refine ⟨s, hs0, hs2, ?_⟩
  have hadd := RadSew.radialTip_add hW (hgen s').1 h2
  rw [hst, h1] at hadd
  rw [hadd]
  simp only [Real.toNNReal_zero, add_zero]
  rfl

end Late

section Assembly

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

/-- **The radial landing data**, almost surely: the gap is continuous with values in `[0, 2π]`,
starts at `π`, and every rational window has landing traces. -/
theorem ae_landData {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hland : RightLanding q ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, Continuous r.oneGap ∧ (∀ t, r.oneGap t ∈ Icc 0 (2 * π)) ∧
      r.oneGap 0 = π ∧ ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
        LandTraced r.W (fun u => r.oneGap ((s : ℝ).toNNReal + u.toNNReal))
          (s : ℝ).toNNReal T z := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hgood := ae_goodE (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact hnull
  have hL : ∀ s T z : ℚ, ∀ᵐ f ∂P, 0 ≤ s → 0 ≤ T →
      LandTraced (radProc q ρ μ w π RadTransfer.canonBM0 f).W
        (fun u => (radProc q ρ μ w π RadTransfer.canonBM0 f).oneGap
          ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z := fun s T z => by
    by_cases hT : (0 : ℝ) ≤ T
    · filter_upwards [ae_landTraced (μ := μ) (w := w) hq hρ hland hx hB
        RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0 (s : ℝ).toNNReal hT z]
        with f hf _ _ using hf
    · exact Eventually.of_forall fun f _ h => absurd (by exact_mod_cast h) hT
  filter_upwards [hgood, hae, ae_all_iff.2 fun s => ae_all_iff.2 fun T => ae_all_iff.2 fun z =>
    hL s T z] with f hg hf hl
  have hc := continuous_radProc (q := q) (μ := μ) (w := w) (x := π)
    RadTransfer.continuous_canonBM0 hρ f
  refine ⟨(hc.2 0).sub hc.1, fun t => ?_, ?_, fun s T z hs hT => hl s T z hs hT⟩
  · have := (gapOn_of_goodE (w := w) hq hρ RadTransfer.continuous_canonBM0 hg 0
      (T := 0) le_rfl).range t
    simpa [ChartProc.rp, gS, Radial.oneGap] using this
  · rw [radProc_of_mem hf, LbFin.oneGap_build]
    exact goodGap_zero (goodGap_of_mem (P := P) (μ := μ) RadTransfer.continuous_canonBM0 hρ hf)
      (RadTransfer.canonBM0_zero f)

/-- **Landing (L) of node 20.2 from the force-point flow and the mirror landing** (low case).
`hD`: while the gap stays in `(0, 2π)` the inverse map takes the force point back to
`cis (w + π)`. `hLeft`: if the gap first leaves `(0, 2π)` at `2π`, the tip is then at
`cis (w + π)` (the mirror image of the landing proved here). -/
theorem ae_landing_of_flow {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρc : ρ ≤ crit q)
    (hland : RightLanding q ρ)
    (hD : ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ s : ℝ≥0, (∀ t ≤ s, r.oneGap t ∈ Ioo 0 (2 * π)) →
      radialInv r.W s (cis (r.W s + r.oneGap s)) = cis (w + π))
    (hLeft : ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ τ : ℝ≥0, r.oneGap τ = 2 * π →
      (∀ t < τ, r.oneGap t ∈ Ioo 0 (2 * π)) → r.tip τ = cis (w + π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t, r.tip t = cis (w + π) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hv := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
  have hav : ρ < avoid q := hρc.trans_lt (crit_lt_avoid q)
  unfold OneRadial at hv
  filter_upwards [hv, ae_W_zero (μ := μ) (w := w) hq hρ, ae_landData (μ := μ) (w := w) hq hρ hland,
    ae_gap_hits_zero (μ := μ) (w := w) hq hρ hav, hD, hLeft]
    with r hr hWW hdat hhit hd hleft
  obtain ⟨hGc, hGr, hG0, hL⟩ := hdat
  obtain ⟨t0, ht0⟩ := hhit
  have hW := hWW.1
  have hgen : ∀ t, diskGenerated r.W t := fun t =>
    hr.2.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  set Z : Set ℝ≥0 := {t | r.oneGap t = 0 ∨ r.oneGap t = 2 * π} with hZ
  have hZc : IsClosed Z :=
    (isClosed_singleton.preimage hGc).union (isClosed_singleton.preimage hGc)
  have hZne : Z.Nonempty := ⟨t0, Or.inl ht0⟩
  set τ := sInf Z with hτdef
  have hτZ : τ ∈ Z := hZc.csInf_mem hZne (OrderBot.bddBelow Z)
  have hbefore : ∀ t < τ, r.oneGap t ∈ Ioo 0 (2 * π) := fun t ht => by
    have hn : t ∉ Z := fun h => absurd (csInf_le (OrderBot.bddBelow Z) h) (not_le.2 ht)
    simp only [hZ, mem_setOf_eq, not_or] at hn
    exact ⟨lt_of_le_of_ne (hGr t).1 (Ne.symm hn.1), lt_of_le_of_ne (hGr t).2 hn.2⟩
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hτZ
    rcases hτZ with h | h <;> rw [hG0] at h <;> linarith [Real.pi_pos]
  rcases hτZ with hz | h2
  · obtain ⟨s, hs0, hsτ, htip⟩ := tip_eq_inv_force hW hgen hGc hGr hL hτ0 hz
      fun t ht => (hbefore t ht).1.ne'
    refine ⟨τ, ?_⟩
    show radialTip r.W τ = _
    rw [htip]
    exact hd _ fun t ht => hbefore t (lt_of_le_of_lt ht (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hs0)]; exact hsτ))
  · exact ⟨τ, hleft τ h2 hbefore⟩

end Assembly

end IGBlueprint.Lib.N20_2
