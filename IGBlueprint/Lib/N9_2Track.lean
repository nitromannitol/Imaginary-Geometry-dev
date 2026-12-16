import IGBlueprint.Lib.N9_2Unhit
import IGBlueprint.Chordal
import InteractingSLE.Spec.Dimension.TraceBridge

/-!
# Node 9.2: the trace of a generated stage in the Koebe step

The hypotheses of `N9_2Unhit.koebe_dist` for `K = η[0, t]`, `t < life` (IG.tex 3594-3597):

* `track_hull`: trace points in `ℍ` lie in the hull `K_t` (the hull is the filling of the trace);
* `track_real`: real trace points lie left of every unswallowed `y > 0`. A real trace point
  `r = η(s) > y` would be unswallowed at time `s` (Leo's `exists_isForwardSol_of_lt`). The tip
  `η(s) = lim_{w → 0} g_s⁻¹(w)` then differs from `r` (`tip_ne`): the reflected inverse is
  univalent on a disk about `g_s(r) - W_s > 0` (`exists_near`: real points near an unhit point are
  unhit), so by Koebe (`N9_2Ext.koebe_rev`) the inverse keeps the points near `0` a fixed distance
  away from `r`.
* `koebe_track`: hence `c₀ (g_t(x) - g_t(y)) / g_t'(x) ≤ dist(x, η[0, t])`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped NNReal ENNReal
open QuantumZipper (H Hbar IsRealRevSol realRevMap fwdHull revMap fwdMapInv IsForwardSol)

namespace IGBlueprint.Lib.N9_2Track

open IGBlueprint IGBlueprint.Lib.N9_2Ext IGBlueprint.Lib.N9_2Unhit
open QuantumZipper.RS (realDrift realDrift_of_le)

/-! ### Real points near an unhit point are unhit -/

/-- A tamed reverse solution staying above the taming level is a real reverse solution. -/
theorem revSol_of_tamed {V : ℝ → ℝ} (hV : Continuous V) {c T b : ℝ} (hc : 0 < c) {V1 : ℝ → ℝ}
    (hV10 : V1 0 = b)
    (hV1 : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt V1 (revVf V c t (V1 t)) (Icc 0 T) t)
    (hwc : ∀ t ∈ Icc (0 : ℝ) T, c ≤ V1 t - V t) :
    IsRealRevSol V b T (fun s => V1 s - V s) := by
  have hV1c : ContinuousOn V1 (Icc 0 T) := fun t ht => (hV1 t ht).continuousWithinAt
  set w : ℝ → ℝ := fun s => V1 s - V s with hw_def
  have hwcont : ContinuousOn w (Icc 0 T) := hV1c.sub hV.continuousOn
  refine ⟨hwcont, fun t ht => ⟨(hc.trans_le (hwc t ht)).ne', ?_⟩⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt V1 (-2 / w s) s := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have h := (hV1 s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have e : revVf V c s (V1 s) = -2 / w s := by
      simp only [revVf, hw_def, realDrift_of_le (hwc s hsT), neg_div]
    rwa [e] at h
  have hint : IntervalIntegrable (fun s => -2 / w s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_const.div (hwcont.mono hsub)
      fun s hs => (hc.trans_le (hwc s (hsub hs))).ne'
  have key := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hV1c.mono hsub) hderiv hint
  have hneg : (∫ s in (0 : ℝ)..t, -2 / w s) = -∫ s in (0 : ℝ)..t, 2 / w s := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  rw [hV10] at key
  show V1 t - V t = b - V t - ∫ s in (0 : ℝ)..t, 2 / w s
  linarith

/-- **Local existence near an unhit point.** Real points near a point `b₀ > V 0` that is not hit
on `[0, T]` are not hit on `[0, T]` (Gronwall for the tamed field). -/
theorem exists_near {V : ℝ → ℝ} (hV : Continuous V) {T b₀ : ℝ} (hT : 0 ≤ T) (hb₀ : V 0 < b₀)
    {u : ℝ → ℝ} (hu : IsRealRevSol V b₀ T u) :
    ∃ ρ > 0, ∀ b : ℝ, |b - b₀| < ρ → ∃ w, IsRealRevSol V b T w := by
  have hu0 : u 0 = b₀ - V 0 := QuantumZipper.RealLine.isRealRevSol_zero hu hT
  have hpos := pos_of_ne hu.1 (fun s hs => (hu.2 s hs).1) (by rw [hu0]; linarith)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hu.1
  have hc₀ : 0 < u t₀ := hpos t₀ ht₀
  have hcle : ∀ t ∈ Icc (0 : ℝ) T, u t₀ ≤ u t := fun t ht => hmin ht
  set c : ℝ := u t₀ / 2 with hc_def
  have hc : 0 < c := by positivity
  set L : ℝ≥0 := Real.toNNReal (2 / c ^ 2)
  have hE : 0 < Real.exp (L * T) := Real.exp_pos _
  refine ⟨c / Real.exp (L * T), by positivity, fun b hb => ?_⟩
  set V2 : ℝ → ℝ := fun s => u s + V s with hV2_def
  have hV2 : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt V2 (revVf V c t (V2 t)) (Icc 0 T) t := by
    intro t ht
    have hct : c ≤ u t := by linarith [hcle t ht]
    have hval : revVf V c t (V2 t) = -2 / u t := by
      simp only [revVf, hV2_def, add_sub_cancel_right, realDrift_of_le hct, neg_div]
    rw [hval]
    exact QuantumZipper.RealLine.isRealRevSol_hasDerivWithinAt hu ht
  obtain ⟨V1, hV10, hV1⟩ := exists_revVf_sol hV hc hT b
  have hV1c : ContinuousOn V1 (Icc 0 T) := fun t ht => (hV1 t ht).continuousWithinAt
  have hV2c : ContinuousOn V2 (Icc 0 T) := fun t ht => (hV2 t ht).continuousWithinAt
  have hgr := dist_le_of_trajectories_ODE (v := revVf V c) (K := L)
    (fun t => lipschitz_revVf hc V t) hV1c (QuantumZipper.RS.hasDerivWithinAt_Ici_of_Icc hV1)
    hV2c (QuantumZipper.RS.hasDerivWithinAt_Ici_of_Icc hV2) (δ := |b - b₀|)
    (by
      rw [hV10]
      show dist b (u 0 + V 0) ≤ |b - b₀|
      rw [hu0, sub_add_cancel, Real.dist_eq])
  have hb' : |b - b₀| * Real.exp (L * T) < c := (lt_div_iff₀ hE).1 hb
  refine ⟨_, revSol_of_tamed hV hc hV10 hV1 fun t ht => ?_⟩
  have h1 := hgr t ht
  have h2 : |b - b₀| * Real.exp (L * (t - 0)) ≤ |b - b₀| * Real.exp (L * T) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ht.2 L.2
  rw [Real.dist_eq] at h1
  have h3 := neg_abs_le (V1 t - V2 t)
  have h4 := hcle t ht
  simp only [hV2_def] at h3
  linarith

/-! ### The tip is not an unswallowed real point -/

theorem zero_mem_closure_H : (0 : ℂ) ∈ closure H := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show (0 : ℝ) < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
    simpa using half_pos hε
  · rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith

variable {W : ℝ → ℝ}

/-- **The tip is not an unswallowed real point.** -/
theorem tip_ne (hW : Continuous W) (hW0 : W 0 = 0) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    {uf : ℝ → ℝ} (hf : FwdSol W r s uf) {p : ℂ}
    (htip : Tendsto (fwdMapInv W s) (𝓝[H] 0) (𝓝 p)) : p ≠ (r : ℂ) := by
  intro hp
  subst hp
  have R := hf.rev hs
  have ha : 0 < uf s := hf.pos hW0 hs hr
  obtain ⟨ρ, hρ, hnear⟩ := exists_near (continuous_rev hW s) hs (by rw [rev_zero]; exact ha) R
  set ρ' := min ρ (uf s / 2) with hρ'_def
  have hρ' : 0 < ρ' := lt_min hρ (by linarith)
  have hunhit : ∀ b : ℝ, (b : ℂ) ∈ ball ((uf s : ℝ) : ℂ) ρ' →
      ∃ u, IsRealRevSol (rev W s) b s u := fun b hb => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hb
    exact hnear b (hb.trans_le (min_le_left _ _))
  set δ₀ := QuantumZipper.CA.Koebe.koebeCovConst * ρ' *
    Real.exp (∫ x in (0 : ℝ)..s, 2 / (uf (s - x)) ^ 2) with hδ₀_def
  have hδ₀ : 0 < δ₀ :=
    mul_pos (mul_pos QuantumZipper.CA.Koebe.koebeCovConst_pos hρ') (Real.exp_pos _)
  have key : ∀ w ∈ H, ‖w‖ < uf s / 2 → δ₀ ≤ dist (r : ℂ) (fwdMapInv W s w) := by
    intro w hw hwn
    have hq : 0 < (fwdMapInv W s w).im := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hw).1
    have hk := koebe_rev (continuous_rev hW s) hs hρ' hunhit R (K := {fwdMapInv W s w})
      (singleton_nonempty _) (fun q hq' => by rw [mem_singleton_iff.1 hq']; exact hq.le)
      (fun z hz hzq => by
        rw [mem_singleton_iff] at hzq
        by_cases hzi : 0 < z.im
        · rw [ext_of_pos hzi] at hzq
          have e : revMap (rev W s) s z = fwdMapInv W s z :=
            (QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 hs hzi).symm
          rw [e] at hzq
          have hzw : z = w := QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hs hzi hw hzq
          have hzb := hz.2
          rw [mem_ball, hzw] at hzb
          have h1 := norm_sub_norm_le ((uf s : ℝ) : ℂ) w
          rw [← dist_eq_norm, dist_comm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ha] at h1
          have h2 : ρ' ≤ uf s / 2 := min_le_right _ _
          linarith
        · rw [ext_of_nonpos (not_lt.1 hzi)] at hzq
          have him : (fwdMapInv W s w).im = 0 := by
            rw [← hzq]
            simp
          linarith)
    beta_reduce at hk
    rw [infDist_singleton, sub_self, hf.zero hW0 hs] at hk
    exact hk
  haveI := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_H
  have hev1 : ∀ᶠ w in 𝓝[H] (0 : ℂ), fwdMapInv W s w ∈ ball (r : ℂ) δ₀ :=
    htip (ball_mem_nhds _ hδ₀)
  have hev2 : ∀ᶠ w in 𝓝[H] (0 : ℂ), w ∈ H := self_mem_nhdsWithin
  have hev3 : ∀ᶠ w in 𝓝[H] (0 : ℂ), w ∈ ball (0 : ℂ) (uf s / 2) :=
    nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos ha))
  obtain ⟨w, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  rw [mem_ball_zero_iff] at h3
  have h4 := key w h2 h3
  rw [mem_ball, dist_comm] at h1
  linarith

/-! ### The trace of a generated stage -/

theorem track_hull {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ∀ w ∈ a.track t, 0 < w.im → w ∈ closure (fwdHull a.realDriver t) := by
  rintro w ⟨s, hs, rfl⟩ hw
  apply subset_closure
  obtain ⟨⟨z, -, hcc⟩, -⟩ := hg.1.2.2 t ht
  by_contra hn
  have hmem : a.η s ∈ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z := by
    rw [hcc]
    exact ⟨hw, hn⟩
  exact (connectedComponentIn_subset _ _ hmem).2 ⟨s, hs, rfl⟩

theorem continuous_realDriver {a : Stage} (hW : Continuous a.W) : Continuous a.realDriver :=
  hW.comp continuous_real_toNNReal

theorem realDriver_zero {a : Stage} (hW0 : a.W 0 = 0) : a.realDriver 0 = 0 := by
  simp [Drive.realDriver, hW0]

theorem track_real {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {y : ℝ} (hy0 : 0 < y) {vy : ℝ → ℂ}
    (hy : IsForwardSol a.realDriver (y : ℂ) t vy) :
    ∀ w ∈ a.track t, w.im ≤ 0 → w.re ≤ y := by
  rintro w ⟨s, hs, rfl⟩ hw
  by_contra hlt
  push Not at hlt
  have hcont := continuous_realDriver hW
  have hd0 := realDriver_zero (a := a) hW0
  obtain ⟨v, hv⟩ := QuantumZipper.RS.exists_isForwardSol_of_lt hcont (NNReal.coe_nonneg t)
    (by rw [hd0]; exact hy0) hlt hy
  have hst : (s : ℝ) ≤ t := hs.2
  have hv' : IsForwardSol a.realDriver ((a.η s).re : ℂ) s v :=
    ⟨hv.1.mono (Icc_subset_Icc_right hst), fun x hx => hv.2 x (Icc_subset_Icc_right hst hx)⟩
  have hf := fwdSol_of_isForwardSol hcont (NNReal.coe_nonneg s) hv'
  have hsl : (s : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hs.2) ht
  have htip := hg.1.tendsto_fwdMapInv_tip hW.continuousOn hW0 hsl
  have him := hg.2.1 s hsl.le
  have hreal : a.η s = ((a.η s).re : ℂ) := Complex.ext (by simp) (by simp; linarith)
  exact tip_ne hcont hd0 (NNReal.coe_nonneg s) (hy0.trans hlt) hf htip hreal

/-- **The Koebe step for a generated stage** (IG.tex 3595-3596). -/
theorem koebe_track {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x y : ℝ} (hy0 : 0 < y) (hyx : y < x)
    {vx vy : ℝ → ℂ} (hx : IsForwardSol a.realDriver (x : ℂ) t vx)
    (hy : IsForwardSol a.realDriver (y : ℂ) t vy) :
    QuantumZipper.CA.Koebe.koebeCovConst * ((vx t).re - (vy t).re) *
        Real.exp (∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2) ≤ infDist (x : ℂ) (a.track t) := by
  have hcont := continuous_realDriver hW
  have hd0 := realDriver_zero (a := a) hW0
  have hKH : ∀ w ∈ a.track t, 0 ≤ w.im := by
    rintro w ⟨s, hs, rfl⟩
    exact hg.2.1 s (le_of_lt (lt_of_le_of_lt (by exact_mod_cast hs.2) ht))
  exact koebe_dist hcont hd0 (NNReal.coe_nonneg t) hy0 hyx
    (fwdSol_of_isForwardSol hcont (NNReal.coe_nonneg t) hx)
    (fwdSol_of_isForwardSol hcont (NNReal.coe_nonneg t) hy)
    ⟨a.η 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩ hKH (track_hull hg ht)
    (track_real hg hW hW0 ht hy0 hy)

end IGBlueprint.Lib.N9_2Track
