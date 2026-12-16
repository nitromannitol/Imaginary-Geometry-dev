import IGBlueprint.Lib.LbMeanB
import IGBlueprint.Lib.LbHitC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # The mean localizing time

For Lyapunov data `LyD` on a region containing the side `s (X - b₂) ≤ 0` of the gap,
`h(X_{t∧σ}) - ∫₀^{t∧σ} (generator)` is a martingale (`martingale_MH`). It dominates
`h(x) - Osc + g₀ σ` at `t = T` (`le_MH`), so `E σ ≤ Osc / g₀` (`lintegral_sigL_le`). -/

namespace IGBlueprint.Lib.LbMean

theorem LyD.continuousOn_h2 {q κ m : ℝ} {h h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc : ℝ}
    (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) : ContinuousOn h2 V := by
  have hd := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hL.hV).1
    (show ContDiffOn ℝ (2 + 1) h V from hL.hC)).2.2
  have h1c : ContDiffOn ℝ 2 h1 V := hd.congr fun y hy => (hL.hd1 y hy).deriv.symm
  exact (h1c.continuousOn_deriv_of_isOpen hL.hV (by norm_num)).congr
    fun y hy => (hL.hd2 y hy).deriv.symm

end IGBlueprint.Lib.LbMean

namespace IGBlueprint.Lib.LbHit

open InteractingSLE IGBlueprint.Lib.LbMean

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

/-- The stopped observable minus its integrated generator. -/
def MH (κ m e x : ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (h : ℝ → ℝ) (s b2 n : ℝ) (T : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Φ e h (ΛL e x X B G (min t (sigL X B G s b2 n T ω)) ω,
      B (min t (sigL X B G s b2 n T ω)) ω) -
    ∫ u in (0 : ℝ)..(min t (sigL X B G s b2 n T ω) : ℝ≥0),
      Ito.itoGen (Φ e h) (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω) (lamL κ m X G u ω)

namespace LbHyp

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

theorem martingale_MH {q : ℝ} {h h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc : ℝ}
    (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) {s b2 n : ℝ}
    (hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), s * (y - b2) ≤ 0 → y ∈ Icc lo hi)
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) :
    Martingale (MH κ m e x X B G h s b2 n T) 𝓗 P := by
  have hσ := hH.isStoppingTime_sigL s b2 n T
  have hΛm : ∀ t, Measurable[𝓗 t] (ΛL e x X B G t) := fun t => by
    have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ hH.hG
    exact Measurable.ite hGt
      (((hH.hXm t).sub (measurable_const.mul (hH.hB.2.1 t))).prodMk measurable_const)
      measurable_const
  have hΛc : ∀ ω, Continuous (ΛL e x X B G · ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [ΛL, hω, if_true]
      exact ((hH.hXc ω).sub (continuous_const.mul (hH.hBc ω))).prodMk NNReal.continuous_coe
    · simp only [ΛL, hω, if_false]
      exact continuous_const
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ V} := hL.hV.preimage (by fun_prop)
  have hKc : IsCompact (Kc e n T ∩ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Icc lo hi}) :=
    (isCompact_Kc e n T hn T.coe_nonneg).inter_right (isClosed_Icc.preimage (by fun_prop))
  have hKU : Kc e n T ∩ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Icc lo hi} ⊆
      {p | p.1.1 + e * p.2 ∈ V} := fun p hp => hL.hR hp.2
  refine Ito.martingale_itoLocalized (E := ℝ × ℝ) hH.hB hH.hBc hU (contDiffOn_Φ hL.hC) hKc hKU
    hσ (Λ := ΛL e x X B G) (lam := lamL κ m X G)
    (Kb := κ * n + (|m| + 1) * T)
    (fun t => ChartIto.measurable_stopped hΛm hΛc hσ t)
    (fun ω => hH.intervalIntegrable_lamL ω _ (NNReal.coe_nonneg _)) (fun ω t ht => ?_)
    (fun ω => ?_) (fun ω t ht => ?_)
  · by_cases hω : ω ∈ G
    · exact hH.ΛL_eq hω t
    · have ht0 : t = 0 := le_antisymm (ht.trans (hH.sigL_zero_of_not hω).le) zero_le
      subst ht0
      simp
  · have hσT := hH.sigL_le s b2 n T ω
    have hKb0 : 0 ≤ κ * n + (|m| + 1) * T :=
      add_nonneg (mul_nonneg hH.hκ hn) (mul_nonneg (by positivity) T.coe_nonneg)
    by_cases hω : ω ∈ G
    · have hσ0 := (sigL X B G s b2 n T ω).coe_nonneg
      have hc := hH.intervalIntegrable_cot hω _ hσ0
      have hb := intervalIntegral.integral_mono_on hσ0
        ((hH.intervalIntegrable_lamL ω _ hσ0).norm)
        ((hc.abs.const_mul κ).add intervalIntegrable_const)
        (fun u _ => hH.norm_lamL_le (ω := ω) u)
      rw [intervalIntegral.integral_add (hc.abs.const_mul κ) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hb
      have hI := (hH.phiL_le hxs hn (T := T) hω le_rfl).2.2
      have hI' : ∫ u in (0 : ℝ)..(sigL X B G s b2 n T ω : ℝ), |Real.cot (X u.toNNReal ω / 2)|
          ≤ n := hI
      have h1 := mul_le_mul_of_nonneg_left hI' hH.hκ
      have h2 : ((sigL X B G s b2 n T ω : ℝ≥0) : ℝ) * (|m| + 1) ≤ (|m| + 1) * T := by
        have : ((sigL X B G s b2 n T ω : ℝ≥0) : ℝ) ≤ T := hσT
        nlinarith [abs_nonneg m]
      linarith
    · simp only [lamL, hω, if_false, norm_zero, intervalIntegral.integral_zero]
      exact hKb0
  · by_cases hω : ω ∈ G
    · obtain ⟨hs1, hBn, -⟩ := hH.phiL_le hxs hn hω ht
      have hX := hH.hXI ω t
      have hmem := hside _ hX hs1
      have htT : (t : ℝ) ≤ T :=
        NNReal.coe_le_coe.2 (ht.trans (hH.sigL_le s b2 n T ω))
      simp only [ΛL, hω, if_true]
      refine ⟨⟨?_, ?_, hBn⟩, ?_⟩
      · calc |X t ω - e * B t ω| ≤ |X t ω| + |e * B t ω| := abs_sub _ _
          _ ≤ 2 * π + |e| * n := by
            rw [abs_mul, abs_of_nonneg hX.1]
            have := mul_le_mul_of_nonneg_left hBn (abs_nonneg e)
            linarith [hX.2]
      · rw [abs_of_nonneg t.coe_nonneg]; exact htT
      · show X t ω - e * B t ω + e * B t ω ∈ Icc lo hi
        rw [sub_add_cancel]; exact hmem
    · have ht0 : t = 0 := le_antisymm (ht.trans (hH.sigL_zero_of_not hω).le) zero_le
      subst ht0
      simp only [ΛL, hω, if_false, hH.hB0, NNReal.coe_zero]
      refine ⟨⟨?_, by simp, by simp [hn]⟩, ?_⟩
      · show |x| ≤ 2 * π + |e| * n
        rw [abs_of_nonneg hH.hx.1]
        have := mul_nonneg (abs_nonneg e) hn
        linarith [hH.hx.2]
      · show x + e * 0 ∈ Icc lo hi
        rw [mul_zero, add_zero]; exact hside _ hH.hx hxs

theorem MH_zero (h : ℝ → ℝ) (s b2 n : ℝ) (T : ℝ≥0) (ω : Ω) :
    MH κ m e x X B G h s b2 n T 0 ω = h x := by
  have hm : min 0 (sigL X B G s b2 n T ω) = 0 := min_eq_left zero_le
  simp only [MH, hm, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  by_cases hω : ω ∈ G
  · simp only [Φ, ΛL, hω, if_true, hH.X_zero hω, hH.hB0, mul_zero, sub_zero, add_zero]
  · simp only [Φ, ΛL, hω, if_false, hH.hB0, mul_zero, add_zero]

/-- **The martingale at `T` dominates `h(x) - Osc + g₀ σ`.** -/
theorem le_MH {q : ℝ} (he2 : e ^ 2 = q) {h h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc : ℝ}
    (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) {s b2 n : ℝ}
    (hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), s * (y - b2) ≤ 0 → y ∈ Icc lo hi)
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) (ω : Ω) :
    g0 * (sigL X B G s b2 n T ω : ℝ) ≤ MH κ m e x X B G h s b2 n T T ω - h x + Osc := by
  set σ := sigL X B G s b2 n T ω with hσdef
  have hxR := hside _ hH.hx hxs
  have hσT : σ ≤ T := hH.sigL_le s b2 n T ω
  have hm : min T σ = σ := min_eq_right hσT
  by_cases hω : ω ∈ G
  · have hXR : ∀ u : ℝ≥0, u ≤ σ → X u ω ∈ Icc lo hi := fun u hu =>
      hside _ (hH.hXI ω u) (hH.phiL_le hxs hn hω hu).1
    have hσ0 := σ.coe_nonneg
    -- the integrand
    have hgen : ∀ u ∈ uIcc (0 : ℝ) σ, Ito.itoGen (Φ e h)
        (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω) (lamL κ m X G u ω) =
        h1 (X u.toNNReal ω) * (κ * Real.cot (X u.toNNReal ω / 2) - m) +
          q / 2 * h2 (X u.toNNReal ω) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have huσ : u.toNNReal ≤ σ := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hX := hXR _ huσ
      simp only [ΛL, lamL, hω, if_true]
      rw [itoGen_Φ hL.hV hL.hC hL.hd1 hL.hd2 (by rw [sub_add_cancel]; exact hL.hR hX),
        sub_add_cancel, he2]
    have hc1 : ContinuousOn (fun u : ℝ => h1 (X u.toNNReal ω)) (uIcc 0 σ) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have hX := hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
      have hcX : Continuous fun u : ℝ => X u.toNNReal ω :=
        (hH.hXc ω).comp continuous_real_toNNReal
      exact (ContinuousAt.comp (f := fun u : ℝ => X u.toNNReal ω) (x := u)
        (hL.hd2 _ (hL.hR hX)).continuousAt hcX.continuousAt).continuousWithinAt
    have hc2 : ContinuousOn (fun u : ℝ => h2 (X u.toNNReal ω)) (uIcc 0 σ) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have hX := hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
      have hcX : Continuous fun u : ℝ => X u.toNNReal ω :=
        (hH.hXc ω).comp continuous_real_toNNReal
      have hc2' := hL.continuousOn_h2
      exact (ContinuousAt.comp (f := fun u : ℝ => X u.toNNReal ω) (x := u)
        (hc2'.continuousAt (hL.hV.mem_nhds (hL.hR hX))) hcX.continuousAt).continuousWithinAt
    have hcot : IntervalIntegrable (fun u : ℝ => κ * Real.cot (X u.toNNReal ω / 2) - m)
        volume 0 σ :=
      ((hH.intervalIntegrable_cot hω σ hσ0).const_mul κ).sub intervalIntegrable_const
    have hI1 := hcot.continuousOn_mul hc1
    have hI2 := (hc2.intervalIntegrable (μ := volume)).const_mul (q / 2)
    have hle : ∫ u in (0 : ℝ)..σ, (h1 (X u.toNNReal ω) * (κ * Real.cot (X u.toNNReal ω / 2) - m)
        + q / 2 * h2 (X u.toNNReal ω)) ≤ ∫ u in (0 : ℝ)..σ, -g0 := by
      refine intervalIntegral.integral_mono_on hσ0 (hI1.add hI2) intervalIntegrable_const
        fun u hu => ?_
      have := hL.hgen _ (hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2))
      linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← intervalIntegral.integral_congr hgen] at hle
    have hos := hL.hosc x hxR _ (hXR σ le_rfl)
    simp only [MH, hm, ← hσdef]
    have hΦ : Φ e h (ΛL e x X B G σ ω, B σ ω) = h (X σ ω) := by
      simp only [Φ, ΛL, hω, if_true, sub_add_cancel]
    rw [hΦ]
    linarith
  · have hσ0 : σ = 0 := hH.sigL_zero_of_not hω
    have hm0 : min T (sigL X B G s b2 n T ω) = 0 := by
      rw [← hσdef, hσ0]; exact min_eq_right zero_le
    rw [hσ0, NNReal.coe_zero, mul_zero]
    simp only [MH, hm0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
    simp only [Φ, ΛL, hω, if_false, hH.hB0, mul_zero, add_zero]
    have := hL.hosc x hxR x hxR
    linarith

/-- **The mean localizing time.** -/
theorem lintegral_sigL_le [IsProbabilityMeasure P] {q : ℝ} (he2 : e ^ 2 = q)
    {h h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc : ℝ}
    (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) (hg0 : 0 < g0) {s b2 n : ℝ}
    (hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), s * (y - b2) ≤ 0 → y ∈ Icc lo hi)
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) :
    ∫⁻ ω, (sigL X B G s b2 n T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (Osc / g0) := by
  have hM := hH.martingale_MH hL hside hxs hn T
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have e0 : (fun ω => MH κ m e x X B G h s b2 n T 0 ω) = fun _ => h x :=
    funext fun ω => hH.MH_zero h s b2 n T ω
  rw [e0, integral_const, probReal_univ, one_smul] at hint
  set g : Ω → ℝ := fun ω => (MH κ m e x X B G h s b2 n T T ω - h x + Osc) / g0 with hgdef
  have hgi : Integrable g P :=
    (((hM.integrable T).sub (integrable_const _)).add (integrable_const _)).div_const g0
  have hle : ∀ ω, (sigL X B G s b2 n T ω : ℝ) ≤ g ω := fun ω => by
    simp only [hgdef]
    rw [le_div_iff₀ hg0]
    have := hH.le_MH he2 hL hside hxs hn T ω
    linarith
  calc ∫⁻ ω, (sigL X B G s b2 n T ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
        lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hle ω)
    _ = ENNReal.ofReal (∫ ω, g ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hgi
          (ae_of_all _ fun ω => le_trans (NNReal.coe_nonneg _) (hle ω))).symm
    _ = ENNReal.ofReal (Osc / g0) := by
        congr 1
        have h1 : Integrable (fun ω => MH κ m e x X B G h s b2 n T T ω - h x) P :=
          (hM.integrable T).sub (integrable_const _)
        have hI : ∫ ω, (MH κ m e x X B G h s b2 n T T ω - h x + Osc) ∂P = h x - h x + Osc := by
          rw [integral_add h1 (integrable_const _),
            integral_sub (hM.integrable T) (integrable_const _), integral_const, integral_const,
            probReal_univ, one_smul, one_smul, ← hint]
        simp only [hgdef]
        rw [integral_div, hI]
        ring

end LbHyp

end IGBlueprint.Lib.LbHit
