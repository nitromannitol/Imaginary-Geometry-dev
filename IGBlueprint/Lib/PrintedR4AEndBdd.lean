import IGBlueprint.Lib.PrintedR4AEndPath
import IGBlueprint.Lib.PrintedR4AEndClockTube

/-!
# The clock of the end limit is bounded

`√a M` splits into the angle, the arguments of the force points and a drift. A unit of clock time
along a tube of the martingale is then impossible late on.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen
  IGBlueprint.PrintedIV.EndReal

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

/-- `√a M` is the angle, the arguments of the force points and a drift. -/
theorem balance {ω : Ω} (hω : ω ∈ H) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : (y.toNNReal : ℝ≥0∞) < ζ ω) :
    2 * (flow z W ω y.toNNReal).arg - 2 * (flow z W ω x.toNNReal).arg
      = Real.sqrt a * (Mx a α β z xL xR ρL ρR H W VL VR y.toNNReal ω
          - Mx a α β z xL xR ρL ρR H W VL VR x.toNNReal ω)
        - ((∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω y).arg)
          - ∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω x).arg)
        - cc a α * (∫ r in x..y, Real.cos (flow z W ω r.toNNReal).arg
            / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal))
        - Real.sqrt a * β * ∫ r in x..y, clk (flow z W ω r.toNNReal) := by
  have hG := h.sub hω
  have hy0 : 0 ≤ y := hx.trans hxy
  have ey : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal y hy0
  have ex : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
  have hsub : ∀ r ∈ Icc x y, r ∈ Icc (0 : ℝ) (y.toNNReal : ℝ) := fun r hr =>
    ⟨hx.trans hr.1, hr.2.trans ey.ge⟩
  have hpos : ∀ r ∈ Icc x y, 0 < (flow z W ω r.toNNReal).im := fun r hr =>
    im_flow_pos S hG (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hr.2)) hy)
  have hdrf := (intg_flow S h (drf a α β) (fun w hw => cont_drf a α β hw) hG hy)
  have hclk := (intg_flow S h clk (fun w hw => cont_clk hw) hG hy).mono hsub
  have hcot : ContinuousOn (fun r : ℝ => Real.cos (flow z W ω r.toNNReal).arg
      / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal)) (Icc x y) := by
    have harg := (intg_flow S h Complex.arg (fun w hw => Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.2 (Or.inr hw.ne'))) hG hy).mono hsub
    refine (ContinuousOn.div (Real.continuous_cos.comp_continuousOn harg)
      (Real.continuous_sin.comp_continuousOn harg) fun r hr => ?_).mul hclk
    have h1 := arg_mem (hpos r hr)
    exact (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).ne'
  have hI : ∀ t, 0 ≤ t → t ≤ y →
      IntervalIntegrable (fun r : ℝ => drf a α β (flow z W ω r.toNNReal)) volume 0 t :=
    fun t h0 ht => (hdrf.mono (Icc_subset_Icc le_rfl (ht.trans ey.ge))).intervalIntegrable_of_Icc h0
  have hD : (∫ r in (0 : ℝ)..y, drf a α β (flow z W ω r.toNNReal))
      - (∫ r in (0 : ℝ)..x, drf a α β (flow z W ω r.toNNReal))
      = cc a α * (∫ r in x..y, Real.cos (flow z W ω r.toNNReal).arg
            / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal))
        + Real.sqrt a * β * ∫ r in x..y, clk (flow z W ω r.toNNReal) := by
    rw [intervalIntegral.integral_interval_sub_left (hI y hy0 le_rfl) (hI x hx hxy),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcot.intervalIntegrable_of_Icc hxy).const_mul _)
        ((hclk.intervalIntegrable_of_Icc hxy).const_mul _)]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hxy] at hr
    exact drf_eq a α β (hpos r hr)
  have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 S.ha).ne'
  have hM : ∀ t : ℝ, 0 ≤ t → Real.sqrt a * Mx a α β z xL xR ρL ρR H W VL VR t.toNNReal ω
      = 2 * (flow z W ω t.toNNReal).arg
        + (∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω t).arg)
        - Phi0 z xL xR ρL ρR + ∫ r in (0 : ℝ)..t, drf a α β (flow z W ω r.toNNReal) := by
    intro t ht
    unfold Mx zf
    rw [if_pos hω, mul_div_cancel₀ _ hsq, Real.coe_toNNReal t ht]
  rw [mul_sub, hM y hy0, hM x hx]
  linarith

/-- Almost surely the clock stays bounded. -/
theorem ae_sx_bdd [IsProbabilityMeasure P] (hle : 𝓕 ≤ 𝓖) [𝓖.IsRightContinuous]
    (hB : IsFilteredBrownianReal 𝓖 B P) (hH : ∀ᵐ ω ∂P, ω ∈ H)
    (hα : -((4 - a) / (2 * Real.sqrt a)) < α) :
    ∀ᵐ ω ∂P, ω ∈ H → ∃ R : ℝ, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → sx z H W t ω ≤ R := by
  have d := clock_data S h hle hB hH
  have hc := cc_pos S.ha hα
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 S.ha
  have hπ := Real.pi_pos
  obtain ⟨ε, ⟨hε8, hεc⟩, hε⟩ : ∃ ε : ℝ,
      (8 * ε < π ∧ 3 * ε + cc a α * Real.tan (2 * ε) < π) ∧ 0 < ε := by
    have h1 : ContinuousAt (fun ε : ℝ => 3 * ε + cc a α * Real.tan (2 * ε)) 0 := by
      have h2 : ContinuousAt Real.tan (2 * (0 : ℝ)) := by
        rw [mul_zero]
        exact Real.continuousAt_tan.2 (by simp)
      exact (continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (h2.comp (f := fun ε : ℝ => 2 * ε)
          (continuousAt_const.mul continuousAt_id)))
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), 3 * ε + cc a α * Real.tan (2 * ε) < π :=
      h1.eventually_lt continuousAt_const (by simpa using hπ)
    have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), 8 * ε < π :=
      (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using hπ)
    exact (((h4.and h3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set θ : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ H then 2 * (flow z W ω t).arg else 0 with hθ
  have hθa : ∀ n t, Measurable[𝓖 t] fun ω => θ (min t (sig H T z B W VL VR xL xR n ω)) ω := by
    intro n t
    letI : MeasurableSpace Ω := 𝓖 t
    have hHm : MeasurableSet H := 𝓖.mono zero_le _ h.H0
    have e : (fun ω => θ (min t (sig H T z B W VL VR xL xR n ω)) ω)
        = fun ω => if ω ∈ H then 2 * (xi a (Lam S H T n t ω,
            B (min t (sig H T z B W VL VR xL xR n ω)) ω)).arg else 0 := by
      funext ω
      by_cases hω : ω ∈ H
      · simp only [hθ, if_pos hω]
        rw [← (state_at S h n hω (min_le_right t _)).1, ← Lam_stop S h n t ω]
      · simp only [hθ, if_neg hω]
    rw [e]
    refine Measurable.ite hHm (Measurable.const_mul ?_ 2) measurable_const
    exact Complex.measurable_arg.comp ((continuous_xi a).measurable.comp
      ((meas_Lam S h hle n t).prodMk (meas_B_min S h hle n t)))
  have hθc : ∀ n ω, ContinuousOn (θ · ω) (Iic (sig H T z B W VL VR xL xR n ω)) := by
    intro n ω
    by_cases hω : ω ∈ H
    swap
    · have e : (θ · ω) = fun _ => 0 := funext fun s => if_neg hω
      rw [e]
      exact continuousOn_const
    have h1 : Continuous fun s => 2 * (xiS H T z W n s ω).arg :=
      continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
        ContinuousAt.comp (f := fun t => xiS H T z W n t ω)
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
            (Or.inr (im_xiS_pos S h n s ω).ne'))) (cont_xiS S h n ω).continuousAt)
    refine h1.continuousOn.congr fun s hs => ?_
    simp only [hθ, if_pos hω, xiS_eq n hω ((mem_Iic.1 hs).trans (sig_le_tau n ω))]
  have hε' : 0 < ε / Real.sqrt a := div_pos hε hsq
  filter_upwards [d.ae_tube hθa hθc π (4 * π / Real.sqrt a - β) (-(4 * π / Real.sqrt a) - β) hε']
    with ω htube hω
  have hG := h.sub hω
  by_contra hcon
  push Not at hcon
  have hR : ∀ R : ℝ, ∃ n, R ≤ sx z H W (sig H T z B W VL VR xL xR n ω) ω := by
    intro R
    obtain ⟨t, ht, hRt⟩ := hcon R
    obtain ⟨n₀, hn₀⟩ := exists_sig_ge S h hω ht
    exact ⟨n₀, hRt.le.trans ((strict_sx S h n₀ ω).monotoneOn (mem_Iic.2 (hn₀ n₀ le_rfl))
      (mem_Iic.2 le_rfl) (hn₀ n₀ le_rfl))⟩
  obtain ⟨t₀, ht₀, hsmall⟩ := sum_small S h hG hε
  obtain ⟨k, hk, n, x, y, hxy, hyσ, hsx, hsy, htube⟩ :=
    htube hR (⌈sx z H W t₀ ω⌉₊ + 1)
  have hyτ : y ≤ tau H T n ω := hyσ.trans (sig_le_tau n ω)
  have hyζ : (y : ℝ≥0∞) < ζ ω :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hyτ) (tau_lt h n hω)
  have htx : t₀ ≤ x := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n₀, hn₀⟩ := exists_sig_ge S h hω ht₀
    set m := max n n₀ with hm
    have h1 : t₀ ≤ sig H T z B W VL VR xL xR m ω := hn₀ m (le_max_right _ _)
    have h2 : x ≤ sig H T z B W VL VR xL xR m ω :=
      (hxy.trans hyσ).trans (sig_mono S h ω (le_max_left _ _))
    have h3 := strict_sx S h m ω (mem_Iic.2 h2) (mem_Iic.2 h1) hlt
    have h4 : sx z H W t₀ ω < k := by
      refine lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.2 ?_)
      omega
    simp only at h3
    rw [hsx] at h3
    exact lt_asymm h3 h4
  have hxyr : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.2 hxy
  have hyy : ((y : ℝ).toNNReal : ℝ≥0∞) < ζ ω := by rwa [Real.toNNReal_coe]
  have hsub : ∀ r ∈ Icc (x : ℝ) (y : ℝ), r ∈ Icc (0 : ℝ) (y : ℝ) := fun r hr =>
    ⟨(NNReal.coe_nonneg x).trans hr.1, hr.2⟩
  have hsub' : ∀ r ∈ Icc (x : ℝ) (y : ℝ), r.toNNReal ∈ Icc x y := fun r hr =>
    ⟨by simpa using Real.toNNReal_le_toNNReal hr.1,
      Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hpos : ∀ r ∈ Icc (x : ℝ) (y : ℝ), 0 < (flow z W ω r.toNNReal).im := fun r hr =>
    im_flow_pos S hG (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hsub' r hr).2) hyζ)
  set ψ : ℝ → ℝ := fun r => 2 * (flow z W ω r.toNNReal).arg with hψ
  set κ : ℝ → ℝ := fun r => clk (flow z W ω r.toNNReal) with hκ
  have hψc : ContinuousOn ψ (Icc (x : ℝ) y) :=
    continuousOn_const.mul ((intg_flow S h Complex.arg (fun w hw => Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.2 (Or.inr hw.ne'))) hG hyζ).mono hsub)
  have hκ0 := intg_flow S h clk (fun w hw => cont_clk hw) hG hyζ
  have hκc : ContinuousOn κ (Icc (x : ℝ) y) := hκ0.mono hsub
  have hκn : ∀ r ∈ Icc (x : ℝ) (y : ℝ), 0 ≤ κ r := fun r hr => (clk_pos (hpos r hr)).le
  have hrange : ∀ r ∈ Icc (x : ℝ) (y : ℝ), 0 < ψ r ∧ ψ r < 2 * π := fun r hr => by
    have h1 := arg_mem (hpos r hr)
    simp only [hψ]
    constructor <;> linarith [h1.1, h1.2]
  have hsxv : ∀ t : ℝ≥0, sx z H W t ω = ∫ r in (0 : ℝ)..t, κ r := fun t => if_pos hω
  have hκI : ∀ u v : ℝ, (x : ℝ) ≤ u → u ≤ v → v ≤ y →
      ∫ r in u..v, κ r = sx z H W v.toNNReal ω - sx z H W u.toNNReal ω := by
    intro u v hu huv hv
    have hu0 : 0 ≤ u := (NNReal.coe_nonneg x).trans hu
    have hi : ∀ t, 0 ≤ t → t ≤ (y : ℝ) → IntervalIntegrable κ volume 0 t := fun t h0 ht =>
      (hκ0.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc h0
    rw [hsxv, hsxv, Real.coe_toNNReal u hu0, Real.coe_toNNReal v (hu0.trans huv),
      intervalIntegral.integral_interval_sub_left (hi v (hu0.trans huv) hv)
        (hi u hu0 (huv.trans hv))]
  have hk1 : ∫ r in (x : ℝ)..y, κ r = 1 := by
    rw [hκI _ _ le_rfl hxyr le_rfl, Real.toNNReal_coe, Real.toNNReal_coe, hsx, hsy]
    ring
  have hθx : θ x ω = ψ x := by
    simp only [hθ, hψ, if_pos hω, Real.toNNReal_coe]
  have hstep : ∀ u v : ℝ, (x : ℝ) ≤ u → u ≤ v → v ≤ y →
      ∀ c : ℝ, (if θ x ω ≤ π then 4 * π / Real.sqrt a - β else -(4 * π / Real.sqrt a) - β) = c →
      |Real.sqrt a * (Mx a α β z xL xR ρL ρR H W VL VR v.toNNReal ω
          - Mx a α β z xL xR ρL ρR H W VL VR u.toNNReal ω)
        + Real.sqrt a * c * ∫ r in u..v, κ r| ≤ 2 * ε := by
    intro u v hu huv hv c hcv
    have h1 := htube _ (hsub' u ⟨hu, huv.trans hv⟩)
    have h2 := htube _ (hsub' v ⟨hu.trans huv, hv⟩)
    rw [hcv] at h1 h2
    have h3 := (abs_sub _ _).trans (add_le_add h2 h1)
    rw [hκI u v hu huv hv]
    have e : Real.sqrt a * (Mx a α β z xL xR ρL ρR H W VL VR v.toNNReal ω
          - Mx a α β z xL xR ρL ρR H W VL VR u.toNNReal ω)
        + Real.sqrt a * c * (sx z H W v.toNNReal ω - sx z H W u.toNNReal ω)
        = Real.sqrt a * ((Mx a α β z xL xR ρL ρR H W VL VR v.toNNReal ω
              - Mx a α β z xL xR ρL ρR H W VL VR x ω + c * (sx z H W v.toNNReal ω - k))
            - (Mx a α β z xL xR ρL ρR H W VL VR u.toNNReal ω
              - Mx a α β z xL xR ρL ρR H W VL VR x ω + c * (sx z H W u.toNNReal ω - k))) := by
      ring
    rw [e, abs_mul, abs_of_pos hsq]
    refine (mul_le_mul_of_nonneg_left h3 hsq.le).trans_eq ?_
    field_simp
    ring
  have hbal : ∀ u v : ℝ, (x : ℝ) ≤ u → u ≤ v → v ≤ y → _ := fun u v hu huv hv =>
    balance S h (α := α) (β := β) hω (x := u) (y := v) ((NNReal.coe_nonneg x).trans hu) huv
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hv)) hyζ)
  have hsum : ∀ u v : ℝ, (x : ℝ) ≤ u → u ≤ v → v ≤ y →
      |(∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω v).arg)
        - ∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω u).arg| ≤ ε := fun u v hu huv hv =>
    hsmall u v ((NNReal.coe_le_coe.2 htx).trans hu) huv
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hv)) hyζ)
  have e4 : Real.sqrt a * (4 * π / Real.sqrt a - β) = 4 * π - Real.sqrt a * β := by
    field_simp
  have e5 : Real.sqrt a * (-(4 * π / Real.sqrt a) - β) = -(4 * π) - Real.sqrt a * β := by
    field_simp
  by_cases hcase : θ x ω ≤ π
  · refine no_tube (ψ := ψ) (k := κ) (c := cc a α) (ε := ε) hxyr hψc hκc hκn hk1 hrange hc hε
      hε8 hεc.le (hθx ▸ hcase) fun u v hu huv hv => ?_
    have h1 := abs_le.1 (hstep u v hu huv hv _ (if_pos hcase))
    have h2 := abs_le.1 (hsum u v hu huv hv)
    have h3 := hbal u v hu huv hv
    rw [e4] at h1
    have e : (∫ r in u..v, -(Real.cos (ψ r / 2) / Real.sin (ψ r / 2)) * κ r)
        = -∫ r in u..v, Real.cos (flow z W ω r.toNNReal).arg
            / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hψ, hκ]
      rw [mul_div_cancel_left₀ _ two_ne_zero, neg_mul]
    rw [e]
    simp only [hψ, hκ] at h1 ⊢
    linarith [h1.2, h2.1]
  · have ha' : 2 * π - ψ x ≤ π := by
      rw [← hθx]
      linarith [not_le.1 hcase]
    refine no_tube (ψ := fun r => 2 * π - ψ r) (k := κ) (c := cc a α) (ε := ε) hxyr
      (continuousOn_const.sub hψc) hκc hκn hk1 (fun r hr => ?_) hc hε hε8 hεc.le ha'
      fun u v hu huv hv => ?_
    · have h1 := hrange r hr
      constructor <;> linarith [h1.1, h1.2]
    have h1 := abs_le.1 (hstep u v hu huv hv _ (if_neg hcase))
    have h2 := abs_le.1 (hsum u v hu huv hv)
    have h3 := hbal u v hu huv hv
    rw [e5] at h1
    have e : (∫ r in u..v,
          -(Real.cos ((2 * π - ψ r) / 2) / Real.sin ((2 * π - ψ r) / 2)) * κ r)
        = ∫ r in u..v, Real.cos (flow z W ω r.toNNReal).arg
            / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hψ, hκ]
      rw [show (2 * π - 2 * (flow z W ω r.toNNReal).arg) / 2
          = π - (flow z W ω r.toNNReal).arg by ring, Real.cos_pi_sub, Real.sin_pi_sub, neg_div,
        neg_neg]
    rw [e]
    simp only [hψ, hκ] at h1 ⊢
    linarith [h1.1, h2.2]

end Paths

end IGBlueprint.PrintedIV.EndMart
