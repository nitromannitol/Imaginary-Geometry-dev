import IGBlueprint.Lib.PrintedR4AEndRestart
import IGBlueprint.Lib.PrintedR4AEndConv
import IGBlueprint.Lib.PrintedR4AEndFrame

/-!
# The added drift acts up to the end

Near the end the angle, the drift of the angle and the clock have nearly converged, so after a late
clock time the difference of the two angles cannot move far enough to stop the drift.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
  InteractingSLE.Sec7.RandRestart
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma IGBlueprint.PrintedIV.EndShift IGBlueprint.PrintedIV.EndPoint
  IGBlueprint.PrintedIV.EndInsert

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}
variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

theorem abs_cot_le_one {x : ℝ} (h : |x - π / 2| ≤ 5 / 16) : |cos x / sin x| ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + π / 2 := ⟨x - π / 2, by ring⟩
  rw [add_sub_cancel_right] at h
  rw [cos_add_pi_div_two, sin_add_pi_div_two]
  have h1 : |sin y| ≤ |y| := Real.abs_sin_le_abs
  have h2 : 1 - y ^ 2 / 2 ≤ cos y := Real.one_sub_sq_div_two_le_cos
  have h3 : y ^ 2 ≤ (5 / 16) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 : 0 < cos y := by nlinarith
  rw [abs_div, abs_neg, abs_of_pos h4, div_le_one h4]
  nlinarith

/-- The distance to the added point follows the flow. -/
theorem diff_eqn (n : ℕ) (q : ℝ≥0) (k : ℕ) {ω : Ω} (hω : ω ∈ H) {t : ℝ≥0}
    (h1 : (clock c).tau n q ω ≤ t) (h2 : t ≤ sg c n q k ω) :
    flow z W ω t - ((sd c n q ω * (fam c n q k).U (sd c n q ω) t ω : ℝ) : ℂ)
      = flow z W ω ((clock c).tau n q ω)
        - ((sd c n q ω
            * (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω) ω : ℝ) : ℂ)
        + ∫ r in ((clock c).tau n q ω : ℝ)..t, ((2 : ℂ) / flow z W ω r.toNNReal
          - ((2 / (sd c n q ω
              * (fam c n q k).U (sd c n q ω) r.toNNReal ω) : ℝ) : ℂ)) := by
  set τ := (clock c).tau n q ω with hτ
  set e := sd c n q ω with he
  set U := fun s : ℝ≥0 => (fam c n q k).U e s ω with hU
  have hG := c.h.sub hω
  have htζ := (tau_lt_sig_level c n q hω k h2).2
  have hτζ := (tau_lt_sig_level c n q hω k (h1.trans h2)).2
  have hτt : (τ : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
  have eq1 := flow_eqn c.S c.h hG htζ
  have eq0 := flow_eqn c.S c.h hG hτζ
  have eqU : U t = U τ - e * (W t ω - W τ ω) + ∫ r in (τ : ℝ)..t, 2 / U r.toNNReal :=
    U_eqn c n q hω h1 h2
  have hUpos : ∀ r ∈ uIcc (τ : ℝ) t, 0 < U r.toNNReal := fun r hr => by
    rw [uIcc_of_le hτt] at hr
    have a1 : τ ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (τ.coe_nonneg.trans hr.1)).2 hr.1
    have a2 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact (U_pos c n q (k := k) a1 (a2.trans h2)).1
  have hUc : Continuous fun r : ℝ => U r.toNNReal :=
    ((fam c n q k).cU e ω).comp continuous_real_toNNReal
  have he2 : e = 1 ∨ e = -1 := sd_or c n q ω
  have hiF : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω →
      IntervalIntegrable (fun r : ℝ => (2 : ℂ) / flow z W ω r.toNNReal) volume 0 s := fun s hs =>
    (cont_inv_flow c.S c.h hG hs).intervalIntegrable_of_Icc s.coe_nonneg
  have hiF' : IntervalIntegrable (fun r : ℝ => (2 : ℂ) / flow z W ω r.toNNReal) volume τ t :=
    (hiF τ hτζ).symm.trans (hiF t htζ)
  have hiU : IntervalIntegrable (fun r : ℝ => 2 / (e * U r.toNNReal)) volume τ t := by
    refine (continuousOn_const.div (continuousOn_const.mul hUc.continuousOn)
      fun r hr => ?_).intervalIntegrable
    refine mul_ne_zero ?_ (hUpos r hr).ne'
    show e ≠ 0
    rcases he2 with h | h <;> rw [h] <;> norm_num
  have hI : ∫ r in (τ : ℝ)..t, ((2 : ℂ) / flow z W ω r.toNNReal
        - ((2 / (e * U r.toNNReal) : ℝ) : ℂ))
      = ((∫ r in (0 : ℝ)..t, (2 : ℂ) / flow z W ω r.toNNReal)
          - ∫ r in (0 : ℝ)..τ, (2 : ℂ) / flow z W ω r.toNNReal)
        - ((e * ∫ r in (τ : ℝ)..t, 2 / U r.toNNReal : ℝ) : ℂ) := by
    have hiUC : IntervalIntegrable (fun r : ℝ => ((2 / (e * U r.toNNReal) : ℝ) : ℂ)) volume τ t :=
      ⟨Complex.ofRealCLM.integrable_comp hiU.1, Complex.ofRealCLM.integrable_comp hiU.2⟩
    rw [intervalIntegral.integral_sub hiF' hiUC,
      intervalIntegral.integral_interval_sub_left (hiF t htζ) (hiF τ hτζ),
      intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    congr 2
    refine intervalIntegral.integral_congr fun r _ => ?_
    rcases he2 with h | h <;> simp only [h] <;> ring
  change flow z W ω t - ((e * U t : ℝ) : ℂ)
    = flow z W ω τ - ((e * U τ : ℝ) : ℂ) + ∫ r in (τ : ℝ)..t,
      ((2 : ℂ) / flow z W ω r.toNNReal - ((2 / (e * U r.toNNReal) : ℝ) : ℂ))
  rw [hI, eq1, eq0, eqU]
  have hee : ((e : ℝ) : ℂ) * e = 1 := by
    rcases he2 with h | h <;> rw [h] <;> norm_num
  push_cast
  linear_combination (((W t ω : ℝ) : ℂ) - (W τ ω : ℝ)) * hee

/-- From a late clock time the drift acts up to the end of every level. -/
theorem sig_le_sg (hα : -((4 - a) / (2 * Real.sqrt a)) < α) {ω : Ω} (hω : ω ∈ H)
    {t0 : ℝ≥0} (h0 : ∀ x y : ℝ≥0, t0 ≤ x → x ≤ y → (y : ℝ≥0∞) < ζ ω →
      |2 * (flow z W ω y).arg - 2 * (flow z W ω x).arg|
          ≤ min (cc a α / (8 * (3 * cc a α + 2))) (1 / 8) ∧
      |Hf a α β z xL xR ρL ρR H W VL VR y ω - Hf a α β z xL xR ρL ρR H W VL VR x ω|
          ≤ min (cc a α / (8 * (3 * cc a α + 2))) (1 / 8) ∧
      |sx z H W y ω - sx z H W x ω| ≤ min (cc a α / (8 * (3 * cc a α + 2))) (1 / 8))
    (n : ℕ) (q : ℝ≥0) (hτ0 : t0 ≤ (clock c).tau n q ω) (k : ℕ) :
    sig H T z B W VL VR xL xR (n + k) ω ≤ sg c n q k ω := by
  have hG := c.h.sub hω
  have hcc := cc_pos c.S.ha hα
  set F := fam c n q k with hF
  set e := sd c n q ω with he
  set τ := (clock c).tau n q ω with hτ
  set s := sg c n q k ω with hs
  have hτs : τ ≤ s := clock_tau_le c n q k ω
  have hsσ : s = F.σ e ω := sg_eq c n q k ω
  have hsρ : s ≤ sig H T z B W VL VR xL xR (n + k) ω := by
    rw [hsσ]
    exact F.σ_le e ω
  have hsT := (tau_lt_sig_level c n q hω k (s := s) le_rfl).1
  have hsζ := (tau_lt_sig_level c n q hω k (s := s) le_rfl).2
  have hxy : (τ : ℝ) ≤ s := NNReal.coe_le_coe.2 hτs
  have hmem : ∀ r ∈ Icc (τ : ℝ) s, τ ≤ r.toNNReal ∧ r.toNNReal ≤ s := fun r hr =>
    ⟨(Real.le_toNNReal_iff_coe_le (τ.coe_nonneg.trans hr.1)).2 hr.1,
      Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hxi : ∀ t : ℝ≥0, t ≤ s → F.ξ t ω = flow z W ω t := fun t ht =>
    xiS_eq (n + k) hω (ht.trans hsT)
  have hgood : ∀ t : ℝ≥0, τ ≤ t → t ≤ s →
      |F.gm e t ω - π| ≤ 5 / 8 ∧ 0 < F.U e t ω := fun t a1 a2 => by
    have h := F.good_of_le (ω := ω) (s := t) a1 (by rw [side_fam, ← he, ← hsσ]; exact a2)
    rw [side_fam, ← he] at h
    have := F.δ_pos
    exact ⟨h.1, by linarith [h.2.2]⟩
  set ξ := fun r : ℝ => F.ξ r.toNNReal ω with hξ
  set U := fun r : ℝ => F.U e r.toNNReal ω with hU
  have hsx : sx z H W s ω - sx z H W τ ω
      = ∫ r in (τ : ℝ)..s, clk (flow z W ω r.toNNReal) := by
    have hc := intg_flow c.S c.h clk (fun w hw => cont_clk hw) hG hsζ
    have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ s →
        IntervalIntegrable (fun r : ℝ => clk (flow z W ω r.toNNReal)) volume 0 t :=
      fun t a1 a2 => (hc.mono (Icc_subset_Icc le_rfl a2)).intervalIntegrable_of_Icc a1
    unfold sx
    rw [if_pos hω, if_pos hω, intervalIntegral.integral_interval_sub_left
      (h1 s s.coe_nonneg le_rfl) (h1 τ τ.coe_nonneg hxy)]
  have hcongr : ∀ g : ℂ → ℝ, ∫ r in (τ : ℝ)..s, g (ξ r)
      = ∫ r in (τ : ℝ)..s, g (flow z W ω r.toNNReal) := fun g => by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hxy] at hr
    exact congrArg g (hxi _ (hmem r hr).2)
  have hend := h0 τ s hτ0 hτs hsζ
  have key : |gam e (ξ s) (U s) - gam e (ξ τ) (U τ)| ≤ 1 / 4 := by
    refine angle_bound (x := (τ : ℝ)) (y := (s : ℝ)) (cc := cc a α) (e := e) (ξ := ξ) (U := U)
      (dH := Hf a α β z xL xR ρL ρR H W VL VR s ω - Hf a α β z xL xR ρL ρR H W VL VR τ ω)
      hxy hcc (sd_or c n q ω) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (F.cξ ω).comp continuous_real_toNNReal
    · exact (F.cU e ω).comp continuous_real_toNNReal
    · exact fun r => F.pos r.toNNReal ω
    · exact fun r hr => (hgood _ (hmem r hr).1 (hmem r hr).2).2
    · intro t ht
      obtain ⟨t', rfl⟩ : ∃ t' : ℝ≥0, (t' : ℝ) = t :=
        ⟨t.toNNReal, Real.coe_toNNReal t (τ.coe_nonneg.trans ht.1)⟩
      have a1 : τ ≤ t' := NNReal.coe_le_coe.1 ht.1
      have a2 : t' ≤ s := NNReal.coe_le_coe.1 ht.2
      simp only [hξ, hU, Real.toNNReal_coe]
      rw [hxi t' a2, hxi τ hτs, diff_eqn c n q k hω a1 a2]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      have hr' : r.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans a2
      simp only [hxi _ hr']
      rfl
    · intro r hr
      have h := (hgood _ (hmem r hr).1 (hmem r hr).2).1
      refine abs_cot_le_one ?_
      have e1 : F.gm e r.toNNReal ω = gam e (ξ r) (U r) := rfl
      rw [e1] at h
      rw [show gam e (ξ r) (U r) / 2 - π / 2 = (gam e (ξ r) (U r) - π) / 2 by ring, abs_div,
        abs_two]
      linarith
    · have hb := balance c.S c.h hω (α := α) (β := β) (ρL := ρL) (ρR := ρR)
        (x := (τ : ℝ)) (y := (s : ℝ)) τ.coe_nonneg hxy (by rwa [Real.toNNReal_coe])
      simp only [Real.toNNReal_coe] at hb
      have i1 : ∫ r in (τ : ℝ)..s, cos (ξ r).arg / sin (ξ r).arg * (4 * ((ξ r)⁻¹).im ^ 2)
          = ∫ r in (τ : ℝ)..s, cos (flow z W ω r.toNNReal).arg
              / sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal) :=
        hcongr fun w => cos w.arg / sin w.arg * (4 * (w⁻¹).im ^ 2)
      have e1 : ξ s = flow z W ω s := by simp only [hξ, Real.toNNReal_coe]; exact hxi s le_rfl
      have e0 : ξ τ = flow z W ω τ := by simp only [hξ, Real.toNNReal_coe]; exact hxi τ hτs
      rw [i1, e1, e0, hb]
      unfold Hf
      linear_combination (Real.sqrt a * β) * hsx
    · refine hend.2.1.trans ((min_le_left _ _).trans le_rfl)
    · have e1 : ξ s = flow z W ω s := by simp only [hξ, Real.toNNReal_coe]; exact hxi s le_rfl
      have e0 : ξ τ = flow z W ω τ := by simp only [hξ, Real.toNNReal_coe]; exact hxi τ hτs
      rw [e1, e0]
      exact hend.1.trans (min_le_left _ _)
    · have i1 : ∫ r in (τ : ℝ)..s, 4 * ((ξ r)⁻¹).im ^ 2
          = ∫ r in (τ : ℝ)..s, clk (flow z W ω r.toNNReal) :=
        hcongr fun w => 4 * (w⁻¹).im ^ 2
      rw [i1, ← hsx]
      exact (le_abs_self _).trans (hend.2.2.trans (min_le_right _ _))
  have hZ : F.Z e s ω < 0 := by
    have k1 : |F.gm e s ω - F.gm e τ ω| ≤ 1 / 4 := by
      have e1 : F.gm e s ω = gam e (ξ s) (U s) := by
        simp only [hξ, hU, Real.toNNReal_coe]
        rfl
      have e0 : F.gm e τ ω = gam e (ξ τ) (U τ) := by
        simp only [hξ, hU, Real.toNNReal_coe]
        rfl
      rwa [e1, e0]
    have k2 : F.ck s ω - F.ck τ ω = sx z H W s ω - sx z H W τ ω := by
      change sx z H W (min s (sig H T z B W VL VR xL xR (n + k) ω)) ω
        - sx z H W (min τ (sig H T z B W VL VR xL xR (n + k) ω)) ω = _
      rw [min_eq_left hsρ, min_eq_left (hτs.trans hsρ)]
    have k3 : sx z H W s ω - sx z H W τ ω ≤ 1 / 8 :=
      (le_abs_self _).trans (hend.2.2.trans (min_le_right _ _))
    have em : min s (F.τ ω) = τ := min_eq_right hτs
    unfold In.Z
    rw [em, k2]
    exact max_lt (by linarith) (by linarith)
  have hm := F.σ_mem e ω
  rw [← hsσ] at hm
  exact hm.resolve_left (not_le.2 hZ)

/-- On a full event some clock time has drifts which act up to the end of every level. -/
theorem exit_never (hα : -((4 - a) / (2 * Real.sqrt a)) < α) :
    ∀ᵐ ω ∂P, ω ∈ H → ∃ (n : ℕ) (r : ℚ), 0 < (clock c).tau n (r : ℝ).toNNReal ω ∧
      ∀ k, sig H T z B W VL VR xL xR (n + k) ω ≤ sg c n (r : ℝ).toNNReal k ω := by
  have hcc := cc_pos c.S.ha hα
  filter_upwards [ae_conv c.S c.h c.hle c.hB c.hH hα] with ω hconv hω
  obtain ⟨t0, ht0, h0⟩ := hconv hω (min (cc a α / (8 * (3 * cc a α + 2))) (1 / 8))
    (lt_min (by positivity) (by norm_num))
  obtain ⟨t1, h01, h1ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht0
  have h01' : t0 < t1 := ENNReal.coe_lt_coe.1 h01
  obtain ⟨n, hn⟩ := exists_sig_ge c.S c.h hω h1ζ
  have ht1 : t1 ≤ sig H T z B W VL VR xL xR n ω := hn n le_rfl
  have ht0n : t0 ≤ sig H T z B W VL VR xL xR n ω := h01'.le.trans ht1
  have hmono := (clock c).strict n ω
  have hs01 : sx z H W t0 ω < sx z H W t1 ω := hmono (mem_Iic.2 ht0n) (mem_Iic.2 ht1) h01'
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn hs01
  have hs00 : 0 ≤ sx z H W t0 ω := (clock c).s_nonneg ht0n
  have hr : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ (hs00.trans hr0.le)
  set τ := (clock c).tau n (r : ℝ).toNNReal ω with hτ
  have hτσ : τ ≤ sig H T z B W VL VR xL xR n ω := (clock c).tau_le n _ ω
  have hsτ : sx z H W τ ω = r := by
    rw [hτ, (clock c).s_tau n _ ω, hr]
    exact min_eq_left (hr1.le.trans (hmono.monotoneOn (mem_Iic.2 ht1) self_mem_Iic ht1))
  have h0τ : t0 < τ := by
    by_contra h
    push Not at h
    have := hmono.monotoneOn (mem_Iic.2 hτσ) (mem_Iic.2 ht0n) h
    linarith
  refine ⟨n, r, lt_of_le_of_lt zero_le' h0τ, fun k => ?_⟩
  exact sig_le_sg c hα hω h0 n _ h0τ.le k

include c in
/-- **On a full event the driving function after some time before the end is a driver generated by
a curve which lives at least as long.** -/
theorem ae_restart (hα : -((4 - a) / (2 * Real.sqrt a)) < α) :
    ∀ᵐ ω ∂P, ω ∈ H → ∃ (τ : ℝ≥0) (f : ℝ≥0 → ℝ) (L : ℝ≥0∞), 0 < τ ∧ (τ : ℝ≥0∞) < ζ ω ∧
      0 < L ∧ TraceEvent f L ∧
      (∀ S : ℝ≥0, (S : ℝ≥0∞) = L → ∃ w₀ : ℝ, Tendsto f (𝓝[<] S) (𝓝 w₀)) ∧
      ContinuousOn f {t | (t : ℝ≥0∞) < L} ∧ f 0 = 0 ∧ ζ ω - τ ≤ L ∧
      ∀ t : ℝ≥0, (τ : ℝ≥0∞) + t < ζ ω → f t = W (τ + t) ω - W τ ω := by
  filter_upwards [ae_follows c, exit_never c hα] with ω h1 h2 hω
  obtain ⟨n, r, hτ0, h3⟩ := h2 hω
  obtain ⟨f, L, F⟩ := h1 n r hω hτ0
  set q := (r : ℝ).toNNReal with hq
  set τ := (clock c).tau n q ω with hτ
  have key : ∀ t : ℝ≥0, (τ : ℝ≥0∞) + t < ζ ω →
      ∃ k, (t : ℝ≥0∞) < (sg c n q k ω : ℝ≥0∞) - τ := fun t ht => by
    obtain ⟨t', a1, a2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨n0, hn0⟩ := exists_sig_ge c.S c.h hω a2
    refine ⟨n0, lt_tsub_iff_right.2 ?_⟩
    rw [add_comm]
    refine a1.trans_le (ENNReal.coe_le_coe.2 ?_)
    exact (hn0 (n + n0) (Nat.le_add_left _ _)).trans (h3 n0)
  refine ⟨τ, f, L, hτ0, (tau_lt_sig_level c n q hω 0 (clock_tau_le c n q 0 ω)).2, F.pos,
    F.trace, F.lim, F.cont, F.zero, ?_, fun t ht => ?_⟩
  · refine le_of_forall_lt fun x hx => ?_
    lift x to ℝ≥0 using ne_top_of_lt hx
    have hx' := lt_tsub_iff_right.1 hx
    rw [add_comm] at hx'
    obtain ⟨k, hk⟩ := key x hx'
    exact hk.trans_le (F.le k)
  · obtain ⟨k, hk⟩ := key t ht
    exact F.eq k t hk

end IGBlueprint.PrintedIV.EndFamily
