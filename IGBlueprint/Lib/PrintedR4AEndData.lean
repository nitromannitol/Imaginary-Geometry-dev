import IGBlueprint.Lib.PrintedR4AEndMart

/-!
# The data of the clock for the end limit
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

theorem meas_mfun {ι : Type*} [Fintype ι] (a Φ : ℝ) (ρ : ι → ℝ) :
    Measurable (mfun (ι := ι) a Φ ρ) := by
  have h4 : Measurable fun p : St ι × ℝ => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have e : mfun (ι := ι) a Φ ρ = fun p => expo 1 a Φ ρ p + p.1.2.2.2 / 2 := by
    funext p
    rw [expo_eq]
    ring
  rw [e]
  exact (meas_expo 1 a Φ ρ).add (h4.div_const 2)

theorem ne_zero_of_im {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := fun h => by
  rw [h] at hw
  exact lt_irrefl _ hw

theorem cont_drf (a α β : ℝ) {w : ℂ} (hw : 0 < w.im) : ContinuousAt (drf a α β) w := by
  have hi : ContinuousAt (fun x : ℂ => x⁻¹) w := continuousAt_inv₀ (ne_zero_of_im hw)
  have hre : ContinuousAt (fun x : ℂ => (x⁻¹).re) w := Complex.continuous_re.continuousAt.comp hi
  have him : ContinuousAt (fun x : ℂ => (x⁻¹).im) w := Complex.continuous_im.continuousAt.comp hi
  exact ((continuousAt_const.mul hre).mul him).neg.add (continuousAt_const.mul (him.pow 2))

theorem cont_clk {w : ℂ} (hw : 0 < w.im) : ContinuousAt clk w := by
  have hi : ContinuousAt (fun x : ℂ => x⁻¹) w := continuousAt_inv₀ (ne_zero_of_im hw)
  have him : ContinuousAt (fun x : ℂ => (x⁻¹).im) w := Complex.continuous_im.continuousAt.comp hi
  exact continuousAt_const.mul (him.pow 2)

theorem clk_pos {w : ℂ} (hw : 0 < w.im) : 0 < clk w := by
  have : (w⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 hw.ne') (Complex.normSq_pos.2 (ne_zero_of_im hw)).ne'
  exact mul_pos (by norm_num) (sq_pos_iff.2 this)

theorem sig_off (n : ℕ) {ω : Ω} (hω : ω ∉ H) : sig H T z B W VL VR xL xR n ω = 0 :=
  le_antisymm ((sig_le_tau n ω).trans_eq (by rw [tau, if_neg hω])) zero_le

theorem xiS_eq (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0} (hs : s ≤ tau H T n ω) :
    xiS H T z W n s ω = flow z W ω s := by
  simp only [xiS, stp, if_pos hω, min_eq_left hs]

theorem int_flow (f : ℂ → ℝ) (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0} (hs : s ≤ tau H T n ω) :
    ∫ r in (0 : ℝ)..s, f (flow z W ω r.toNNReal)
      = ∫ r in (0 : ℝ)..s, f (xiS H T z W n r.toNNReal ω) := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
  have : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
  exact congrArg f (xiS_eq n hω (this.trans hs)).symm

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

theorem cont_comp (f : ℂ → ℝ) (hf : ∀ w : ℂ, 0 < w.im → ContinuousAt f w) (n : ℕ) (ω : Ω) :
    Continuous fun r : ℝ => f (xiS H T z W n r.toNNReal ω) :=
  continuous_iff_continuousAt.2 fun r =>
    (hf _ (im_xiS_pos S h n r.toNNReal ω)).comp (f := fun r : ℝ => xiS H T z W n r.toNNReal ω)
      ((cont_xiS S h n ω).comp continuous_real_toNNReal).continuousAt

theorem cont_Mx (n : ℕ) (ω : Ω) :
    ContinuousOn (Mx a α β z xL xR ρL ρR H W VL VR · ω)
      (Iic (sig H T z B W VL VR xL xR n ω)) := by
  by_cases hω : ω ∈ H
  swap
  · have e : (Mx a α β z xL xR ρL ρR H W VL VR · ω) = fun _ => 0 := funext fun s => if_neg hω
    rw [e]
    exact continuousOn_const
  have harg : ∀ f : ℝ≥0 → ℂ, Continuous f → (∀ s, 0 < (f s).im) → Continuous fun s => (f s).arg :=
    fun f hf him => continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (him s).ne'))).comp
        hf.continuousAt
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0 → ℝ, g = fun s => (2 * (xiS H T z W n s ω).arg
      + ∑ i, Sum.elim ρL ρR i * (xiS H T z W n s ω + (wS H T W n s ω : ℂ)
          - (vS H T VL VR n i s ω : ℂ)).arg
      - Phi0 z xL xR ρL ρR
      + ∫ r in (0 : ℝ)..s, drf a α β (xiS H T z W n r.toNNReal ω)) / Real.sqrt a := ⟨_, rfl⟩
  have hgc : Continuous g := by
    have h1 := harg _ (cont_xiS S h n ω) fun s => im_xiS_pos S h n s ω
    have h2 : ∀ i, Continuous fun s => (xiS H T z W n s ω + (wS H T W n s ω : ℂ)
        - (vS H T VL VR n i s ω : ℂ)).arg := fun i => by
      refine harg _ (((cont_xiS S h n ω).add
        (Complex.continuous_ofReal.comp (cont_wS S h n ω))).sub
          (Complex.continuous_ofReal.comp (cont_vS S h n i ω))) fun s => ?_
      simpa using im_xiS_pos S h n s ω
    have h3 : Continuous fun s : ℝ≥0 =>
        ∫ r in (0 : ℝ)..s, drf a α β (xiS H T z W n r.toNNReal ω) :=
      (intervalIntegral.continuous_primitive (fun x y =>
        (cont_comp S h _ (fun w hw => cont_drf a α β hw) n ω).intervalIntegrable x y) 0).comp
        NNReal.continuous_coe
    rw [hg]
    exact ((((h1.const_mul 2).add (continuous_finsetSum _ fun i _ => (h2 i).const_mul _)).sub
      continuous_const).add h3).div_const _
  refine hgc.continuousOn.congr fun s hs => ?_
  have hs' : s ≤ tau H T n ω := (mem_Iic.1 hs).trans (sig_le_tau n ω)
  have e1 : wS H T W n s ω = W s ω := by simp only [wS, stp, if_pos hω, min_eq_left hs']
  have e2 : ∀ i, vS H T VL VR n i s ω = vv VL VR i s ω := fun i => by
    simp only [vS, stp, if_pos hω, min_eq_left hs']
  unfold Mx
  rw [if_pos hω, int_flow (drf a α β) n hω hs', hg]
  simp only [xiS_eq n hω hs', e1, e2]

theorem sx_eq (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0} (hs : s ≤ tau H T n ω) :
    sx z H W s ω = ∫ r in (0 : ℝ)..s, clk (xiS H T z W n r.toNNReal ω) := by
  unfold sx
  rw [if_pos hω, int_flow clk n hω hs]

theorem cont_sx (n : ℕ) (ω : Ω) :
    ContinuousOn (sx z H W · ω) (Iic (sig H T z B W VL VR xL xR n ω)) := by
  by_cases hω : ω ∈ H
  swap
  · have e : (sx z H W · ω) = fun _ => 0 := funext fun s => if_neg hω
    rw [e]
    exact continuousOn_const
  have hc := cont_comp S h clk (fun w hw => cont_clk hw) n ω
  have h3 : Continuous fun s : ℝ≥0 => ∫ r in (0 : ℝ)..s, clk (xiS H T z W n r.toNNReal ω) :=
    (intervalIntegral.continuous_primitive (fun x y => hc.intervalIntegrable x y) 0).comp
      NNReal.continuous_coe
  exact h3.continuousOn.congr fun s hs =>
    sx_eq S h n hω ((mem_Iic.1 hs).trans (sig_le_tau n ω))

theorem strict_sx (n : ℕ) (ω : Ω) :
    StrictMonoOn (sx z H W · ω) (Iic (sig H T z B W VL VR xL xR n ω)) := by
  intro p hp q hq hpq
  by_cases hω : ω ∈ H
  swap
  · rw [sig_off n hω] at hq
    exact absurd (lt_of_lt_of_le hpq (mem_Iic.1 hq)) not_lt_zero
  have hc := cont_comp S h clk (fun w hw => cont_clk hw) n ω
  show sx z H W p ω < sx z H W q ω
  rw [sx_eq S h n hω ((mem_Iic.1 hp).trans (sig_le_tau n ω)),
    sx_eq S h n hω ((mem_Iic.1 hq).trans (sig_le_tau n ω)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (p : ℝ))
      (hc.intervalIntegrable (p : ℝ) (q : ℝ))]
  exact lt_add_of_pos_right _ (intervalIntegral.intervalIntegral_pos_of_pos
    (hc.intervalIntegrable _ _) (fun x => clk_pos (im_xiS_pos S h n x.toNNReal ω))
    (NNReal.coe_lt_coe.2 hpq))

theorem Mx_zero (ω : Ω) : Mx a α β z xL xR ρL ρR H W VL VR 0 ω = 0 := by
  by_cases hω : ω ∈ H
  swap
  · exact if_neg hω
  have hG := h.sub hω
  have hW : W 0 ω = 0 := (S.path ω hG).1
  have hv : ∀ i, vv VL VR i 0 ω = xx xL xR i := by
    obtain ⟨-, hL, hR, -⟩ := S.path ω hG
    rintro (i | i)
    · exact hL i
    · exact hR i
  unfold Mx Phi0
  rw [if_pos hω, flow_zero S hG]
  simp only [hW, hv, NNReal.coe_zero, intervalIntegral.integral_same, Complex.ofReal_zero,
    add_zero, sub_self, zero_div]

/-- The hypotheses of the clock hold. -/
theorem clock_data [IsProbabilityMeasure P] (hle : 𝓕 ≤ 𝓖) [𝓖.IsRightContinuous]
    (hB : IsFilteredBrownianReal 𝓖 B P) (hH : ∀ᵐ ω ∂P, ω ∈ H) :
    EndClock.Data 𝓖 P (fun n ω => sig H T z B W VL VR xL xR n ω)
      (Mx a α β z xL xR ρL ρR H W VL VR) (sx z H W) where
  stop := isStoppingTime_sig S h hle
  mono := sig_mono S h
  adM n t := by
    letI : MeasurableSpace Ω := 𝓖 t
    have hHm : MeasurableSet H := 𝓖.mono zero_le _ h.H0
    have e : (fun ω => Mx a α β z xL xR ρL ρR H W VL VR
        (min t (sig H T z B W VL VR xL xR n ω)) ω)
        = fun ω => if ω ∈ H then mfun a (Phi0 z xL xR ρL ρR) (Sum.elim ρL ρR)
            (Lam S H T n t ω, B (min t (sig H T z B W VL VR xL xR n ω)) ω) else 0 := by
      funext ω
      by_cases hω : ω ∈ H
      · rw [if_pos hω, (state_at S h n hω (min_le_right t _)).2.2.1, ← Lam_stop S h n t ω]
      · rw [if_neg hω]
        exact if_neg hω
    rw [e]
    exact Measurable.ite hHm ((meas_mfun a _ _).comp
      ((meas_Lam S h hle n t).prodMk (meas_B_min S h hle n t))) measurable_const
  ads n t := by
    letI : MeasurableSpace Ω := 𝓖 t
    have hHm : MeasurableSet H := 𝓖.mono zero_le _ h.H0
    have h4 : Measurable fun p : St (Fin nL ⊕ Fin nR) => p.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have e : (fun ω => sx z H W (min t (sig H T z B W VL VR xL xR n ω)) ω)
        = fun ω => if ω ∈ H then (Lam S H T n t ω).2.2.2 else 0 := by
      funext ω
      by_cases hω : ω ∈ H
      · rw [if_pos hω, (state_at S h n hω (min_le_right t _)).2.2.2, ← Lam_stop S h n t ω]
      · rw [if_neg hω]
        exact if_neg hω
    rw [e]
    exact Measurable.ite hHm (h4.comp (meas_Lam S h hle n t)) measurable_const
  le n ω := sig_le n ω
  cM := cont_Mx S h
  cs := cont_sx S h
  s0 ω := by simp [sx]
  M0 := Mx_zero S h
  strict := strict_sx S h
  mart n a' := mart_exp S h hle hB S.ha hH n a'

end Paths

end IGBlueprint.PrintedIV.EndMart
