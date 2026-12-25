import IGBlueprint.Lib.PrintedR4AEndVals
import IGBlueprint.Lib.PrintedR4AEndClock
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-!
# The martingales of the end limit

`M` and its bracket `s` satisfy the hypotheses of the clock.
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

section Adapted

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
  (hle : 𝓕 ≤ 𝓖) [𝓖.IsRightContinuous]
include S h hle

theorem measurable_min_sig (n : ℕ) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => min t (sig H T z B W VL VR xL xR n ω) := by
  letI : MeasurableSpace Ω := 𝓖 t
  refine measurable_of_Iic fun c => ?_
  by_cases hc : t ≤ c
  · have e : (fun ω => min t (sig H T z B W VL VR xL xR n ω)) ⁻¹' Iic c = univ :=
      eq_univ_of_forall fun ω => (min_le_left _ _).trans hc
    rw [e]
    exact MeasurableSet.univ
  · have e : (fun ω => min t (sig H T z B W VL VR xL xR n ω)) ⁻¹' Iic c
        = {ω | (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} := by
      ext ω
      simp [hc]
      exact WithTop.coe_le_coe.symm
    rw [e]
    exact 𝓖.mono (not_le.1 hc).le _ (isStoppingTime_sig S h hle n c)

theorem meas_Lam (n : ℕ) (t : ℝ≥0) : Measurable[𝓖 t] (Lam S H T n t) := by
  letI : MeasurableSpace Ω := 𝓖 t
  obtain ⟨g, hg⟩ : ∃ g : ℝ × Ω → St (Fin nL ⊕ Fin nR), g = fun p =>
      if p.1 ≤ ((min t (sig H T z B W VL VR xL xR n p.2) : ℝ≥0) : ℝ) then
        lamF a α β (cc a α) (Sum.elim ρL ρR) (xiS H T z W n (min p.1.toNNReal t) p.2)
          (uS H T W VL VR n (min p.1.toNNReal t) p.2)
      else 0 := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    refine Measurable.ite (measurableSet_le measurable_fst
      ((NNReal.continuous_coe.measurable.comp (measurable_min_sig S h hle n t)).comp
        measurable_snd)) ?_ measurable_const
    have h1 : Measurable fun p : ℝ × Ω => xiS H T z W n (min p.1.toNNReal t) p.2 :=
      meas_uncurry_min (𝓖 := 𝓖) (cont_xiS S h n) (meas_xiS S h hle n) t
    have h2 : Measurable fun p : ℝ × Ω => uS H T W VL VR n (min p.1.toNNReal t) p.2 :=
      Measurable.of_eval fun i =>
        (meas_uncurry_min (𝓖 := 𝓖) (cont_vS S h n i) (meas_vS S h hle n i) t).sub
          (meas_uncurry_min (𝓖 := 𝓖) (cont_wS S h n) (meas_wS S h hle n) t)
    exact meas_lamF_comp a α β (cc a α) (Sum.elim ρL ρR) h1 h2
  have hint : StronglyMeasurable fun ω => ∫ r, g (r, ω) ∂(volume.restrict (Ioc (0 : ℝ) t)) :=
    hgm.stronglyMeasurable.integral_prod_left'
  have e : Lam S H T n t
      = fun ω => lam0 z xL xR + ∫ r, g (r, ω) ∂(volume.restrict (Ioc (0 : ℝ) t)) := by
    funext ω
    unfold Lam
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr' : min r.toNNReal t = r.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have e2 : (0 < r ∧ r ≤ (sig H T z B W VL VR xL xR n ω : ℝ))
        ↔ r ≤ ((min t (sig H T z B W VL VR xL xR n ω) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_min, le_min_iff]
      exact ⟨fun h' => ⟨hr.2, h'.2⟩, fun h' => ⟨hr.1, h'.2⟩⟩
    simp only [hg, hr', lam, gdr]
    exact if_congr e2 rfl rfl
  rw [e]
  exact measurable_const.add hint.measurable

theorem meas_B_min (n : ℕ) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => B (min t (sig H T z B W VL VR xL xR n ω)) ω :=
  measurable_comp_time (𝓖 := 𝓖) (t := t) (X := B)
    (τ := fun ω => min t (sig H T z B W VL VR xL xR n ω))
    (fun r _ => (S.bm.2.1 r).mono (hle r) le_rfl) (measurable_min_sig S h hle n t)
    (fun _ => min_le_left _ _) fun ω => (S.Bc ω).continuousOn

/-- The exponential martingale of `M`, stopped. -/
theorem mart_exp [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓖 B P) (ha : 0 < a)
    (hH : ∀ᵐ ω ∂P, ω ∈ H) (n : ℕ) (a' : ℝ) :
    Martingale (fun t ω => Real.exp
      (a' * Mx a α β z xL xR ρL ρR H W VL VR (min t (sig H T z B W VL VR xL xR n ω)) ω
        - a' ^ 2 * sx z H W (min t (sig H T z B W VL VR xL xR n ω)) ω / 2)) 𝓖 P := by
  set Φ := Phi0 z xL xR ρL ρR with hΦ
  set ρ := Sum.elim ρL ρR with hρ
  set K := lev xL xR z n with hK
  have hK0 : 0 < K := lev_pos S n
  set C := ‖(lam0 z xL xR : St (Fin nL ⊕ Fin nR))‖ + kay a α β ρL ρR K n + K with hC
  obtain ⟨F, hF, hFc, hFev⟩ := exists_test a' a Φ ρ hK0 C
  have hlam := fun ω => (integrable_lam S h n ω).1
  have hKb := fun ω => (integrable_lam S h n ω).2
  have hΛ : ∀ ω (t : ℝ≥0), Lam S H T n t ω
      = Lam S H T n 0 ω + ∫ r in (0 : ℝ)..t, lam S H T n r ω := fun ω t => by
    have e0 : Lam S H T n 0 ω = lam0 z xL xR := by
      unfold Lam
      rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    rw [e0]
    rfl
  have hM := Ito.martingale_itoDynkin hB S.Bc hF hFc (meas_Lam S h hle n) hlam hΛ hKb
  have hMc := fun ω => Ito.continuous_itoDynkinProcess S.Bc hF hFc hlam hΛ ω
  have hS := InteractingSLE.Martingale.stoppedProcess_of_rightContinuous hM
    (fun ω t => (hMc ω).continuousWithinAt) (isStoppingTime_sig S h hle n)
  have had : StronglyAdapted 𝓖 fun t ω => Real.exp
      (a' * Mx a α β z xL xR ρL ρR H W VL VR (min t (sig H T z B W VL VR xL xR n ω)) ω
        - a' ^ 2 * sx z H W (min t (sig H T z B W VL VR xL xR n ω)) ω / 2) := by
    intro t
    refine Measurable.stronglyMeasurable ?_
    beta_reduce
    have e : (fun ω => Real.exp
          (a' * Mx a α β z xL xR ρL ρR H W VL VR (min t (sig H T z B W VL VR xL xR n ω)) ω
            - a' ^ 2 * sx z H W (min t (sig H T z B W VL VR xL xR n ω)) ω / 2))
        = fun ω => if ω ∈ H then Real.exp (expo a' a Φ ρ
            (Lam S H T n t ω, B (min t (sig H T z B W VL VR xL xR n ω)) ω)) else 1 := by
      funext ω
      by_cases hω : ω ∈ H
      · obtain ⟨-, -, h3, h4⟩ := state_at S h n hω
          (min_le_right t (sig H T z B W VL VR xL xR n ω))
        rw [if_pos hω, expo_eq, h3, h4, Lam_stop S h n t ω]
      · simp only [Mx, sx, if_neg hω, mul_zero, zero_div, sub_zero, Real.exp_zero]
    rw [e]
    letI : MeasurableSpace Ω := 𝓖 t
    have hHm : MeasurableSet H := 𝓖.mono zero_le _ h.H0
    refine Measurable.ite hHm (Real.measurable_exp.comp ?_) measurable_const
    exact (meas_expo a' a Φ ρ).comp
      ((meas_Lam S h hle n t).prodMk (meas_B_min S h hle n t))
  have heq : ∀ t : ℝ≥0, stoppedProcess (Ito.itoDynkinProcess F (Lam S H T n) (lam S H T n) B)
        (fun ω => (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0)) t
      =ᵐ[P] fun ω => Real.exp
        (a' * Mx a α β z xL xR ρL ρR H W VL VR (min t (sig H T z B W VL VR xL xR n ω)) ω
          - a' ^ 2 * sx z H W (min t (sig H T z B W VL VR xL xR n ω)) ω / 2) := by
    intro t
    have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
      filter_upwards [hH] with ω hω
      exact B_zero S h hω
    filter_upwards [hH, hB0] with ω hω _
    set c := min t (sig H T z B W VL VR xL xR n ω) with hc
    have hcs : c ≤ sig H T z B W VL VR xL xR n ω := min_le_right _ _
    have est : stoppedProcess (Ito.itoDynkinProcess F (Lam S H T n) (lam S H T n) B)
          (fun ω => (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0)) t ω
        = Ito.itoDynkinProcess F (Lam S H T n) (lam S H T n) B c ω := by
      show Ito.itoDynkinProcess F (Lam S H T n) (lam S H T n) B
        (min (t : WithTop ℝ≥0) (sig H T z B W VL VR xL xR n ω : WithTop ℝ≥0)).untopA ω = _
      rw [← WithTop.coe_min]
      rfl
    have htest : ∀ s : ℝ≥0, s ≤ sig H T z B W VL VR xL xR n ω →
        F =ᶠ[𝓝 (Lam S H T n s ω, B s ω)] fun q => Real.exp (expo a' a Φ ρ q) := by
      intro s hs
      obtain ⟨h1, h2, -, -⟩ := state_at S h n hω hs
      obtain ⟨hb, him⟩ := le_lev S h n hω hs
      have hsτ : s ≤ tau H T n ω := hs.trans (sig_le_tau n ω)
      have hx : xiS H T z W n s ω = flow z W ω s := by
        simp only [xiS, stp, if_pos hω, min_eq_left hsτ]
      have hpos : 0 < (flow z W ω s).im := hx ▸ im_xiS_pos S h n s ω
      have hlow : 1 / K ≤ (flow z W ω s).im := by
        rw [hx] at him
        rw [one_div]
        exact inv_le_of_inv_le₀ hpos him
      refine hFev _ ?_ (h1.symm ▸ hlow) fun i => ?_
      · refine (norm_prod_le_iff).2 ⟨?_, ?_⟩
        · show ‖Lam S H T n s ω‖ ≤ C
          have hi : ‖∫ r in (0 : ℝ)..s, lam S H T n r ω‖ ≤ kay a α β ρL ρR K n := by
            refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
            exact (setIntegral_le_integral (hlam ω).norm
              (Eventually.of_forall fun _ => norm_nonneg _)).trans (hKb ω)
          refine (norm_add_le _ _).trans ?_
          rw [hC]
          linarith
        · show ‖B s ω‖ ≤ C
          have h0 : 0 ≤ kay a α β ρL ρR K n :=
            (integral_nonneg fun _ => norm_nonneg _).trans (hKb ω)
          rw [Real.norm_eq_abs, hC]
          have := norm_nonneg (lam0 z xL xR : St (Fin nL ⊕ Fin nR))
          linarith
      · show 1 / K ≤ ((Lam S H T n s ω).2.1 i).im
        rw [h2 i, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hlow
    have hne : ∀ᵐ r : ℝ ∂volume, ∀ i : Fin nL ⊕ Fin nR,
        0 ≤ r → (r.toNNReal : ℝ≥0∞) < ζ ω → W r.toNNReal ω ≠ vv VL VR i r.toNNReal ω := by
      obtain ⟨-, -, -, -, -, -, -, -, hzL, hzR, -⟩ := S.path ω (h.sub hω)
      refine ae_all_iff.2 fun i => ?_
      rcases i with i | i
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hzL i)] with r hr h0 hζ heq'
        exact hr ⟨h0, hζ, heq'⟩
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hzR i)] with r hr h0 hζ heq'
        exact hr ⟨h0, hζ, heq'⟩
    have hint0 : (∫ r in (0 : ℝ)..c,
        Ito.itoGen F (Lam S H T n r.toNNReal ω, B r.toNNReal ω) (lam S H T n r ω)) = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [hne] with r hr hmem
      rw [uIoc_of_le (NNReal.coe_nonneg _)] at hmem
      have hsc : r.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 hmem.2
      have hs := hsc.trans hcs
      have hsτ : r.toNNReal ≤ tau H T n ω := hs.trans (sig_le_tau n ω)
      obtain ⟨h1, h2, -, -⟩ := state_at S h n hω hs
      have hx : xiS H T z W n r.toNNReal ω = flow z W ω r.toNNReal := by
        simp only [xiS, stp, if_pos hω, min_eq_left hsτ]
      have hlamr : lam S H T n r ω = lamF a α β (cc a α) ρ (flow z W ω r.toNNReal)
          (uS H T W VL VR n r.toNNReal ω) := by
        have hle' : r ≤ (sig H T z B W VL VR xL xR n ω : ℝ) :=
          hmem.2.trans (NNReal.coe_le_coe.2 hcs)
        unfold lam
        rw [if_pos ⟨hmem.1, hle'⟩, ← hx]
        rfl
      have hζ : (r.toNNReal : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsτ) (tau_lt h n hω)
      have hu : ∀ i, uS H T W VL VR n r.toNNReal ω i ≠ 0 := fun i => by
        have e : uS H T W VL VR n r.toNNReal ω i
            = vv VL VR i r.toNNReal ω - W r.toNNReal ω := by
          simp only [uS, vS, wS, stp, if_pos hω, min_eq_left hsτ]
        rw [e, sub_ne_zero]
        exact (hr i hmem.1.le hζ).symm
      rw [hlamr]
      exact itoGen_eq_zero a' a α β (cc a α) Φ ρ ha (by unfold cc; ring) hF (htest _ hs) h1
        (hx ▸ im_xiS_pos S h n r.toNNReal ω) hu h2
    rw [est]
    unfold Ito.itoDynkinProcess
    rw [hint0, sub_zero, (htest c hcs).self_of_nhds]
    obtain ⟨-, -, h3, h4⟩ := state_at S h n hω hcs
    beta_reduce
    rw [expo_eq, h3, h4]
  exact ⟨had, fun i j hij =>
    ((condExp_congr_ae (heq j).symm).trans (hS.2 i j hij)).trans (heq i)⟩

end Adapted

end IGBlueprint.PrintedIV.EndMart
