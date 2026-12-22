import IGBlueprint.Lib.N28_1FinCol
import IGBlueprint.Lib.N20_1InteriorLaw
import IGBlueprint.Lib.LbMeanD

/-!
# Node 28.2, piece P10: a gap near an end collides soon

`LbMeanD` bounds the mean delay of the gap to an end, for `ρ < avoid q`, by the oscillation of a Lyapunov function `h`.
The function `h` is monotone, so the oscillation may be replaced by the difference of `h` between the start and the end
(`lintegral_sigL_le'`). This difference is small for a start close to the end. Hence, with probability close to one, a gap
which starts close enough to an end collides before a given time (`soon`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_2P10
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.LbHit IGBlueprint.Lib.LbMean IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique IGBlueprint.Lib.LbFin
open InteractingSLE
open IGBlueprint.Lib.N28_1Fin (Hit rtrj colTest mem_colTest_rtrj measurable_rtrj measurableSet_colTest)

/-! ### The Lyapunov function near the end -/

/-- The drop of the Lyapunov function from `y` to the end `2π`. -/
def Om (l β y : ℝ) : ℝ := Real.exp (2 * π * |l|) * (4 / (β + 1) * Real.cos (y / 4) ^ (β + 1) + (2 * π - y) / 4)

theorem ψF_nonneg {l β v : ℝ} (hβ1 : β ≤ 1) (hv : v ∈ Ico 0 (2 * π)) : 0 ≤ ψF l β v := by
  have hC : 0 < Real.cos (v / 4) := cos_pos_of_mem ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have hS : 0 ≤ Real.sin (v / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.1]) (by linarith [hv.2, Real.pi_pos])
  have h1 : Real.cos (v / 4) ≤ Real.cos (v / 4) ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hC (Real.cos_le_one _) hβ1
    rwa [Real.rpow_one] at this
  have h2 : Real.sin (v / 2) = 2 * Real.sin (v / 4) * Real.cos (v / 4) := by
    rw [show v / 2 = 2 * (v / 4) by ring, Real.sin_two_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  unfold pP
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hS, mul_nonneg hS hC.le]

theorem Om_nonneg {l β y : ℝ} (hβ : -1 < β) (hy : y ∈ Icc 0 (2 * π)) : 0 ≤ Om l β y := by
  have hC : 0 ≤ Real.cos (y / 4) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
  have h1 : 0 < 4 / (β + 1) := div_pos (by norm_num) (by linarith)
  unfold Om
  have := mul_nonneg h1.le (Real.rpow_nonneg hC (β + 1))
  exact mul_nonneg (Real.exp_pos _).le (by linarith [hy.2])

/-- The function drops by at most `Om` from `y`. -/
theorem fL_drop {l β y z : ℝ} (hβ : -1 < β) (hβ1 : β ≤ 1) (hy : y ∈ Ico 0 (2 * π)) (hz : z ∈ Ico 0 (2 * π)) :
    fL l β y - fL l β z ≤ Om l β y := by
  have hV : ∀ {a : ℝ}, a ∈ Ico 0 (2 * π) → a ∈ VV := fun ha => ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hI : ∀ a ∈ VV, IntervalIntegrable (ψF l β) volume 0 a := fun a ha =>
    ((continuousOn_ψF l β).mono (uIcc_subset_VV ha)).intervalIntegrable
  have e1 : fL l β y - fL l β z = ∫ v in y..z, ψF l β v := by
    unfold fL
    rw [← intervalIntegral.integral_interval_sub_left (hI z (hV hz)) (hI y (hV hy))]
    ring
  rw [e1]
  rcases le_total z y with h | h
  · rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_nonneg (f := ψF l β) (μ := volume) h fun v hv =>
      ψF_nonneg hβ1 ⟨hz.1.trans hv.1, hv.2.trans_lt hy.2⟩
    linarith [Om_nonneg (l := l) hβ (Ico_subset_Icc_self hy)]
  have hsub : uIcc y z ⊆ VV := by
    rw [uIcc_of_le h]
    exact fun v hv => hV ⟨hy.1.trans hv.1, hv.2.trans_lt hz.2⟩
  have hg : ContinuousOn (fun v => Real.sin (v / 4) * Real.cos (v / 4) ^ β) (uIcc y z) := fun v hv => by
    have hc := cos_pos_of_mem (hsub hv)
    exact ((Real.continuous_sin.comp (continuous_id.div_const 4)).continuousAt.mul
      ((Real.continuous_cos.comp (continuous_id.div_const 4)).continuousAt.rpow_const
        (Or.inl hc.ne'))).continuousWithinAt
  have hgI := hg.intervalIntegrable (μ := volume)
  have hQ : ∫ v in y..z, Real.sin (v / 4) * Real.cos (v / 4) ^ β = qQ β z - qQ β y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hasDerivAt_qQ hβ (hsub hv)) hgI
  have h2 : ∫ v in y..z, ψF l β v ≤ ∫ v in y..z, Real.exp (2 * π * |l|) *
      (Real.sin (v / 4) * Real.cos (v / 4) ^ β + 1 / 4) := by
    refine intervalIntegral.integral_mono_on h ((continuousOn_ψF l β).mono hsub).intervalIntegrable
      ((hgI.add intervalIntegrable_const).const_mul _) fun v hv => (le_abs_self _).trans (abs_ψF_le ?_)
    exact ⟨hy.1.trans hv.1, hv.2.trans hz.2.le⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hgI
    intervalIntegrable_const, hQ, intervalIntegral.integral_const, smul_eq_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h3 := (qQ_mem hβ (hV hz)).2
  have h4 : qQ β y = -(4 / (β + 1)) * Real.cos (y / 4) ^ (β + 1) := rfl
  rw [h4]
  linarith [hz.2]

theorem tendsto_Om (l : ℝ) {β : ℝ} (hβ : -1 < β) : Tendsto (Om l β) (𝓝 (2 * π)) (𝓝 0) := by
  have h1 : ContinuousAt (Om l β) (2 * π) := by
    have h2 : ContinuousAt (fun y : ℝ => Real.cos (y / 4) ^ (β + 1)) (2 * π) :=
      (Real.continuous_cos.comp (continuous_id.div_const 4)).continuousAt.rpow_const (Or.inr (by linarith))
    unfold Om
    exact continuousAt_const.mul ((continuousAt_const.mul h2).add (by fun_prop))
  have h3 : Om l β (2 * π) = 0 := by
    unfold Om
    rw [show 2 * π / 4 = π / 2 by ring, Real.cos_pi_div_two, Real.zero_rpow (by linarith)]
    simp
  have h4 := h1.tendsto
  rwa [h3] at h4

/-! ### The mean localizing time from a given start -/

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

/-- As `LbHyp.le_MH`, with a lower bound of the function in place of its oscillation. -/
theorem le_MH' (hH : LbHyp 𝓗 P κ m e x X B G) {q : ℝ} (he2 : e ^ 2 = q) {h h1 h2 : ℝ → ℝ} {V : Set ℝ}
    {lo hi g0 Osc c : ℝ} (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) (hc : ∀ y ∈ Icc lo hi, c ≤ h y) {s b2 n : ℝ}
    (hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), s * (y - b2) ≤ 0 → y ∈ Icc lo hi)
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) (ω : Ω) :
    g0 * (sigL X B G s b2 n T ω : ℝ) ≤ MH κ m e x X B G h s b2 n T T ω - c := by
  set σ := sigL X B G s b2 n T ω with hσdef
  have hxR := hside _ hH.hx hxs
  have hσT : σ ≤ T := hH.sigL_le s b2 n T ω
  have hm : min T σ = σ := min_eq_right hσT
  by_cases hω : ω ∈ G
  · have hXR : ∀ u : ℝ≥0, u ≤ σ → X u ω ∈ Icc lo hi := fun u hu =>
      hside _ (hH.hXI ω u) (hH.phiL_le hxs hn hω hu).1
    have hσ0 := σ.coe_nonneg
    have hgen : ∀ u ∈ uIcc (0 : ℝ) σ, Ito.itoGen (Φ e h)
        (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω) (lamL κ m X G u ω) =
        h1 (X u.toNNReal ω) * (κ * Real.cot (X u.toNNReal ω / 2) - m) +
          q / 2 * h2 (X u.toNNReal ω) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have hX := hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
      simp only [ΛL, lamL, hω, ite_true]
      rw [itoGen_Φ hL.hV hL.hC hL.hd1 hL.hd2 (by rw [sub_add_cancel]; exact hL.hR hX),
        sub_add_cancel, he2]
    have hcX : Continuous fun u : ℝ => X u.toNNReal ω := (hH.hXc ω).comp continuous_real_toNNReal
    have hc1 : ContinuousOn (fun u : ℝ => h1 (X u.toNNReal ω)) (uIcc 0 σ) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have hX := hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
      exact (ContinuousAt.comp (f := fun u : ℝ => X u.toNNReal ω) (x := u)
        (hL.hd2 _ (hL.hR hX)).continuousAt hcX.continuousAt).continuousWithinAt
    have hc2 : ContinuousOn (fun u : ℝ => h2 (X u.toNNReal ω)) (uIcc 0 σ) := by
      intro u hu
      rw [uIcc_of_le hσ0] at hu
      have hX := hXR _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
      exact (ContinuousAt.comp (f := fun u : ℝ => X u.toNNReal ω) (x := u)
        (hL.continuousOn_h2.continuousAt (hL.hV.mem_nhds (hL.hR hX))) hcX.continuousAt).continuousWithinAt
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
    have hos := hc _ (hXR σ le_rfl)
    simp only [MH, hm, ← hσdef]
    have hΦ : Φ e h (ΛL e x X B G σ ω, B σ ω) = h (X σ ω) := by
      simp only [Φ, ΛL, hω, ite_true, sub_add_cancel]
    rw [hΦ]
    linarith
  · have hσ0 : σ = 0 := hH.sigL_zero_of_not hω
    have hm0 : min T (sigL X B G s b2 n T ω) = 0 := by
      rw [← hσdef, hσ0]; exact min_eq_right zero_le
    rw [hσ0, NNReal.coe_zero, mul_zero]
    simp only [MH, hm0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
    simp only [Φ, ΛL, hω, ite_false, hH.hB0, mul_zero, add_zero]
    linarith [hc x hxR]

/-- **The mean localizing time**, with the drop of the function from the start. -/
theorem lintegral_sigL_le' [IsProbabilityMeasure P] (hH : LbHyp 𝓗 P κ m e x X B G) {q : ℝ} (he2 : e ^ 2 = q)
    {h h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc O : ℝ} (hL : LyD q κ m h h1 h2 V lo hi g0 Osc) (hg0 : 0 < g0)
    (hO : ∀ y ∈ Icc lo hi, h x - h y ≤ O) {s b2 n : ℝ}
    (hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), s * (y - b2) ≤ 0 → y ∈ Icc lo hi)
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) :
    ∫⁻ ω, (sigL X B G s b2 n T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (O / g0) := by
  have hM := hH.martingale_MH hL hside hxs hn T
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have e0 : (fun ω => MH κ m e x X B G h s b2 n T 0 ω) = fun _ => h x :=
    funext fun ω => hH.MH_zero h s b2 n T ω
  rw [e0, integral_const, probReal_univ, one_smul] at hint
  set g : Ω → ℝ := fun ω => (MH κ m e x X B G h s b2 n T T ω - (h x - O)) / g0 with hgdef
  have hgi : Integrable g P := ((hM.integrable T).sub (integrable_const _)).div_const g0
  have hle : ∀ ω, (sigL X B G s b2 n T ω : ℝ) ≤ g ω := fun ω => by
    simp only [hgdef]
    rw [le_div_iff₀ hg0]
    have := le_MH' hH he2 hL (c := h x - O) (fun y hy => by linarith [hO y hy]) hside hxs hn T ω
    linarith
  calc ∫⁻ ω, (sigL X B G s b2 n T ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
        lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hle ω)
    _ = ENNReal.ofReal (∫ ω, g ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hgi
          (ae_of_all _ fun ω => le_trans (NNReal.coe_nonneg _) (hle ω))).symm
    _ = ENNReal.ofReal (O / g0) := by
        congr 1
        simp only [hgdef]
        rw [integral_div, integral_sub (hM.integrable T) (integrable_const _), integral_const, probReal_univ,
          one_smul, ← hint]
        ring

end

/-! ### The mean delay to an end -/

/-- **The mean delay of the gap to an end** is at most the drop of the function from the start. -/
theorem mean_delay {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) :
    ∃ β > (-1 : ℝ), ∀ w, ∀ x ∈ Icc (0 : ℝ) (2 * π),
      (∫⁻ r, delay r.oneGap 0 ∂OneRadial q ρ μ w x) ≤
        ENNReal.ofReal (Om (-(2 * μ)) β (2 * π - x) / g0C q (2 * μ)) ∧
      (∫⁻ r, delay r.oneGap (2 * π) ∂OneRadial q ρ μ w x) ≤
        ENNReal.ofReal (Om (2 * μ) β x / g0C q (2 * μ)) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (ρ + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = -4 * κ / q := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκdef]; linarith
  have hβq : q * β = -4 * κ := by rw [hβdef]; field_simp
  have hβ0 : -1 < β := by
    rw [hβdef, lt_div_iff₀ hq]
    unfold avoid at hav
    rw [hκdef]
    linarith
  have hβ1 : β ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hl : q * (2 * μ) = 2 * (q * μ) := by ring
  have he2 : (-Real.sqrt q) ^ 2 = q := by rw [neg_sq, Real.sq_sqrt hq.le]
  have hg0 := g0C_pos hq (2 * μ)
  refine ⟨β, hβ0, fun w x hx => ?_⟩
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  have hf := measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  rw [← hκdef] at hH
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  rw [OneRadial, radial_eq_map hρ hx hB hBm hBc hB0]
  have hgap : ∀ ω ∈ Gd q ρ μ x B P,
      (radProc q ρ μ w x B ω).oneGap = fun t => Xg q ρ μ x B P t ω := fun ω hω => by
    funext t
    rw [radProc_of_mem hω, oneGap_build, Xg_of_mem hω]
  have hae : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ x B P := by
    rw [ae_iff]
    exact hnull
  -- a start at the level, and the limit over the localizing levels
  have hstart : ∀ {b : ℝ} {c : ℝ≥0∞}, x = b → ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P ≤ c := fun {b c} h => by
    calc ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P = ∫⁻ _, 0 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω
          rw [hgap ω hω]
          refine le_antisymm ?_ zero_le
          have := delay_le (X := fun t => Xg q ρ μ x B P t ω) (b := b) (v := 0)
            (by show Xg q ρ μ x B P 0 ω = b; rw [hH.X_zero hω, h])
          simpa using this
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  have hlim : ∀ {s b : ℝ} {c : ℝ≥0∞} (_ : s = 1 ∨ s = -1) (bN : ℕ → ℝ)
      (_ : ∀ y, s * (y - b) < 0 → ∀ᶠ N in atTop, s * (y - bN N) < 0) (_ : s * (x - b) < 0)
      (_ : ∀ N : ℕ, ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) s (bN N) N (N : ℝ≥0) ω : ℝ≥0∞) ∂P ≤ c),
      ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P ≤ c := fun {s b c} hs bN hbev hxb hint => by
    calc ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P
        ≤ ∫⁻ ω, liminf (fun N : ℕ => (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) s (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞)) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          rw [hgap ω hω]
          exact hH.delay_le_liminf hs bN hbev hω hxb
      _ ≤ liminf (fun N : ℕ => ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) s (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞) ∂P) atTop :=
          lintegral_liminf_le fun N => hH.measurable_sigL _ _ _ _
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hint)
  constructor <;> refine (lintegral_map_le _ hf.aemeasurable).trans ?_
  · rcases hx.1.eq_or_lt with h0 | h0
    · exact hstart h0.symm
    refine hlim (Or.inr rfl) (fun N => min x (1 / ((N : ℝ) + 1))) (fun y hy => ?_) (by linarith) fun N => ?_
    · filter_upwards [eventually_one_div_lt (show 0 < y by linarith)] with N hN
      linarith [min_le_right x (1 / ((N : ℝ) + 1))]
    · have hb0 : 0 < min x (1 / ((N : ℝ) + 1)) := lt_min h0 (by positivity)
      refine lintegral_sigL_le' hH he2 (downLy hq hκ hl hβq hβ0 hβ1 hb0) hg0 (fun y hy => ?_)
        (fun y hy h => ⟨by linarith, hy.2⟩) (by linarith [min_le_left x (1 / ((N : ℝ) + 1))])
        (Nat.cast_nonneg N) N
      exact fL_drop hβ0 hβ1 ⟨by linarith [hx.2], by linarith⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · rcases hx.2.eq_or_lt with h0 | h0
    · exact hstart h0
    refine hlim (Or.inl rfl) (fun N => max x (2 * π - 1 / ((N : ℝ) + 1))) (fun y hy => ?_) (by linarith) fun N => ?_
    · filter_upwards [eventually_one_div_lt (show 0 < 2 * π - y by linarith)] with N hN
      linarith [le_max_right x (2 * π - 1 / ((N : ℝ) + 1))]
    · have h1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
      have hb0 : max x (2 * π - 1 / ((N : ℝ) + 1)) < 2 * π := max_lt h0 (by linarith)
      refine lintegral_sigL_le' hH he2 (upLy hq hκ hl hβq hβ0 hβ1 hb0) hg0 (fun y hy => ?_)
        (fun y hy h => ⟨hy.1, by linarith⟩) (by linarith [le_max_left x (2 * π - 1 / ((N : ℝ) + 1))])
        (Nat.cast_nonneg N) N
      exact fL_drop hβ0 hβ1 ⟨hx.1, h0⟩ ⟨hy.1, hy.2.trans_lt hb0⟩

/-! ### An early collision -/

/-- **A gap which starts near an end collides soon.** -/
theorem soon {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ r > 0, ∀ w, ∀ x ∈ Icc (0 : ℝ) (2 * π), x ≤ r ∨ 2 * π - r ≤ x →
      OneRadial q ρ μ w x {r | rtrj r ∉ colTest 0 δ} ≤ η := by
  obtain ⟨β, hβ, hm⟩ := mean_delay (μ := μ) hq hρ hav
  have hδ' : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  -- a small mean delay to one of the ends is enough
  have key : ∀ w, ∀ x ∈ Icc (0 : ℝ) (2 * π), ∀ b, b = 0 ∨ b = 2 * π →
      (∫⁻ r, delay r.oneGap b ∂OneRadial q ρ μ w x) ≤ η * ENNReal.ofReal δ →
      OneRadial q ρ μ w x {r | rtrj r ∉ colTest 0 δ} ≤ η := by
    intro w x hx b hb h
    have hS : MeasurableSet {r : Radial | rtrj r ∉ colTest 0 δ} := measurable_rtrj (measurableSet_colTest 0 δ).compl
    have h1 : ENNReal.ofReal δ * OneRadial q ρ μ w x {r | rtrj r ∉ colTest 0 δ} ≤
        ∫⁻ r, delay r.oneGap b ∂OneRadial q ρ μ w x := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono_ae' hS ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [N20_1.ae_force_regularity (μ := μ) (w := w) hq hρ hx] with r hr hrS
      refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      by_contra! hlt
      refine hrS ((mem_colTest_rtrj hr.2.1 hδ.le).2 ⟨u, ?_, ?_⟩)
      · exact (ENNReal.coe_lt_coe.1 hlt).le
      · unfold Hit
        rwa [hu]
    rw [mul_comm] at h1
    exact (ENNReal.mul_le_mul_iff_left hδ'.ne' ENNReal.ofReal_ne_top).1 (h1.trans h)
  have hg0 := g0C_pos hq (2 * μ)
  have hηδ : 0 < η * ENNReal.ofReal δ := ENNReal.mul_pos hη.ne' hδ'.ne'
  have hsmall : ∀ l : ℝ, ∀ᶠ y in 𝓝 (2 * π), ENNReal.ofReal (Om l β y / g0C q (2 * μ)) < η * ENNReal.ofReal δ := by
    intro l
    have h1 := ENNReal.tendsto_ofReal ((tendsto_Om l hβ).div_const (g0C q (2 * μ)))
    rw [zero_div, ENNReal.ofReal_zero] at h1
    exact h1.eventually (gt_mem_nhds hηδ)
  obtain ⟨a, ha, h1⟩ := Metric.eventually_nhds_iff.1 ((hsmall (-(2 * μ))).and (hsmall (2 * μ)))
  refine ⟨a / 2, by positivity, fun w x hx h => ?_⟩
  rcases h with h | h
  · refine key w x hx 0 (Or.inl rfl) ((hm w x hx).1.trans (h1 ?_).1.le)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1]
  · refine key w x hx (2 * π) (Or.inr rfl) ((hm w x hx).2.trans (h1 ?_).2.le)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.2]

end IGBlueprint.Lib.N28_2P10
