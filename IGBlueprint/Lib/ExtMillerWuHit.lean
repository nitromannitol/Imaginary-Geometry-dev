import IGBlueprint.Lib.ExtMillerWuTimes

/-!
# Miller–Wu, boundary dimension: the hitting event, upper bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {x y : ℝ}

theorem Loc.sub {δ : ℝ} {N : ℝ≥0} {τ σ : Ω → ℝ≥0} (hτ : Loc 𝓕 B T V δ N x τ)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω) :
    Loc 𝓕 B T V δ N x σ :=
  ⟨hσ, fun ω => (hστ ω).trans (hτ.le ω), fun ω t ht => hτ.Bb ω t (ht.trans (hστ ω)),
    fun ω => (hτ.reg ω).mono (NNReal.coe_le_coe.2 (hστ ω))⟩

theorem Sys.MM_meas (h : Sys κ ρ P 𝓕 B T V) {δ : ℝ} (hδ : 0 < δ) (hx : 0 < x) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) := by
  have := h.UU_stop_meas hδ (mX κ ρ) x (x + 1) hσ
  simpa only [(h.pth _).UU_mX hδ hx (by linarith : x < x + 1) (NNReal.coe_nonneg _)] using this

theorem Sys.MZ_int (h : Sys κ ρ P 𝓕 B T V) {δ : ℝ} {N : ℝ≥0} {τ σ : Ω → ℝ≥0} (hδ : 0 < δ)
    (hx : 0 < x) (hτ : Loc 𝓕 B T V δ N x τ)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω) {Z : Ω → ℝ}
    (hZ : Measurable Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C) :
    Integrable (fun ω => Z ω * MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω)) P := by
  have hxy : x < x + 1 := by linarith
  have := h.UU_int hδ hx hxy hτ hσ hστ hZ hZC (mX κ ρ)
  simpa only [(h.pth _).UU_mX hδ hx hxy (NNReal.coe_nonneg _)] using this

theorem al_pos (hκ : 0 < κ) (hρ : -2 < ρ) (hn : 0 < ρ + 4 - κ / 2) : 0 < al κ ρ := by
  have : 0 < ρ + 2 := by linarith
  unfold al; positivity

theorem be_pos (hκ : 0 < κ) (hn : 0 < ρ + 4 - κ / 2) : 0 < be κ ρ := by
  unfold be; positivity

/-- **The martingale at the swallowing of `x`, when `y` survives.** -/
theorem Sys.low_at_hit (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hx : 0 < x) (hxy : x < y)
    {ω : Ω} (hω : ω ∈ Hv T V x y) {c : ℝ} (hc : c < (y - x) ^ (-al κ ρ)) :
    ∀ᶠ n in atTop, c ≤ MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) := by
  obtain ⟨s, hy1, hx1⟩ := hω
  have hp := h.pth ω
  have hy := hx.trans hxy
  have hd := sub_pos.2 hxy
  have hα := al_pos h.hκ h.hρ hn
  have hβ := be_pos h.hκ hn
  obtain ⟨δ, hδ, hreg⟩ := exists_reg hp.wc hy1 s.coe_nonneg
  set F : ℝ → ℝ := fun e => ((1 - e) / (y - x)) ^ al κ ρ * (1 - e) ^ be κ ρ with hF
  have hF0 : F 0 = (y - x) ^ (-al κ ρ) := by
    rw [hF]; simp only [sub_zero, Real.one_rpow, mul_one]
    rw [one_div, Real.inv_rpow hd.le, Real.rpow_neg hd.le]
  have hFc : ContinuousAt F 0 := by
    refine ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα.le))
      (ContinuousAt.rpow_const (by fun_prop) (Or.inr hβ.le))
  have hlim : Tendsto (fun n => 2 * dl x n / δ) atTop (𝓝 0) := by
    have := ((dl_lim x).const_mul 2).div_const δ
    simpa using this
  have e1 : ∀ᶠ n in atTop, c < F (2 * dl x n / δ) :=
    (hFc.tendsto.comp hlim).eventually (Ioi_mem_nhds (by rw [hF0]; exact hc))
  have e2 : ∀ᶠ n in atTop, 2 * dl x n / δ < 1 := hlim.eventually (Iio_mem_nhds one_pos)
  filter_upwards [e1, e2, h.rn_dead hx hx1] with n h1 h2 ⟨h3, h4⟩
  have hδn := dl_pos hx n
  set r := rn B T V x n ω with hr
  have hrs : (r : ℝ) ∈ Icc (0 : ℝ) s := ⟨r.coe_nonneg, NNReal.coe_le_coe.2 h3.le⟩
  have hrr : (r : ℝ) ∈ Icc (0 : ℝ) r := ⟨r.coe_nonneg, le_rfl⟩
  have hRx := (h.rn_loc hx n).reg ω
  have hRy := hRx.up hp.wc hδn hxy.le
  have hA : δ ≤ fl (dr T V ω) (dl x n) y r := by
    rw [hRy.fl_congr hp.wc hδn hδ (hreg.mono hrs.2) hrr]; exact le_fl _ _ _ _
  have hTb := hRx.T_lt hp hδn hx hrr
  have hcc := hRy.cc_eq hp hδn hrr
  have hdd := (hRx.dd_eq hp.wc hδn hxy.le hrr) ▸ hRx.dd_le hp.wc hδn hxy hrr
  have hcp := cc_pos (dr T V ω) (rd T ω) (dl x n) r hy
  have hT0 := hp.Tnn r
  have hgp := gp_pos (dr T V ω) (dl x n) y r
  set A := fl (dr T V ω) (dl x n) y r
  set b := fl (dr T V ω) (dl x n) x r
  set e := 2 * dl x n / δ with he
  have hA0 : 0 < A := hδ.trans_le hA
  have heA : 2 * dl x n ≤ e * A := by
    rw [he, div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  refine h1.le.trans ?_
  rw [MM_eq κ ρ _ _ hδn hy]
  have h1e : 0 ≤ 1 - e := by linarith
  have hψ : 1 - e ≤ ps (dr T V ω) (rd T ω) (dl x n) y r := by
    rw [ps, le_div_iff₀ hA0, hcc]; linarith
  have hq : (1 - e) / (y - x) ≤ qq (dr T V ω) (rd T ω) (dl x n) y r := by
    rw [qq, div_le_div_iff₀ hd hcp, hcc]
    have k1 : (1 - e) * (A - rd T ω r) ≤ (1 - e) * A := mul_le_mul_of_nonneg_left (by linarith) h1e
    linarith
  exact mul_le_mul (Real.rpow_le_rpow (div_nonneg h1e hd.le) hq hα.le)
    (Real.rpow_le_rpow h1e hψ hβ.le) (Real.rpow_nonneg h1e _)
    (Real.rpow_nonneg (qq_pos _ _ _ _ hy).le _)

/-- **The upper bound for a hit after a stopping time**, with a weight known at that time. -/
theorem Sys.hit_le (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) {δ : ℝ} {N : ℝ≥0}
    {τ : Ω → ℝ≥0} (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hτ : Loc 𝓕 B T V δ N x τ) {Z : Ω → ℝ}
    (hZ : Measurable[hτ.st.measurableSpace] Z) {C : ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZC : ∀ ω, Z ω ≤ C) :
    ∫⁻ ω in Hv T V x y, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal ((y - x) ^ al κ ρ *
      ∫ ω, Z ω * MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) ∂P) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hy := hx.trans hxy
  have hd := sub_pos.2 hxy
  have hHm := h.meas_Hv hx hy
  have hZmm : Measurable Z := hZ.mono hτ.st.measurableSpace_le le_rfl
  have hZabs : ∀ ω, |Z ω| ≤ C := fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZC ω
  set a := (y - x) ^ (-al κ ρ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hd _
  set I := ∫⁻ ω in Hv T V x y, ENNReal.ofReal (Z ω) ∂P with hI
  set J := ∫ ω, Z ω * MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) ∂P with hJ
  have hIfin : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * P (Hv T V x y))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
    rw [hI, ← setLIntegral_const]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hZC ω)
  have key : ∀ c : ℝ, 0 < c → c < a → ENNReal.ofReal c * I ≤ ENNReal.ofReal J := fun c hc0 hca => by
    -- the later times
    set δn : ℕ → ℝ := fun n => min δ (dl x n) with hδn
    have hδn0 : ∀ n, 0 < δn n := fun n => lt_min hδ (dl_pos hx n)
    set τn : ℕ → Ω → ℝ≥0 := fun n ω => max (τ ω) (rn B T V x n ω) with hτn
    have hL : ∀ n, Loc 𝓕 B T V (δn n) (max N (n + 1)) x (τn n) := fun n =>
      hτ.max' h hδ (dl_pos hx n) (h.rn_loc hx n)
    have hLy := fun n => Loc.up h (hδn0 n) (hL n) hxy.le
    have hle : ∀ n ω, τ ω ≤ τn n ω := fun n ω => le_max_left _ _
    have hval : ∀ n, ∫⁻ ω, ENNReal.ofReal (Z ω * MM κ ρ (dr T V ω) (rd T ω) (δn n) y (τn n ω)) ∂P =
        ENNReal.ofReal J := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (h.MZ_int (hδn0 n) hy (hLy n) (hLy n).st (fun _ => le_rfl) hZmm hZabs)
        (ae_of_all _ fun ω => mul_nonneg (hZ0 ω) (MM_pos κ ρ _ _ (hδn0 n) hy _).le),
        h.M_eq (hδn0 n) hy (hLy n) hτ.st (hle n) hZ hZ0 hZC]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hR := (Loc.up h hδ hτ hxy.le).reg ω
      show Z ω * _ = Z ω * _
      rw [(((hLy n).reg ω).mono (NNReal.coe_le_coe.2 (hle n ω))).MM_congr (h.pth ω) (hδn0 n) hδ hR
        ⟨(τ ω).coe_nonneg, le_rfl⟩]
    have hpt : ∀ ω, (Hv T V x y).indicator (fun ω => ENNReal.ofReal c * ENNReal.ofReal (Z ω)) ω ≤
        liminf (fun n => ENNReal.ofReal (Z ω * MM κ ρ (dr T V ω) (rd T ω) (δn n) y (τn n ω)))
          atTop := fun ω => by
      by_cases hω : ω ∈ Hv T V x y
      · rw [indicator_of_mem hω]
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [h.low_at_hit hn hx hxy hω hca,
          h.rn_ge hx ((hτ.reg ω).alive (h.pth ω).wc hδ)] with n h1 h2
        have e : τn n ω = rn B T V x n ω := max_eq_right h2.le
        have hR := (Loc.up h (dl_pos hx n) (h.rn_loc hx n) hxy.le).reg ω
        have hR' := (hLy n).reg ω
        rw [e] at hR' ⊢
        rw [hR'.MM_congr (h.pth ω) (hδn0 n) (dl_pos hx n) hR ⟨NNReal.coe_nonneg _, le_rfl⟩,
          ← ENNReal.ofReal_mul hc0.le, mul_comm]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (hZ0 ω))
      · rw [indicator_of_notMem hω]; exact zero_le
    calc ENNReal.ofReal c * I
        = ∫⁻ ω, (Hv T V x y).indicator (fun ω => ENNReal.ofReal c * ENNReal.ofReal (Z ω)) ω ∂P := by
          rw [lintegral_indicator hHm, lintegral_const_mul _ hZmm.ennreal_ofReal]
      _ ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal
            (Z ω * MM κ ρ (dr T V ω) (rd T ω) (δn n) y (τn n ω))) atTop ∂P := lintegral_mono hpt
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
            (Z ω * MM κ ρ (dr T V ω) (rd T ω) (δn n) y (τn n ω)) ∂P) atTop := by
          refine lintegral_liminf_le fun n => (hZmm.mul ?_).ennreal_ofReal
          exact (h.MM_meas (hδn0 n) hy (hLy n).st).mono (hLy n).st.measurableSpace_le le_rfl
      _ = ENNReal.ofReal J := by simp only [hval, liminf_const]
  have hfin : ENNReal.ofReal a * I ≤ ENNReal.ofReal J := by
    have ht : Tendsto (fun c : ℝ => ENNReal.ofReal c * I) (𝓝[<] a) (𝓝 (ENNReal.ofReal a * I)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds)
        (Or.inr hIfin)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT ha0] with c hc using key c hc.1 hc.2
  have e : (y - x) ^ al κ ρ * a = 1 := by
    rw [ha, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  calc I = ENNReal.ofReal ((y - x) ^ al κ ρ) * (ENNReal.ofReal a * I) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), e, ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]; gcongr

/-- **One-point upper bound.** -/
theorem Sys.prob_le (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hx : 0 < x) (hxy : x < y) :
    P (Hv T V x y) ≤ ENNReal.ofReal ((y - x) ^ al κ ρ * y ^ (-al κ ρ)) := by
  have h0 := (h.rn_loc hx 0).sub (st_zero 𝓕) fun _ => zero_le
  have := h.hit_le hn (dl_pos hx 0) hx hxy h0 (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at this
  rwa [h.M_mean (dl_pos hx 0) (hx.trans hxy) (Loc.up h (dl_pos hx 0) h0 hxy.le) h0.st
    fun _ => le_rfl] at this

end IGBlueprint.Lib.ExtMillerWu
