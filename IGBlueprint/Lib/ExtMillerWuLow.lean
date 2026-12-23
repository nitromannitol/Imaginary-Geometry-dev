import IGBlueprint.Lib.ExtMillerWuHit

/-!
# Miller–Wu, boundary dimension: the hitting event, lower bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {x y : ℝ}

/-- **If `x` and `y` are swallowed together, `g(y) - V` tends to `0`.** -/
theorem Sys.cc_lim (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (hxy : x < y) {ω : Ω}
    (hω : ω ∉ Hv T V x y) {t : ℝ≥0} (ht : ¬ Alive (dr T V ω) x t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) < ε := by
  have hp := h.pth ω
  have hy := hx.trans hxy
  by_contra hfr
  rw [not_eventually] at hfr
  have hlow : ∀ s : ℝ≥0, Alive (dr T V ω) x s → ε ≤ cflow (dr T V ω) y s := fun s hs => by
    obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually (h.rn_ge hx hs)).exists
    push Not at hn1
    have hδ := dl_pos hx n
    have hRy := ((h.rn_loc hx n).reg ω).up hp.wc hδ hxy.le
    have hm : (s : ℝ) ∈ Icc (0 : ℝ) (rn B T V x n ω) := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hn2.le⟩
    have h1 := hp.cc_anti hδ hy hm.1 hm.2
    have h2 := hRy.cc_eq hp hδ hm
    have h3 := hRy.fl_cflow hp.wc hδ hm
    have := hp.Tnn s
    linarith
  have hy0 : Alive (dr T V ω) y 0 := (h.alive_rn hy 0 ω).mono (NNReal.coe_nonneg _)
  have hyt : Alive (dr T V ω) y t := hy0.of_forall_le_cflow hp.wc le_rfl hε fun u hu ha => by
    have h1 : Alive (dr T V ω) y (u.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ hu.1]
    have h2 : Alive (dr T V ω) x (u.toNNReal : ℝ) := by
      by_contra hc; exact hω ⟨_, h1, hc⟩
    have := hlow _ h2
    rwa [Real.coe_toNNReal _ hu.1] at this
  exact hω ⟨t, hyt, ht⟩

/-- **One-point lower bound.** -/
theorem Sys.le_prob (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 0 < x → x < y → 8 * (y - x) ≤ y →
      ENNReal.ofReal (c * ((y - x) ^ al κ ρ * y ^ (-al κ ρ))) ≤ P (Hv T V x y) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hα := al_pos h.hκ h.hρ hn
  have hβ := be_pos h.hκ hn
  obtain ⟨η, C, hη, hC0, hC⟩ := h.est_eat hn hn2
  obtain ⟨a, η', hη', ha, hneg⟩ := h.est_neg hn
  set K : ℝ := (4 * (C + 1)) ^ (1 / η) with hK
  have hK0 : 0 < K := by positivity
  have hKη : K ^ η = 4 * (C + 1) := by
    rw [hK, ← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
  refine ⟨1 / 2 * (K ^ al κ ρ)⁻¹, by positivity, fun x y hx hxy hd8 => ?_⟩
  have hy := hx.trans hxy
  have hd := sub_pos.2 hxy
  set d := y - x with hdd
  set Y := y ^ (-al κ ρ) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hy _
  set R := Y * (y⁻¹ ^ (-a) * y ^ (-η')) with hR
  have hR0 : 0 < R := by positivity
  -- the small level
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ (K / d) ^ a * e ^ η' * R ≤ Y / 4 := by
    have hl : Tendsto (fun e : ℝ => (K / d) ^ a * e ^ η' * R) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 η' (Or.inr hη'.le)).tendsto.const_mul
        ((K / d) ^ a)).mul_const R
      rw [Real.zero_rpow hη'.ne', mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := ((hl.eventually (Iio_mem_nhds (show 0 < Y / 4 by positivity))).and
      self_mem_nhdsWithin).exists
    exact ⟨e, h2, h1.le⟩
  have hLy := fun n => Loc.up h (dl_pos hx n) (h.rn_loc hx n) hxy.le
  set E : ℕ → Set Ω := fun n => {ω | e ≤ cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)} with hE
  have hccm : ∀ n, Measurable fun ω => cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) :=
    fun n => by
    have m4 := (h.UU_stop_meas (dl_pos hx n) ⟨0, 0, 0, 1, 0, 0, 0⟩ y (y + 1) (hLy n).st).mono
      (hLy n).st.measurableSpace_le le_rfl
    simpa only [(h.pth _).UU_eq (dl_pos hx n) _ hy (lt_add_one y) (NNReal.coe_nonneg _),
      Real.rpow_zero, Real.rpow_one, mul_one, one_mul] using m4
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le measurable_const (hccm n)
  -- the one-time bound
  have hone : ∀ n, 1 / 2 * (K ^ al κ ρ)⁻¹ * (d ^ al κ ρ * Y) ≤ P.real (E n) := fun n => by
    have hδ := dl_pos hx n
    obtain ⟨i1, b1⟩ := hC hδ hx (h.rn_loc hx n) hxy hd8
    obtain ⟨i2, b2⟩ := hneg hδ hy (hLy n)
    have i0 := h.M_int hδ hy (hLy n) (hLy n).st fun _ => le_rfl
    have b0 := h.M_mean hδ hy (hLy n) (hLy n).st fun _ => le_rfl
    have i3 : Integrable ((E n).indicator fun _ => (K / d) ^ al κ ρ) P :=
      (integrable_const _).indicator (hEm n)
    have hpt : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) ≤
        (K ^ η)⁻¹ * (MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) *
          (d * qq (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)) ^ η) +
        (K / d) ^ a * e ^ η' * (MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) *
          (qq (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) ^ (-a) *
            cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) ^ (-η'))) +
        (E n).indicator (fun _ => (K / d) ^ al κ ρ) ω := fun ω => by
      have hM := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hy (rn B T V x n ω)
      have hMe := MM_eq κ ρ (dr T V ω) (rd T ω) hδ hy (rn B T V x n ω)
      have hq := qq_pos (dr T V ω) (rd T ω) (dl x n) (rn B T V x n ω) hy
      have hc := cc_pos (dr T V ω) (rd T ω) (dl x n) (rn B T V x n ω) hy
      have hψ := ps_pos (dr T V ω) (rd T ω) hδ hy (rn B T V x n ω)
      have hψ1 := ((hLy n).reg ω).ps_le (h.pth ω) hδ ⟨NNReal.coe_nonneg _, le_rfl⟩
      have hEn : ω ∈ E n ↔ e ≤ cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) := Iff.rfl
      set M := MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)
      set q := qq (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)
      set c := cc (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)
      have t1 : 0 ≤ (K ^ η)⁻¹ * (M * (d * q) ^ η) := by positivity
      have t2 : 0 ≤ (K / d) ^ a * e ^ η' * (M * (q ^ (-a) * c ^ (-η'))) := by positivity
      have t3 : 0 ≤ (E n).indicator (fun _ => (K / d) ^ al κ ρ) ω :=
        indicator_nonneg (fun _ _ => by positivity) _
      rcases le_total K (d * q) with hc1 | hc1
      · have : 1 ≤ (K ^ η)⁻¹ * (d * q) ^ η := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
          exact Real.rpow_le_rpow hK0.le hc1 hη.le
        have := mul_le_mul_of_nonneg_left this hM.le
        have e1 : (K ^ η)⁻¹ * (M * (d * q) ^ η) = M * ((K ^ η)⁻¹ * (d * q) ^ η) := by ring
        linarith
      have hqK : q ≤ K / d := by rw [le_div_iff₀ hd]; linarith
      by_cases hω : ω ∈ E n
      · have e1 : (E n).indicator (fun _ => (K / d) ^ al κ ρ) ω = (K / d) ^ al κ ρ :=
          indicator_of_mem hω _
        have e2 : M ≤ (K / d) ^ al κ ρ := by
          rw [hMe]
          exact (mul_le_of_le_one_right (Real.rpow_nonneg hq.le _)
            (Real.rpow_le_one hψ.le hψ1 hβ.le)).trans (Real.rpow_le_rpow hq.le hqK hα.le)
        linarith
      · have hce : c < e := not_le.1 fun hh => hω (hEn.2 hh)
        have k1 : 1 ≤ (K / d) ^ a * q ^ (-a) := by
          rw [Real.rpow_neg hq.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
          exact Real.rpow_le_rpow hq.le hqK ha.le
        have k2 : 1 ≤ e ^ η' * c ^ (-η') := by
          rw [Real.rpow_neg hc.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
          exact Real.rpow_le_rpow hc.le hce.le hη'.le
        have k3 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le k1 k2) hM.le
        have e1 : (K / d) ^ a * e ^ η' * (M * (q ^ (-a) * c ^ (-η'))) =
          M * ((K / d) ^ a * q ^ (-a) * (e ^ η' * c ^ (-η'))) := by ring
        linarith
    have hint := integral_mono i0 (((i1.const_mul _).add (i2.const_mul _)).add i3) hpt
    rw [b0, integral_add' ((i1.const_mul _).add (i2.const_mul _)) i3,
      integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator_const _ (hEm n), smul_eq_mul] at hint
    have c1 : (K ^ η)⁻¹ * (∫ ω, MM κ ρ (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω) *
          (d * qq (dr T V ω) (rd T ω) (dl x n) y (rn B T V x n ω)) ^ η ∂P) ≤ Y / 4 := by
      rw [inv_mul_le_iff₀ (by positivity), hKη]
      refine b1.trans ?_
      have := mul_nonneg hC0 hY0.le
      nlinarith
    have c2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ (K / d) ^ a * e ^ η' by positivity)
    have c3 : Y / 2 ≤ P.real (E n) * (K / d) ^ al κ ρ := by linarith
    rw [Real.div_rpow hK0.le hd.le, ← mul_div_assoc, le_div_iff₀ (by positivity)] at c3
    have hKα : 0 < K ^ al κ ρ := by positivity
    calc 1 / 2 * (K ^ al κ ρ)⁻¹ * (d ^ al κ ρ * Y) = (K ^ al κ ρ)⁻¹ * (Y / 2 * d ^ al κ ρ) := by ring
      _ ≤ (K ^ al κ ρ)⁻¹ * (P.real (E n) * K ^ al κ ρ) := by gcongr
      _ = P.real (E n) := by field_simp
  have hHm := h.meas_Hv hx hy
  have hlim : Tendsto (fun n => P (E n \ Hv T V x y)) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
      (A := (∅ : Set Ω)) MeasurableSet.empty (As := fun n => E n \ Hv T V x y)
      (fun n => (hEm n).diff hHm) (by
        filter_upwards [hfin] with ω hω
        by_cases h1 : ω ∈ Hv T V x y
        · exact Eventually.of_forall fun n => by simp [h1]
        · obtain ⟨t, ht⟩ := hω x hx
          filter_upwards [h.cc_lim hx hxy h1 ht he0] with n hn
          simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
          exact fun hh => absurd hn (not_lt.2 hh))
    simpa using this
  have hle : ∀ n, ENNReal.ofReal (1 / 2 * (K ^ al κ ρ)⁻¹ * (d ^ al κ ρ * Y)) ≤
      P (Hv T V x y) + P (E n \ Hv T V x y) := fun n => by
    refine (ENNReal.ofReal_le_ofReal (hone n)).trans ?_
    rw [ofReal_measureReal]
    exact (measure_mono (fun ω hω => by by_cases h1 : ω ∈ Hv T V x y <;> simp [h1, hω])).trans
      (measure_union_le _ _)
  have := ge_of_tendsto' (tendsto_const_nhds.add hlim) hle
  rwa [add_zero] at this

end IGBlueprint.Lib.ExtMillerWu
