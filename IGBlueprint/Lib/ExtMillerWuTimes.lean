import IGBlueprint.Lib.ExtMillerWuEat

/-!
# Miller–Wu, boundary dimension: localizing times that exhaust the life of a point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

variable {w T V : ℝ → ℝ} {δ δ' x y t s κ ρ : ℝ}

theorem Reg.of_le (hw : Continuous w) (hδ : 0 < δ) (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (h : Reg w δ x t) : Reg w δ' x t := fun s hs => by
  have ht := hs.1.trans hs.2
  have := (isPosSol_regFlow hw hδ h).eqOn_regFlow hw hδ' ht fun r hr => hle.trans (h r hr)
  rw [this hs]
  exact hle.trans (h s hs)

theorem Reg.fl_cflow (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hs : s ∈ Icc 0 t) :
    fl w δ x s = cflow w x s := by
  rw [h.fl_eq hs, cflow_eq_regFlow hw hδ h hs]

theorem Reg.fl_congr (hw : Continuous w) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hs : s ∈ Icc 0 t) : fl w δ x s = fl w δ' x s := by
  rw [h.fl_cflow hw hδ hs, h'.fl_cflow hw hδ' hs]

theorem Reg.gp_congr (hw : Continuous w) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hs : s ∈ Icc 0 t) : gp w δ x s = gp w δ' x s := by
  rw [gp, gp]
  congr 2
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs.1] at hu
  simp only [h.fl_congr hw hδ hδ' h' ⟨hu.1, hu.2.trans hs.2⟩]

theorem Reg.dd_congr (hw : Continuous w) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hxy : x ≤ y) (hs : s ∈ Icc 0 t) : dd w δ x y s = dd w δ' x y s := by
  rw [h.dd_eq hw hδ hxy hs, h'.dd_eq hw hδ' hxy hs, h.fl_congr hw hδ hδ' h' hs,
    (h.up hw hδ hxy).fl_congr hw hδ hδ' (h'.up hw hδ' hxy) hs]

theorem Reg.cc_congr (hp : Pth w T V) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hs : s ∈ Icc 0 t) : cc w T δ x s = cc w T δ' x s := by
  rw [h.cc_eq hp hδ hs, h'.cc_eq hp hδ' hs, h.fl_congr hp.wc hδ hδ' h' hs]

theorem Reg.qq_congr (hp : Pth w T V) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hs : s ∈ Icc 0 t) : qq w T δ x s = qq w T δ' x s := by
  rw [qq, qq, h.cc_congr hp hδ hδ' h' hs, h.gp_congr hp.wc hδ hδ' h' hs]

theorem Reg.MM_congr (hp : Pth w T V) (hδ : 0 < δ) (hδ' : 0 < δ') (h : Reg w δ x t)
    (h' : Reg w δ' x t) (hs : s ∈ Icc 0 t) : MM κ ρ w T δ x s = MM κ ρ w T δ' x s := by
  rw [MM, MM, h.cc_congr hp hδ hδ' h' hs, h.gp_congr hp.wc hδ hδ' h' hs,
    h.fl_congr hp.wc hδ hδ' h' hs]

theorem exists_reg (hw : Continuous w) (h : Alive w x t) (ht : 0 ≤ t) : ∃ δ, 0 < δ ∧ Reg w δ x t := by
  obtain ⟨n, hn⟩ := (alive_iff_regFlow hw ht).1 h
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- `g(x) - V` decreases in time. -/
theorem Pth.cc_anti (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    cc w T δ x s ≤ cc w T δ x r := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hx.le
  have h1 := hp.ii_bT hδ x hr
  have h2 := hp.ii_bT hδ x (hr.trans hrs)
  rw [Ic, Ic, ← intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2)]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hrs fun u _ => ?_)
  exact div_nonneg zero_le_two (mul_nonneg (fl_pos w hδ _ _).le (hp.Tnn u))

end det

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {x y : ℝ}

/-- Levels of the localization. -/
def dl (x : ℝ) (n : ℕ) : ℝ := x / (4 * (n + 1))

theorem dl_pos (hx : 0 < x) (n : ℕ) : 0 < dl x n := by unfold dl; positivity

theorem dl_lt (hx : 0 < x) (n : ℕ) : 2 * dl x n < x := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [dl, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem dl_lim (x : ℝ) : Tendsto (dl x) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x / 4)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [dl]; field_simp

/-- The localizing function. -/
def lY (B T V : ℝ≥0 → Ω → ℝ) (x : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (|B t ω| / (n + 1)) (2 * dl x n / fl (dr T V ω) (dl x n) x t)

/-- The localizing times. -/
def rn (B T V : ℝ≥0 → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  Semimart.hitTime (lY B T V x n) (n + 1) ω

theorem Sys.lY_cont (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) (ω : Ω) :
    Continuous fun t => lY B T V x n t ω := by
  refine ((h.Bc ω).abs.div_const _).max (continuous_const.div ?_ fun t => ?_)
  · exact (continuous_fl (h.pth ω).wc (dl_pos hx n) x).comp NNReal.continuous_coe
  · exact (fl_pos _ (dl_pos hx n) _ _).ne'

omit mΩ in
theorem lY_nonneg (B T V : ℝ≥0 → Ω → ℝ) (x : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ lY B T V x n t ω := le_max_of_le_left (by positivity)

theorem Sys.lY_meas (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) (t : ℝ≥0) :
    Measurable[𝓕 t] (lY B T V x n t) := by
  have h1 : Measurable[𝓕 t] fun ω => |B t ω| := measurable_norm.comp (h.Ba t)
  exact (h1.div_const _).max ((h.fl_adapted (dl_pos hx n) x t).const_div _)

theorem Sys.B0 (h : Sys κ ρ P 𝓕 B T V) (ω : Ω) : B 0 ω = 0 := by
  have h1 := h.rel 0 ω
  have h2 : T 0 ω = 0 := by have := (h.pth ω).T0; simpa [rd] using this
  have h3 : V 0 ω = 0 := by
    have := (h.pth ω).V_eq 0 le_rfl
    simpa [rd] using this
  rw [h2, h3] at h1
  have := Real.sqrt_pos.2 h.hκ
  have h4 : √κ * B 0 ω = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left this.ne'

theorem Sys.lY_zero (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) (ω : Ω) :
    lY B T V x n 0 ω ≤ 1 := by
  have hδ := dl_pos hx n
  have hl := dl_lt hx n
  refine max_le (by rw [h.B0, abs_zero, zero_div]; exact zero_le_one) ?_
  rw [div_le_one (fl_pos _ hδ _ _)]
  have : regFlow (dr T V ω) (dl x n) x 0 = x := by
    rw [regFlow_eq (h.pth ω).wc hδ x le_rfl, (h.pth ω).w0]; simp
  rw [fl, NNReal.coe_zero, max_self, this]
  exact hl.le.trans (le_max_left _ _)

theorem Sys.lY_le (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ rn B T V x n ω) : lY B T V x n t ω ≤ 1 := by
  have hYc := h.lY_cont hx n
  have hlt : ∀ t : ℝ≥0, t < rn B T V x n ω → lY B T V x n t ω ≤ 1 := fun t ht =>
    (le_abs_self _).trans (Semimart.abs_lt_of_lt_hitTime hYc ht).le
  rcases ht.lt_or_eq with h1 | h1
  · exact hlt t h1
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · rw [← h0]; exact h.lY_zero hx n ω
  have hcl : IsClosed {t : ℝ≥0 | lY B T V x n t ω ≤ 1} := isClosed_le (hYc ω) continuous_const
  have hsub : Iio t ⊆ {t : ℝ≥0 | lY B T V x n t ω ≤ 1} := fun s hs => hlt s (h1 ▸ hs)
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, h0⟩)] at this
  exact this (mem_Iic.2 le_rfl)

theorem Sys.rn_loc (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) :
    Loc 𝓕 B T V (dl x n) (n + 1) x (rn B T V x n) where
  st := Semimart.isStoppingTime_hitTime (h.lY_meas hx n) (h.lY_cont hx n) _
  le ω := Semimart.hitTime_le _ _ ω
  Bb ω t ht := by
    have := (le_max_left _ _).trans (h.lY_le hx n ω ht)
    rw [div_le_one (by positivity)] at this
    push_cast; exact this
  reg ω s hs := by
    have hδ := dl_pos hx n
    have h1 := (le_max_right _ _).trans (h.lY_le hx n ω (t := s.toNNReal)
      (Real.toNNReal_le_iff_le_coe.2 hs.2))
    rw [div_le_one (fl_pos _ hδ _ _), Real.coe_toNNReal _ hs.1, fl, max_eq_left hs.1] at h1
    rcases le_max_iff.1 h1 with h2 | h2 <;> linarith

theorem Sys.alive_rn (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (n : ℕ) (ω : Ω) :
    Alive (dr T V ω) x (rn B T V x n ω) :=
  ((h.rn_loc hx n).reg ω).alive (h.pth ω).wc (dl_pos hx n)

/-- Eventually the Brownian part of the localizing function is small. -/
theorem Sys.ev_B (h : Sys κ ρ P 𝓕 B T V) (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, t < (n : ℝ≥0) + 1 ∧ ∀ s ≤ t, |B s ω| / ((n : ℝ) + 1) < 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (h.Bc ω).continuousOn
  filter_upwards [eventually_gt_atTop (max ⌈M⌉₊ ⌈t⌉₊)] with n hn
  have h1 : M < n := (Nat.le_ceil M).trans_lt (by exact_mod_cast (le_max_left _ _).trans_lt hn)
  have h2 : t < n := (Nat.le_ceil t).trans_lt (by exact_mod_cast (le_max_right _ _).trans_lt hn)
  refine ⟨h2.trans (lt_add_one _), fun s hs => ?_⟩
  rw [div_lt_one (by positivity)]
  have := hM s ⟨zero_le, hs⟩
  rw [Real.norm_eq_abs] at this
  linarith

/-- The localizing times exhaust the life. -/
theorem Sys.rn_ge (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) {t : ℝ≥0} {ω : Ω}
    (ha : Alive (dr T V ω) x t) : ∀ᶠ n in atTop, t < rn B T V x n ω := by
  obtain ⟨ε, hε, hreg⟩ := exists_reg (h.pth ω).wc ha t.coe_nonneg
  have h2 : ∀ᶠ n in atTop, 2 * dl x n < ε := by
    have := (dl_lim x).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (Iio_mem_nhds hε)
  filter_upwards [h.ev_B t ω, h2] with n hn hd
  by_contra hle
  push Not at hle
  have hδ := dl_pos hx n
  have hlt : rn B T V x n ω < (n : ℝ≥0) + 1 := hle.trans_lt hn.1
  have h3 := one_le_of_hit (h.lY_cont hx n) hlt
  rw [abs_of_nonneg (lY_nonneg _ _ _ _ _ _ _)] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact absurd (hn.2 _ hle) (not_lt.2 h4)
  · rw [le_div_iff₀ (fl_pos _ hδ _ _), one_mul] at h4
    have hm : ((Semimart.hitTime (lY B T V x n) (n + 1) ω : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) t :=
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hle⟩
    have h5 := hreg.of_le (h.pth ω).wc hε hδ (by linarith)
    rw [h5.fl_congr (h.pth ω).wc hδ hε hreg hm] at h4
    have := le_fl (dr T V ω) ε x (Semimart.hitTime (lY B T V x n) (n + 1) ω)
    linarith

/-- After the death of `x`, the localizing times stop at a small value of the flow. -/
theorem Sys.rn_dead (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) {t : ℝ≥0} {ω : Ω}
    (ha : ¬ Alive (dr T V ω) x t) : ∀ᶠ n in atTop, rn B T V x n ω < t ∧
      fl (dr T V ω) (dl x n) x (rn B T V x n ω) ≤ 2 * dl x n := by
  filter_upwards [h.ev_B t ω] with n hn
  have hδ := dl_pos hx n
  have h1 : rn B T V x n ω < t := by
    by_contra hle
    push Not at hle
    exact ha ((h.alive_rn hx n ω).mono (NNReal.coe_le_coe.2 hle))
  refine ⟨h1, ?_⟩
  have h3 := one_le_of_hit (h.lY_cont hx n) (T := (n : ℝ≥0) + 1) (h1.trans hn.1)
  rw [abs_of_nonneg (lY_nonneg _ _ _ _ _ _ _)] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact absurd (hn.2 _ h1.le) (not_lt.2 h4)
  · rwa [le_div_iff₀ (fl_pos _ hδ _ _), one_mul] at h4

theorem Loc.max' {δ δ' : ℝ} {N N' : ℝ≥0} {τ τ' : Ω → ℝ≥0} (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ)
    (hδ' : 0 < δ') (hτ : Loc 𝓕 B T V δ N x τ) (hτ' : Loc 𝓕 B T V δ' N' x τ') :
    Loc 𝓕 B T V (min δ δ') (max N N') x fun ω => max (τ ω) (τ' ω) where
  st := by simpa only [WithTop.coe_max] using hτ.st.max hτ'.st
  le ω := max_le_max (hτ.le ω) (hτ'.le ω)
  Bb ω t ht := by
    push_cast
    rcases le_max_iff.1 ht with h1 | h1
    · exact (hτ.Bb ω t h1).trans (le_max_left _ _)
    · exact (hτ'.Bb ω t h1).trans (le_max_right _ _)
  reg ω := by
    show Reg _ _ x ((max (τ ω) (τ' ω) : ℝ≥0) : ℝ)
    rcases max_choice (τ ω) (τ' ω) with h1 | h1
    · rw [h1]; exact (hτ.reg ω).of_le (h.pth ω).wc hδ (lt_min hδ hδ') (min_le_left _ _)
    · rw [h1]; exact (hτ'.reg ω).of_le (h.pth ω).wc hδ' (lt_min hδ hδ') (min_le_right _ _)

/-! ### The hitting event -/

/-- `x` is swallowed strictly before `y`, seen at a time before `t`. -/
def Hvt (T V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x y : ℝ) : Set Ω :=
  {ω | ∃ s : ℝ≥0, s < t ∧ Alive (dr T V ω) y s ∧ ¬ Alive (dr T V ω) x s}

/-- `x` is swallowed strictly before `y`. -/
def Hv (T V : ℝ≥0 → Ω → ℝ) (x y : ℝ) : Set Ω :=
  {ω | ∃ s : ℝ≥0, Alive (dr T V ω) y s ∧ ¬ Alive (dr T V ω) x s}

theorem Sys.meas_alive (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (s : ℝ≥0) :
    MeasurableSet[𝓕 s] {ω | Alive (dr T V ω) x s} := by
  have : {ω | Alive (dr T V ω) x s} = ⋃ n, {ω | s < rn B T V x n ω} := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ha => (h.rn_ge hx ha).exists,
      fun ⟨n, hn⟩ => (h.alive_rn hx n ω).mono (NNReal.coe_le_coe.2 (le_of_lt hn))⟩
  rw [this]
  refine MeasurableSet.iUnion fun n => ?_
  have := ((h.rn_loc hx n).st s).compl
  convert this using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff]
  exact not_le.symm.trans (not_congr WithTop.coe_le_coe.symm)

theorem Sys.meas_Hvt (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (hy : 0 < y) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (Hvt T V t x y) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Hvt T V t x y = ⋃ q ∈ D, ⋃ _ : q < t, {ω | Alive (dr T V ω) y q} \
      {ω | Alive (dr T V ω) x q} := by
    ext ω
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hst, h1, h2⟩
      obtain ⟨n, hn⟩ := (h.rn_ge hy h1).exists
      obtain ⟨q, hqD, hq1, hq2⟩ := hDd.exists_between (lt_min hst hn)
      exact ⟨q, hqD, hq2.trans_le (min_le_left _ _), (h.alive_rn hy n ω).mono
        (NNReal.coe_le_coe.2 (hq2.le.trans (min_le_right _ _))),
        fun ha => h2 (ha.mono (NNReal.coe_le_coe.2 hq1.le))⟩
    · rintro ⟨q, -, hq, h1, h2⟩
      exact ⟨q, hq, h1, h2⟩
  rw [this]
  refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun hq => ?_
  exact 𝓕.mono hq.le _ ((h.meas_alive hy q).diff (h.meas_alive hx q))

theorem Sys.meas_Hv (h : Sys κ ρ P 𝓕 B T V) (hx : 0 < x) (hy : 0 < y) :
    MeasurableSet (Hv T V x y) := by
  have : Hv T V x y = ⋃ k : ℕ, Hvt T V (k : ℝ≥0) x y := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨s, h1⟩
      obtain ⟨k, hk⟩ := exists_nat_gt s
      exact ⟨k, s, hk, h1⟩
    · rintro ⟨k, s, -, h1⟩
      exact ⟨s, h1⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => 𝓕.le _ _ (h.meas_Hvt hx hy k)

end IGBlueprint.Lib.ExtMillerWu
