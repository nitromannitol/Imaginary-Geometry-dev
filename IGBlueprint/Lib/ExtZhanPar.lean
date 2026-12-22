import IGBlueprint.Lib.ExtZhanBar

/-! # Comparison constants, uniform along a sequence of parameters -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ l : ℝ} {W : ℝ → ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem TFrame.integrable_wt (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) :
    Integrable (fun ω => Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x)) P := by
  have h1 := Fl_pos hκ hκ4 hl 1 (right_mem_Icc.2 zero_le_one)
  have hi := (tf.mass hκ hκ4 hl hx 0 (A := univ) MeasurableSet.univ).1
  simpa [mul_assoc, h1.ne'] using hi.mul_const (Fl κ l 1)⁻¹

theorem Lam_sg_le (h : Alive W) (hT : Tame W) {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) {p : ℝ}
    (hp : p ≤ 0) : Lam W (sg a b p) x ≤ 0 := by
  refine le_of_tendsto (tendsto_acc h hT (sg a b p) hx) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [acc_sg]
  exact mul_nonpos_of_nonpos_of_nonneg hp (h.L2_nonneg _ _ ht)

theorem TFrame.one_le_FF (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (h0 : l < 0)
    {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : 1 ≤ FF κ P B (sg a b (pl κ l)) x := by
  have hP := tf.bm.isProbabilityMeasure'
  have h := integral_mono (integrable_const (μ := P) (1 : ℝ)) (tf.integrable_wt hκ hκ4 hl hx) fun ω =>
    Real.one_le_exp (by
      have := Lam_sg_le (tf.alive ω) (tf.tame ω) hx (pl_neg hκ hκ4 hl.le h0).le
      linarith)
  simpa [FF] using h

theorem TFrame.FF_le (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (h0 : l < 0)
    {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : FF κ P B (sg a b (pl κ l)) x ≤ (x a / x b) ^ l := by
  have hP := tf.bm.isProbabilityMeasure'
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  have hsm := contDiffOn_ratio (ι := ι) hOC (contDiffOn_rpow l (n := (3 : ℕ)))
  have h := tf.toFrame.lim_sub hκ hκ4 hl hx (m := fun _ _ => 0) (fun _ _ => le_rfl)
    (F := fun z => -(z a / z b) ^ l) hsm.neg (K := 1) zero_le_one
    (fun y hy => by
      rw [abs_neg, one_mul, abs_of_nonneg (Real.rpow_nonneg (Ord_ratio hx hy).1.le _)])
    (fun y hy => by
      rw [wp_zero, gen_neg']
      have h1 := gen_pow (κ := κ) (l := l) (isOpen_Ord x) hOC hy
      have h5 := Ord_ratio hx hy
      have h6 : 0 ≤ 1 / y b ^ 2 * ((1 - y a / y b) / (y a / y b)) * (y a / y b) ^ l := by
        have := h5.1; have := h5.2
        exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) h5.1.le))
          (Real.rpow_nonneg h5.1.le _)
      have h7 : (4 - κ) * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
      nlinarith [mul_nonneg h6 (neg_nonneg.2 h7)]) 0 (A := univ) MeasurableSet.univ
    (L := fun ω => -Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x)) (by
      filter_upwards [tf.toFrame.ae_top hκ] with ω hω
      have h1 := tendsto_disc (tf.alive ω) (tf.tame ω) (sg a b (pl κ l)) hx (hω _ hx.1)
        (G := fun z => -z ^ l) ((Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).neg.continuousWithinAt)
      rw [wp_zero]
      simp only [Real.one_rpow, mul_neg, mul_one] at h1
      exact h1.comp tendsto_natCast_atTop_atTop)
  have h2 := h.2.2
  simp only [Measure.restrict_univ, NNReal.coe_zero, (tf.alive _).disc_zero (Cfg.pos hx),
    integral_neg] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  rw [FF]; linarith

end

theorem Vf_pos {z : ℝ} (hz : 0 < z) : 0 < Vf l z := by
  unfold Vf; split_ifs <;> positivity

/-- The comparison property with a constant. -/
structure Par (κ K l : ℝ) : Prop where
  lt : lc κ < l
  le : |l| ≤ K
  up : ∀ z ∈ Ioo (0 : ℝ) 1, hh κ l z ≤ K * Vf l z
  lo : ∀ z ∈ Ioo (0 : ℝ) 1, Vf l z ≤ K * hh κ l z

theorem Par.mono {K K' : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (h : Par κ K l) (hK : K ≤ K') : Par κ K' l :=
  ⟨h.lt, h.le.trans hK, fun z hz => (h.up z hz).trans (mul_le_mul_of_nonneg_right hK (Vf_pos hz.1).le),
    fun z hz => (h.lo z hz).trans (mul_le_mul_of_nonneg_right hK
      (mul_pos (Real.rpow_pos_of_pos hz.1 _) (Fl_pos hκ hκ4 h.lt z ⟨hz.1.le, hz.2.le⟩)).le)⟩

theorem par_nonneg (hκ : 0 < κ) (hκ4 : κ < 4) (h0 : 0 ≤ l) : ∃ K, Par κ K l := by
  have hlc : lc κ < 0 := by
    have : 1 / 2 < 2 / κ := by rw [lt_div_iff₀ hκ]; linarith
    rw [lc]; linarith
  have hl : lc κ < l := hlc.trans_le h0
  have hpos := Fl_pos hκ hκ4 hl
  have hc := contOn_Fl hκ hκ4 hl.le
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.inv₀ fun z hz => (hpos z hz).ne')
  have e : ∀ z ∈ Ioo (0 : ℝ) 1, Vf l z = z ^ l / ((1 + z) ^ 2) ^ l := fun z hz => by
    rw [Vf, if_neg (not_lt.2 h0), Real.div_rpow hz.1.le (by positivity)]
  have hq : ∀ z ∈ Ioo (0 : ℝ) 1, 1 ≤ ((1 + z) ^ 2) ^ l ∧ ((1 + z) ^ 2) ^ l ≤ 4 ^ l := fun z hz => by
    have h1 := hz.1; have h2 := hz.2
    exact ⟨Real.one_le_rpow (by nlinarith) h0, Real.rpow_le_rpow (by positivity) (by nlinarith) h0⟩
  have hK10 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 (left_mem_Icc.2 zero_le_one))
  have hK20 : 0 ≤ K2 := (norm_nonneg _).trans (hK2 0 (left_mem_Icc.2 zero_le_one))
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  refine ⟨|l| + K1 * 4 ^ l + K2, hl, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have := mul_nonneg hK10 h4.le; linarith
  · obtain ⟨q1, q2⟩ := hq z hz
    have hz0 := Real.rpow_pos_of_pos hz.1 l
    have h5 := (le_abs_self _).trans (hK1 z ⟨hz.1.le, hz.2.le⟩)
    rw [e z hz, hh]
    calc _ ≤ z ^ l * K1 := by gcongr
      _ = K1 * ((1 + z) ^ 2) ^ l * (z ^ l / ((1 + z) ^ 2) ^ l) := by
          have : ((1 + z) ^ 2) ^ l ≠ 0 := by positivity
          field_simp
      _ ≤ K1 * 4 ^ l * (z ^ l / ((1 + z) ^ 2) ^ l) := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := abs_nonneg l; linarith
  · obtain ⟨q1, q2⟩ := hq z hz
    have hz0 := Real.rpow_pos_of_pos hz.1 l
    have hF := hpos z ⟨hz.1.le, hz.2.le⟩
    have h5 := (le_abs_self _).trans (hK2 z ⟨hz.1.le, hz.2.le⟩)
    rw [Pi.inv_apply, inv_le_iff_one_le_mul₀ hF] at h5
    rw [e z hz, hh]
    calc _ ≤ z ^ l := div_le_self hz0.le q1
      _ ≤ z ^ l * (K2 * Fl κ l z) := le_mul_of_one_le_right hz0.le h5
      _ = K2 * (z ^ l * Fl κ l z) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_pos hz0 hF).le
          have := abs_nonneg l; have := mul_nonneg hK10 h4.le; linarith

theorem par_neg (hκ : 0 < κ) (hκ4 : κ < 4) : ∃ K, ∀ l, lc κ < l → l < 0 → Par κ K l := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, tf⟩ := exists_tframe hκ hκ4
  have hx : ∀ z ∈ Ioo (0 : ℝ) 1, (![z, 1] : Fin 2 → ℝ) ∈ Cfg (0 : Fin 2) 1 := fun z hz =>
    ⟨hz.1, hz.2, fun i h1 h2 => by fin_cases i <;> simp at h1 h2⟩
  set A := |lc κ| with hA
  set M := (1 + 2 * A) * (1 + |1 - 4 / κ|) with hM
  have hA0 : 0 ≤ A := abs_nonneg _
  have hM1 : 1 ≤ M := by have := abs_nonneg (1 - 4 / κ); nlinarith
  set z₀ := 1 / (4 * M) with hz₀
  have hz : z₀ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  refine ⟨A + 2 * z₀ ^ (-A), fun l hl h0 => ?_⟩
  have hlA : |l| ≤ A := by
    have h1 : lc κ < 0 := hl.trans h0
    rw [hA, abs_of_neg h0, abs_of_neg h1]; linarith
  have hlA' : -A ≤ l := (abs_le.1 hlA).1
  have hF1 := Fl_pos hκ hκ4 hl 1 (right_mem_Icc.2 zero_le_one)
  have hnear : ∀ z, 0 ≤ z → z ≤ z₀ → 1 / 2 ≤ Fl κ l z ∧ Fl κ l z ≤ 3 / 2 := fun z a1 a2 => by
    have hK : (1 + |2 * l|) * (1 + |1 - 4 / κ|) ≤ M := by
      rw [hM, abs_mul, abs_two]
      have := abs_nonneg (1 - 4 / κ); gcongr
    have h1 := (near_zero (cf_c hl.le) hK a1 (by
      calc z * (4 * M) ≤ z₀ * (4 * M) := by gcongr
        _ = 1 := by rw [hz₀]; field_simp)).1
    have h2 := abs_le.1 h1
    change -(1 / 2) ≤ Fl κ l z - 1 ∧ Fl κ l z - 1 ≤ 1 / 2 at h2
    constructor <;> linarith [h2.1, h2.2]
  have key : ∀ z ∈ Ioo (0 : ℝ) 1, Fl κ l 1 ≤ hh κ l z ∧ Fl κ l z ≤ Fl κ l 1 := fun z hz => by
    have e := tf.mass_zero hκ hκ4 hl (hx z hz)
    have l1 := tf.one_le_FF hκ hκ4 hl h0 (hx z hz)
    have l2 := tf.FF_le hκ hκ4 hl h0 (hx z hz)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at e l2
    refine ⟨by rw [e]; exact le_mul_of_one_le_left hF1.le l1, ?_⟩
    have h3 : z ^ l * Fl κ l z ≤ z ^ l * Fl κ l 1 := by
      rw [← hh, e]; exact mul_le_mul_of_nonneg_right l2 hF1.le
    exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hz.1 l)
  have hz0A : 1 ≤ z₀ ^ (-A) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2.le (by linarith)
  have hzl : z₀ ^ l ≤ z₀ ^ (-A) := Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le hlA'
  have hz₀b := hnear z₀ hz.1.le le_rfl
  have f1 : Fl κ l 1 ≤ 3 / 2 * z₀ ^ (-A) := by
    refine (key z₀ hz).1.trans ?_
    rw [hh, mul_comm]
    exact mul_le_mul hz₀b.2 hzl (Real.rpow_nonneg hz.1.le _) (by norm_num)
  have f2 : 1 / 2 ≤ Fl κ l 1 := hz₀b.1.trans (key z₀ hz).2
  refine ⟨hl, by linarith, fun z hz' => ?_, fun z hz' => ?_⟩
  · have hz0 := Real.rpow_pos_of_pos hz'.1 l
    rw [Vf, if_pos h0, hh, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(key z hz').2]) hz0.le
  · have hz0 := Real.rpow_pos_of_pos hz'.1 l
    rw [Vf, if_pos h0]
    rcases le_total z z₀ with h | h
    · have h1 := (hnear z hz'.1.le h).1
      rw [hh]
      have : 1 ≤ (A + 2 * z₀ ^ (-A)) * Fl κ l z := by nlinarith
      calc z ^ l ≤ z ^ l * ((A + 2 * z₀ ^ (-A)) * Fl κ l z) := le_mul_of_one_le_right hz0.le this
        _ = _ := by ring
    · have h1 : z ^ l ≤ z₀ ^ (-A) := (Real.rpow_le_rpow_of_nonpos hz.1 h h0.le).trans hzl
      have h2 := (key z hz').1
      nlinarith

/-- **Every admissible parameter is a limit of parameters with one constant.** -/
theorem exists_params (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) :
    ∃ K, 1 ≤ K ∧ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) ∧ ∀ n, Par κ K (u n) := by
  rcases le_or_gt 0 l with h0 | h0
  · obtain ⟨K, hK⟩ := par_nonneg hκ hκ4 h0
    exact ⟨max 1 K, le_max_left _ _, fun _ => l, tendsto_const_nhds, fun _ =>
      hK.mono hκ hκ4 (le_max_right _ _)⟩
  · obtain ⟨K, hK⟩ := par_neg hκ hκ4
    have h1 : Tendsto (fun n : ℕ => l + (-l) * (1 / ((n : ℝ) + 2))) atTop (𝓝 (l + (-l) * 0)) :=
      ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)).const_mul _).const_add _
    rw [mul_zero, add_zero] at h1
    refine ⟨max 1 K, le_max_left _ _, _, h1, fun n => ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h3 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; have := n.cast_nonneg (α := ℝ); linarith
    exact (hK _ (by nlinarith) (by nlinarith)).mono hκ hκ4 (le_max_right _ _)

end IGBlueprint.Lib.ExtZhan
