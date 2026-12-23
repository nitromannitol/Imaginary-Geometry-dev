import IGBlueprint.Lib.ExtZhanLim
import IGBlueprint.Lib.ExtZhanScale

/-! # The total mass of the pair weight -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ l : ℝ} {W : ℝ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem tendsto_disc (h : Alive W) (hT : Tame W) (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) (hI : Tendsto (In W (x a)) atTop atTop) {G : ℝ → ℝ}
    (hG : ContinuousWithinAt G (Ioc 0 1) 1) :
    Tendsto (disc W x (lamR m) fun z => G (z a / z b)) atTop (𝓝 (Real.exp (-Lam W m x) * G 1)) := by
  refine ((Real.continuous_exp.tendsto _).comp (tendsto_acc h hT m hx).neg).mul ?_
  refine hG.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h.ratio_tendsto hT hx.1 hx.2.1 hI, ?_⟩)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := Ord_ratio hx (h.Xv_mem_Ord (Cfg.pos hx) ht)
  exact ⟨this.1, this.2.le⟩

theorem hh_cont (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) : ContinuousWithinAt (hh κ l) (Ioc 0 1) 1 :=
  ((Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).continuousWithinAt).mul
    (((contOn_Fl hκ hκ4 hl) 1 (right_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self)

theorem hh_one : hh κ l 1 = Fl κ l 1 := by simp [hh]

theorem exists_hh_bound (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ Icc (0 : ℝ) 1, |Fl κ l z| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (contOn_Fl hκ hκ4 hl)
  exact ⟨K, (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one)), hK⟩

theorem wp_zero (a b : ι) : wp κ l a b (fun _ _ => 0) = sg a b (pl κ l) := by
  funext i j; simp [wp]

/-- **The tilted martingale, on events of finite time.** -/
theorem TFrame.mass (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    Integrable (fun ω => Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x) * Fl κ l 1) P ∧
    Integrable (fun ω => disc (drive κ B ω) x (lamR (sg a b (pl κ l)))
      (fun z => hh κ l (z a / z b)) t) P ∧
    ∫ ω in A, disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun z => hh κ l (z a / z b)) t ∂P =
      ∫ ω in A, Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x) * Fl κ l 1 ∂P := by
  obtain ⟨K, hK, hKb⟩ := exists_hh_bound hκ hκ4 hl.le
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  have h := tf.toFrame.lim_mart hκ hκ4 hl hx (m := fun _ _ => 0) (fun _ _ => le_rfl)
    (F := fun z => hh κ l (z a / z b))
    (contDiffOn_ratio hOC (contDiffOn_hh (conv_cf hκ hκ4 hl.le) 3)) hK (fun y hy => by
      have := Ord_ratio hx hy
      rw [hh, abs_mul, abs_of_nonneg (Real.rpow_nonneg this.1.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hKb _ ⟨this.1.le, this.2.le⟩) (Real.rpow_nonneg this.1.le _))
    (fun y hy => by rw [wp_zero]; exact gen_hh hκ hκ4 hl.le (isOpen_Ord x) hOC hy) t hA
    (L := fun ω => Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x) * Fl κ l 1) (by
      filter_upwards [tf.toFrame.ae_top hκ] with ω hω
      have h1 := tendsto_disc (tf.alive ω) (tf.tame ω) (sg a b (pl κ l)) hx (hω _ hx.1)
        (hh_cont hκ hκ4 hl.le)
      rw [hh_one] at h1
      rw [wp_zero]
      exact h1.comp tendsto_natCast_atTop_atTop)
  simpa only [wp_zero] using h

theorem TFrame.mass_zero (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) :
    hh κ l (x a / x b) = FF κ P B (sg a b (pl κ l)) x * Fl κ l 1 := by
  have hP := tf.bm.isProbabilityMeasure'
  have h := (tf.mass hκ hκ4 hl hx 0 (A := univ) MeasurableSet.univ).2.2
  simp only [Measure.restrict_univ, NNReal.coe_zero, (tf.alive _).disc_zero (Cfg.pos hx)] at h
  rw [integral_mul_const] at h
  simpa [FF] using h

/-- **Positivity of the hypergeometric factor.** -/
theorem Fl_pos (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) : ∀ z ∈ Icc (0 : ℝ) 1, 0 < Fl κ l z := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, tf⟩ := exists_tframe hκ hκ4
  have hP := tf.bm.isProbabilityMeasure'
  have hx : ∀ z ∈ Ioo (0 : ℝ) 1, (![z, 1] : Fin 2 → ℝ) ∈ Cfg (0 : Fin 2) 1 := fun z hz =>
    ⟨hz.1, hz.2, fun i h1 h2 => by fin_cases i <;> simp at h1 h2⟩
  have hFF : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ FF κ P B (sg (0 : Fin 2) 1 (pl κ l)) ![z, 1] := fun z _ =>
    integral_nonneg fun ω => (Real.exp_pos _).le
  have key : ∀ z ∈ Ioo (0 : ℝ) 1, hh κ l z = FF κ P B (sg (0 : Fin 2) 1 (pl κ l)) ![z, 1] * Fl κ l 1 :=
    fun z hz => by simpa using tf.mass_zero hκ hκ4 hl (hx z hz)
  set K := (1 + |2 * l|) * (1 + |1 - 4 / κ|) with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg (2 * l); have := abs_nonneg (1 - 4 / κ); nlinarith
  have hsmall : ∀ z, 0 ≤ z → z * (4 * K) ≤ 1 → 0 < Fl κ l z := fun z h0 h1 => by
    have := (near_zero (cf_c hl.le) le_rfl h0 h1).1
    have := (abs_le.1 this).1
    change -(1 / 2) ≤ Fl κ l z - 1 at this
    linarith
  have h1 : 0 < Fl κ l 1 := by
    have hz : 1 / (4 * K) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith⟩
    have h2 := hsmall _ hz.1.le (by field_simp; exact le_rfl)
    have h3 : 0 < hh κ l (1 / (4 * K)) := mul_pos (Real.rpow_pos_of_pos hz.1 _) h2
    rw [key _ hz] at h3
    by_contra hcon
    exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hFF _ hz) (not_lt.1 hcon)))
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h0 | h0
  · exact h0 ▸ hsmall 0 le_rfl (by simp)
  rcases eq_or_lt_of_le hz.2 with h2 | h2
  · exact h2 ▸ h1
  have hzz : z ∈ Ioo (0 : ℝ) 1 := ⟨h0, h2⟩
  have hi := (tf.mass hκ hκ4 hl (hx z hzz) 0 (A := univ) MeasurableSet.univ).1
  have hi' : Integrable (fun ω => Real.exp (-Lam (drive κ B ω) (sg (0 : Fin 2) 1 (pl κ l)) ![z, 1])) P := by
    simpa [mul_assoc, h1.ne'] using hi.mul_const (Fl κ l 1)⁻¹
  have h4 : 0 < FF κ P B (sg (0 : Fin 2) 1 (pl κ l)) ![z, 1] := by
    rw [FF, integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le) hi']
    have : Function.support (fun ω => Real.exp (-Lam (drive κ B ω) (sg (0 : Fin 2) 1 (pl κ l)) ![z, 1])) =
        univ := by ext ω; simp [Real.exp_ne_zero]
    rw [this]; simp
  have h5 : 0 < hh κ l z := by rw [key z hzz]; exact mul_pos h4 h1
  exact pos_of_mul_pos_right h5 (Real.rpow_nonneg h0.le _)

end IGBlueprint.Lib.ExtZhan
