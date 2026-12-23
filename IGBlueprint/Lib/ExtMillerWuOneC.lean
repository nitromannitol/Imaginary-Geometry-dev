import IGBlueprint.Lib.ExtMillerWuOneB

/-!
# Miller–Wu, interior dimension: the one-point lower bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- All parameters of the good event. -/
structure Prm where
  K : ℝ
  p : ℝ
  μ : ℝ
  Θ : ℝ
  Λ : ℝ
  δ : ℝ
  T₁ : ℝ≥0
  T₂ : ℝ≥0

/-- The measurable good event. -/
def Prm.ev (m : Prm) {Ω : Type*} (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) : Set Ω :=
  evB κ B z m.K m.Λ m.δ (tau1 κ B z m.K m.p m.μ m.Θ m.T₁) m.T₂

/-- The parameters are admissible for points of norm at most `R`. -/
structure Prm.Ok (m : Prm) (κ r η d R : ℝ) : Prop where
  A : StA κ r m.K m.p m.μ
  B : StB κ r η d m.δ m.Λ m.K (yU m.T₂)
  hΘ : 2 * R ^ (2 * m.p) ≤ m.Θ
  hT : 1 < m.μ / m.p * m.Θ ^ (-(1 / m.p)) * m.T₁
  hTT : m.T₁ < m.T₂

theorem Prm.exists_ok {κ r : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (hr : r < 1 / 2) {δ₀ R K₀ : ℝ}
    (hδ₀ : 0 < δ₀) : ∃ (m : Prm) (η d : ℝ), m.Ok κ r η d R ∧ m.δ ≤ δ₀ ∧ K₀ ≤ m.K ∧ 1 ≤ m.K := by
  have h4 : 0 < 4 - κ := by linarith
  have h5 : 4 * κ * r ≤ 2 * κ := by nlinarith
  set p := (4 - κ) / (4 * κ) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 2 * κ * p = (4 - κ) / 2 := by rw [hp]; field_simp; ring
  set μ := p * (4 - κ) / 8 with hμ
  have hμ0 : 0 < μ := by positivity
  have hA1 : (4 - κ) / 2 ≤ 4 + κ - 4 * κ * r - 2 * κ * p := by rw [hp1]; linarith
  have hA2 : p * ((4 - κ) / 2) ≤ p * (4 + κ - 4 * κ * r - 2 * κ * p) := by gcongr
  set K := max (max K₀ 2) (4 * (4 + κ) / (4 - κ)) with hK
  have hK2 : 2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : 4 * (4 + κ) / (4 - κ) ≤ K := le_max_right _ _
  set Θ := 2 * |R| ^ (2 * p) + 1 with hΘ
  have hΘ0 : 0 < Θ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ / p * Θ ^ (-(1 / p)))⁻¹)
  have hq0 : 0 < μ / p * Θ ^ (-(1 / p)) := by positivity
  set δ := min δ₀ (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  set T₂ : ℝ≥0 := n + 1 with hT₂
  set V := yU T₂ with hV
  have hV1 : 1 ≤ V := one_le_yU T₂.coe_nonneg
  set d := 2 * (1 / 4) * δ with hd
  set A := 2 * ((1 + K) ^ (2 * (1 / 4 : ℝ)) * V ^ d + (2 * d + κ * (1 / 4)) / (2 * d) * V ^ d) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨⟨K, p, μ, Θ, max ((2 + K) * V) (A ^ (2 : ℝ)), δ, n, T₂⟩, 1 / 4, d,
    ⟨⟨by linarith, by nlinarith, hp0, hμ0, ?_, ?_⟩, ⟨by norm_num, by norm_num, hδ0, by linarith, hd, ?_,
      by linarith, hV1, le_max_left _ _, ?_⟩, ?_, ?_, ?_⟩, min_le_left _ _,
      (le_max_left _ _).trans (le_max_left _ _), by linarith⟩
  · rw [hμ]; nlinarith
  · have h1 : p * ((4 - κ) / 4) ≤ p * (4 + κ - 4 * κ * r - 2 * κ * p) - 2 * μ := by
      rw [hμ]; linarith
    have h2 : 4 * (4 + κ) ≤ K * (4 - κ) := (div_le_iff₀ h4).1 hK3
    have h3 : 4 * (4 + κ) ≤ K ^ 2 * (4 - κ) := by nlinarith
    calc p * (4 + κ) ≤ K ^ 2 * (p * ((4 - κ) / 4)) := by nlinarith
      _ ≤ _ := by gcongr
  · rw [hd]; nlinarith
  · calc A = (A ^ (2 : ℝ)) ^ (2 * (1 / 4 : ℝ)) := by
          rw [← Real.rpow_mul hA0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num)
  · show 2 * R ^ (2 * p) ≤ Θ
    have := (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow R (2 * p))
    linarith
  · show 1 < μ / p * Θ ^ (-(1 / p)) * ((n : ℝ≥0) : ℝ)
    rw [NNReal.coe_natCast]
    exact (inv_lt_iff_one_lt_mul₀' hq0).1 hn
  · show (n : ℝ≥0) < n + 1
    exact lt_add_one _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r η d R : ℝ}
  {z : ℂ} {m : Prm}

theorem Prm.ev_meas (hm : m.Ok κ r η d R) (h : Gb P B) (hz : 0 < z.im) :
    MeasurableSet (m.ev κ B z) := by
  have dy := h.dyn_one κ hz
  have hσ : IsStoppingTime h.fl fun ω => (tau1 κ B z m.K m.p m.μ m.Θ m.T₁ ω : WithTop ℝ≥0) :=
    h.tau1_st hz hm.A.hp
  have hρ := dy.rhoA_st (c := z.im) (N := m.T₂) hσ (continuous_fA (Λ := m.Λ) hm.B.hδ1)
  have hU := dy.stop_meas' hσ
  refine (measurableSet_le (Complex.measurable_re.comp (measurable_fst.comp hU))
    ((Complex.measurable_im.comp (measurable_fst.comp hU)).const_mul m.K)).inter
    (MeasurableSet.inter ?_ ?_)
  · have := hρ.measurable'
    have h1 := this (measurableSet_singleton ((m.T₂ : ℝ≥0) : WithTop ℝ≥0))
    refine (congrArg (MeasurableSet (α := Ω)) ?_).mp h1
    ext ω
    exact WithTop.coe_inj
  · exact measurableSet_le ((continuous_fA hm.B.hδ1).measurable.comp
      ((dy.meas m.T₂).mono (h.fl.le _) le_rfl)) measurable_const

theorem Prm.ev_sub (hm : m.Ok κ r η d R) (h : Gb P B) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (hx : m.K * z.im ≤ z.re) (hzR : ‖z‖ ≤ R) {ω : Ω} (hω : ω ∈ m.ev κ B z) :
    GX m.K m.Λ m.δ m.T₁ m.T₂ (drive κ B ω) z := by
  have dy := h.dyn_one κ hz
  have hc := dy.cont ω
  have hsp := hit_spec (isClosed_C1 (K := m.K) (μ := m.μ) (Θ := m.Θ) hm.A.hp) hc m.T₁
  have hTT := hm.hTT
  have hσN : ∀ ω, tau1 κ B z m.K m.p m.μ m.Θ m.T₁ ω ≤ m.T₂ := fun ω => (hittingBtwn_le ω).trans hTT.le
  have hsp2 := dy.rhoA_spec (σ := tau1 κ B z m.K m.p m.μ m.Θ m.T₁) (N := m.T₂) (f := fA m.Λ m.δ)
    (continuous_fA hm.B.hδ1) hσN hz ω
  have hΘz : 2 * ‖z‖ ^ (2 * m.p) ≤ m.Θ := by
    refine le_trans ?_ hm.hΘ
    have := hm.A.hp
    gcongr
  have hp := h.tau1_path (N := m.T₁) hz hm.A hx hΘz ω le_rfl
  obtain ⟨h1, h2, h3⟩ := hω
  set σ := tau1 κ B z m.K m.p m.μ m.Θ m.T₁ with hσ
  have hKK := hm.B.hK
  have him : ∀ t : ℝ≥0, 0 < (rsProc κ B z t ω).1.im := fun t => im_pos' (h.dc κ ω) hz t.coe_nonneg
  have h0 : 0 ≤ (rsProc κ B z (σ ω) ω).1.re := le_trans (mul_nonneg hKK (him _).le) hp.1
  have h4 := hm.B.fA_start h0 (him _) (h.im_le_yU hz hz1 ω (hσN ω)) h1
  have h5 : z.im ≤ (rsProc κ B z (σ ω) ω).1.im := im_le_im_revMap _ (h.dc κ ω) z hz (NNReal.coe_nonneg _)
  refine ⟨σ ω, ⟨NNReal.coe_nonneg _, by exact_mod_cast hsp.1⟩, fun s hs => ?_, h1, h.dc κ ω, hz, ?_,
    hm.B.hδ, hm.B.hδ1, NNReal.coe_nonneg _, by exact_mod_cast hσN ω, fun s hs => ?_⟩
  · have := hsp.2.1 ⟨s, hs.1⟩ (by exact_mod_cast hs.2)
    simp only [C1, mem_union, not_or] at this
    exact not_le.1 this.1
  · exact lt_of_lt_of_le (by have := hm.B.hV; positivity) hm.B.hΛ1
  · have h6 := hsp2.2.2.1 ⟨s, (NNReal.coe_nonneg _).trans hs.1⟩ (by exact_mod_cast hs.1)
      (le_of_le_of_eq (by exact_mod_cast hs.2) h2.symm)
    have h7 : fA m.Λ m.δ (rsProc κ B z ⟨s, (NNReal.coe_nonneg _).trans hs.1⟩ ω) ≤ 0 :=
      h6.trans (max_le le_rfl (by linarith))
    exact sub_nonpos.1 h7

/-- The constant of the one-point lower bound. -/
def Prm.cLow (m : Prm) (κ r : ℝ) : ℝ :=
  (4 * (yL m.Λ m.δ m.T₁ m.T₂ ^ (-gg κ r) * (m.Λ * yU m.T₂) ^ (2 * r)))⁻¹

/-- **The one-point lower bound.** -/
theorem Prm.lower (hm : m.Ok κ r η d R) (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r) (ha : 0 ≤ rsLam κ r)
    (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hx : m.K * z.im ≤ z.re) (hzR : ‖z‖ ≤ R) :
    ENNReal.ofReal (m.cLow κ r * (z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r))) ≤
      ∫⁻ ω, (m.ev κ B z).indicator (fun ω =>
        ENNReal.ofReal (Real.exp (rsLam κ r * ld (drive κ B ω) z m.T₂))) ω ∂P := by
  have dy := h.dyn_one κ hz
  have hn : 0 < ‖z‖ := hz.trans_le (Complex.im_le_norm _)
  have hΘz : 2 * ‖z‖ ^ (2 * m.p) ≤ m.Θ := by
    refine le_trans ?_ hm.hΘ
    have := hm.A.hp
    gcongr
  have hTT : (m.T₁ : ℝ) < m.T₂ := by exact_mod_cast hm.hTT
  have hσ : IsStoppingTime h.fl fun ω => (tau1 κ B z m.K m.p m.μ m.Θ m.T₁ ω : WithTop ℝ≥0) :=
    h.tau1_st hz hm.A.hp
  have hσN : ∀ ω, tau1 κ B z m.K m.p m.μ m.Θ m.T₁ ω ≤ m.T₂ := fun ω =>
    (hittingBtwn_le ω).trans hm.hTT.le
  have hp := fun ω => h.tau1_path (N := m.T₁) hz hm.A hx hΘz ω le_rfl
  have him : ∀ ω (t : ℝ≥0), 0 < (rsProc κ B z t ω).1.im := fun ω t =>
    im_pos' (h.dc κ ω) hz t.coe_nonneg
  have hKK := hm.B.hK
  have hΛ : 0 < m.Λ := lt_of_lt_of_le (by have := hm.B.hV; positivity) hm.B.hΛ1
  have hL := yL_pos hΛ hm.B.hδ1 hTT
  have hU := one_le_yU m.T₂.coe_nonneg
  have hg := gg_nonneg hκ.le r
  have s1 := h.stage_one hκ.le hz hr ha hm.A hx hΘz hm.hT
  have s2 := h.stage_two hκ hz hz1 hr ha hm.B hσ hσN
    (fun ω => norm_le_of_szL hm.A.hp hm.A.hμ (hp ω).2.1 (hp ω).2.2)
    (fun ω => le_trans (mul_nonneg hKK (him ω _).le) (hp ω).1)
  set Q := yL m.Λ m.δ m.T₁ m.T₂ ^ (-gg κ r) * (m.Λ * yU m.T₂) ^ (2 * r) with hQ
  have hQ0 : 0 < Q := by positivity
  have s3 : ∫⁻ ω, (evB κ B z m.K m.Λ m.δ (tau1 κ B z m.K m.p m.μ m.Θ m.T₁) m.T₂).indicator 1 ω *
        ENNReal.ofReal (rsTest κ r (rsProc κ B z m.T₂ ω)) ∂P ≤ ENNReal.ofReal Q *
      ∫⁻ ω, (m.ev κ B z).indicator (fun ω =>
        ENNReal.ofReal (Real.exp (rsLam κ r * ld (drive κ B ω) z m.T₂))) ω ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ m.ev κ B z
    swap
    · rw [indicator_of_notMem (show ω ∉ evB κ B z m.K m.Λ m.δ _ m.T₂ from hω), zero_mul]; exact zero_le
    rw [indicator_of_mem (show ω ∈ evB κ B z m.K m.Λ m.δ _ m.T₂ from hω), indicator_of_mem hω,
      Pi.one_apply, one_mul, ← ENNReal.ofReal_mul hQ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨u, hu, -, -, hG⟩ := Prm.ev_sub hm h hz hz1 hx hzR hω
    have h1 := hG.yL_le hu.2 hTT
    have h2 := hG.ang m.T₂ ⟨hG.huT, le_rfl⟩
    have h3 := h.im_le_yU (κ := κ) hz hz1 ω (le_refl m.T₂)
    rw [rsTest_MX, MX]
    have h3' : (revMap (drive κ B ω) m.T₂ z).im ≤ yU m.T₂ := h3
    set Y := (revMap (drive κ B ω) m.T₂ z).im
    have hY : 0 < Y := hL.trans_le h1
    have h4 : Y ^ (-gg κ r) ≤ yL m.Λ m.δ m.T₁ m.T₂ ^ (-gg κ r) :=
      Real.rpow_le_rpow_of_nonpos hL h1 (neg_nonpos.2 hg)
    have h5 : Y ^ (1 - m.δ) ≤ yU m.T₂ :=
      (Real.rpow_le_rpow hY.le h3' (by linarith [hm.B.hδ1])).trans
        ((Real.rpow_le_rpow_of_exponent_le hU (by linarith [hm.B.hδ])).trans_eq (Real.rpow_one _))
    have h6 : ‖revMap (drive κ B ω) m.T₂ z‖ ^ (2 * r) ≤ (m.Λ * yU m.T₂) ^ (2 * r) :=
      Real.rpow_le_rpow (norm_nonneg _) (h2.trans (by gcongr)) (by linarith)
    calc _ ≤ Real.exp (rsLam κ r * ld (drive κ B ω) z m.T₂) * yL m.Λ m.δ m.T₁ m.T₂ ^ (-gg κ r) *
          (m.Λ * yU m.T₂) ^ (2 * r) := by gcongr
      _ = _ := by ring
  have s4 := (s1.trans s2).trans (mul_le_mul' le_rfl s3)
  set J := ∫⁻ ω, (m.ev κ B z).indicator (fun ω =>
        ENNReal.ofReal (Real.exp (rsLam κ r * ld (drive κ B ω) z m.T₂))) ω ∂P
  have e1 : rsTest κ r (z, 0) = z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r) := by
    rw [rsTest_val]; simp
  have e2 : m.cLow κ r = (4 * Q)⁻¹ := rfl
  rw [e2, inv_mul_eq_div, ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.div_le_of_le_mul ?_
  rw [e1] at s4
  have e3 : ENNReal.ofReal (z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r)) =
      2 * ENNReal.ofReal (z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r) / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [e3]
  refine (mul_le_mul' le_rfl s4).trans (le_of_eq ?_)
  have e4 : ENNReal.ofReal 4 = 2 * 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [ENNReal.ofReal_mul (p := 4) (q := Q) (by norm_num), e4]
  ring

end IGBlueprint.Lib.ExtMillerWu
