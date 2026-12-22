import IGBlueprint.Lib.N30_2FinC1Log

/-!
# Node 30.2, step C1: the mean in the plane along large circles

On the circle of radius `R = 2^(2^k)` the normalized mean is bounded through its square integral against the bumps of
radius `R/8` with centres in the ball of radius `2R` (`mean_sq`). By `Pl.sq` and `bump_var` the expected square is
`O(2^k)`; after division by `4^k` this is summable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)

/-- The constant of the mean value bound. -/
def mc : ℝ := expNegInvGlue 1 ^ 2 * π / bumpMass ^ 2

theorem mc_nonneg : 0 ≤ mc := by unfold mc; have := Real.pi_pos; positivity

theorem vol_ball (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) : volume (closedBall z δ) = ENNReal.ofReal (π * δ ^ 2) := by
  rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hδ]
  congr 1
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- **The mean value bound for squares.** -/
theorem mean_sq {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g V) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hB : closedBall z δ ⊆ V) :
    ENNReal.ofReal (g z ^ 2) ≤ ENNReal.ofReal (mc / δ ^ 2) * ∫⁻ y in closedBall z δ, ENNReal.ofReal (g y ^ 2) := by
  have hm := bumpMass_pos
  have hcp := isCompact_closedBall z δ
  have hgc : ContinuousOn g (closedBall z δ) := fun w hw => (hg w (hB hw)).1.continuousAt.continuousWithinAt
  have hbc : Continuous (bumpFun z δ) := (InteractingSLE.GFF.contDiff_bumpFun z δ).continuous
  set I := ∫ y in closedBall z δ, g y ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ y in closedBall z δ, bumpFun z δ y * g y = g z * (δ ^ 2 * bumpMass) := by
    rw [← InteractingSLE.GFF.integral_mul_bumpFun_of_harmonic hV hg hδ hB,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_]
    · exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    · rw [mem_closedBall, not_le] at hy
      rw [InteractingSLE.GFF.bumpFun_eq_zero hδ hy.le, zero_mul]
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (closedBall z δ)) (f := g) (ρ := bumpFun z δ)
    ((show Continuous fun y => bumpFun z δ y ^ 2 from hbc.pow 2).continuousOn.integrableOn_compact hcp)
    ((show ContinuousOn (fun y => g y ^ 2) _ from hgc.pow 2).integrableOn_compact hcp)
    ((show ContinuousOn (fun y => bumpFun z δ y * g y) _ from hbc.continuousOn.mul hgc).integrableOn_compact hcp)
  have h3 : ∫ y in closedBall z δ, bumpFun z δ y ^ 2 ≤ expNegInvGlue 1 ^ 2 * (π * δ ^ 2) := by
    have h4 := setIntegral_mono_on (μ := volume) (s := closedBall z δ) (f := fun y => bumpFun z δ y ^ 2)
      (g := fun _ => expNegInvGlue 1 ^ 2)
      ((show Continuous fun y => bumpFun z δ y ^ 2 from hbc.pow 2).continuousOn.integrableOn_compact hcp)
      (continuous_const.continuousOn.integrableOn_compact hcp) isClosed_closedBall.measurableSet
      fun y _ => pow_le_pow_left₀ (InteractingSLE.GFF.bumpFun_nonneg _ _ _) (InteractingSLE.GFF.bumpFun_le _ _ _) 2
    refine h4.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, vol_ball z hδ.le,
      ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  rw [h1] at h2
  have h5 : g z ^ 2 ≤ mc / δ ^ 2 * I := by
    have h6 : (g z * (δ ^ 2 * bumpMass)) ^ 2 ≤ expNegInvGlue 1 ^ 2 * (π * δ ^ 2) * I :=
      h2.trans (mul_le_mul_of_nonneg_right h3 hI0)
    have h7 : mc / δ ^ 2 * I = expNegInvGlue 1 ^ 2 * (π * δ ^ 2) * I / (δ ^ 2 * bumpMass) ^ 2 := by
      unfold mc; field_simp
    rw [h7, le_div_iff₀ (by positivity), ← mul_pow]; exact h6
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((show ContinuousOn (fun y => g y ^ 2) _ from hgc.pow 2).integrableOn_compact hcp) (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (div_nonneg mc_nonneg (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h5

/-- The radii. -/
def rad (k : ℕ) : ℝ := 2 ^ (2 ^ k)

theorem rad_ge (k : ℕ) : 2 ≤ rad k := by
  unfold rad
  calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
    _ ≤ 2 ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow

theorem rad_le (k : ℕ) : 2 * rad k ≤ Real.exp (2 * 2 ^ k) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : rad k ≤ Real.exp (2 ^ k) := by
    have h3 : Real.exp (2 ^ k) = Real.exp 1 ^ (2 ^ k) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3]; exact pow_le_pow_left₀ (by norm_num) h1 _
  have h4 : (2 : ℝ) ≤ Real.exp (2 ^ k) := (rad_ge k).trans h2
  calc 2 * rad k ≤ Real.exp (2 ^ k) * Real.exp (2 ^ k) :=
        mul_le_mul h4 h2 (by linarith [rad_ge k]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem rad_tendsto : Tendsto rad atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k < 2 ^ (2 ^ k) := Nat.lt_two_pow_self
  show (k : ℝ) ≤ 2 ^ (2 ^ k)
  exact_mod_cast (h1.trans h2).le

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h M : Ω → PlaneField} {A : Ω → Window} {K : Ω → Set ℂ}

theorem Pl.far (H : Pl G P r h M A) (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ HarmonicDist (M x) (K x)ᶜ) :
    ∀ᵐ x ∂P, ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) (2 ^ (2 ^ k)), |hvalue (M x) z| ≤ ε * 2 ^ k := by
  obtain ⟨C, hC, hV⟩ := bump_var
  have hπ := Real.pi_pos
  have hR : ∀ k, 0 < rad k := fun k => by linarith [rad_ge k]
  have hδ : ∀ k, 0 < rad k / 8 := fun k => by linarith [hR k]
  have hQc : ∀ k, IsCompact (closedBall (0 : ℂ) (2 * rad k)) := fun k => isCompact_closedBall _ _
  have hQn : ∀ k, cthickening (rad k / 8) (closedBall (0 : ℂ) (2 * rad k)) ⊆ points (⊤ : Window) := fun k =>
    subset_univ _
  have hMa := H.nfm
  set F : ℕ → Ω × ℂ → ℝ := fun k p =>
    N26_2.bumpField (closedBall (0 : ℂ) (2 * rad k)) (hδ k) (hQn k) (hMa.mk _ p.1) p.2 with hF
  have hFm : ∀ k, Measurable (F k) := fun k => N26_2.measurable_bumpField (hQc k) (hδ k) (hQn k) hMa.measurable_mk
  have hF2 : ∀ k, Measurable fun p => ENNReal.ofReal (F k p ^ 2) := fun k => ((hFm k).pow_const 2).ennreal_ofReal
  set S : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (mc / (rad k / 8) ^ 2 / 4 ^ k) *
    ∫⁻ y in closedBall (0 : ℂ) (2 * rad k), ENNReal.ofReal (F k (ω, y) ^ 2) with hS
  have hSm : ∀ k, Measurable (S k) := fun k => (Measurable.lintegral_prod_right' (hF2 k)).const_mul _
  have hmom : ∀ k, ∀ y ∈ closedBall (0 : ℂ) (2 * rad k),
      ∫⁻ ω, ENNReal.ofReal (F k (ω, y) ^ 2) ∂P ≤ ENNReal.ofReal (4 * (C * (2 * 2 ^ k))) := by
    intro k y hy
    have e : (fun ω => ENNReal.ofReal (F k (ω, y) ^ 2)) =ᵐ[P]
        fun ω => ENNReal.ofReal (nf (M ω) (nbp y (hδ k)) ^ 2) := by
      filter_upwards [hMa.ae_eq_mk] with ω hω
      simp only [hF]
      rw [bumpField_nbp (hδ k) (hQn k) _ hy, ← hω]
    rw [lintegral_congr_ae e]
    refine (H.sq _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    refine hV _ (by linarith) y _ (hδ k) ((mem_closedBall_zero_iff.1 hy).trans (rad_le k)) ?_ ?_
    · have h2 : Real.exp (-(2 * 2 ^ k)) ≤ 1 / 4 := by
        have h3 : (4 : ℝ) ≤ Real.exp (2 * 2 ^ k) := by linarith [rad_le k, rad_ge k]
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
      linarith [rad_ge k]
    · linarith [rad_le k, hR k]
  have hES : ∀ k, ∫⁻ ω, S k ω ∂P ≤ ENNReal.ofReal (2048 * π * mc * C * (1 / 2) ^ k) := by
    intro k
    simp only [hS]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (hF2 k)),
      lintegral_lintegral_swap (hF2 k).aemeasurable]
    have h1 : ∫⁻ y in closedBall (0 : ℂ) (2 * rad k), ∫⁻ ω, ENNReal.ofReal (F k (ω, y) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * (C * (2 * 2 ^ k))) * ENNReal.ofReal (π * (2 * rad k) ^ 2) := by
      refine (setLIntegral_mono' isClosed_closedBall.measurableSet (hmom k)).trans_eq ?_
      rw [setLIntegral_const, vol_ball 0 (by linarith [hR k])]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    have h2 : 0 ≤ mc / (rad k / 8) ^ 2 / 4 ^ k := by have := mc_nonneg; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h2]
    congr 1
    have h3 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    have h4 := (hR k).ne'
    rw [h3, one_div, inv_pow]
    field_simp; ring
  have hsum : ∫⁻ ω, ∑' k, S k ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hSm k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hES)
    have h0 := mc_nonneg
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hSm) hsum, hK, hMa.ae_eq_mk] with x hx hKx hMx ε hε
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hVo : IsOpen (K x)ᶜ := hKx.1.isClosed.isOpen_compl
  obtain ⟨g, hg, hrep⟩ := nf_harm hKx.2
  obtain ⟨ρ, hρ⟩ := hKx.1.isBounded.subset_closedBall 0
  have h2k : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) ^ 2) by
      rw [ENNReal.ofReal_pos]; positivity)), rad_tendsto.eventually_gt_atTop (2 * ρ),
    h2k.eventually_ge_atTop (|M x (unitTest ⊤)| / (ε / 2))] with k h1 h2 h3 z hz
  have hzn : ‖z‖ = rad k := mem_sphere_zero_iff_norm.1 hz
  have hball : ∀ y ∈ closedBall z (2 * (rad k / 8)), y ∈ (K x)ᶜ := by
    intro y hy hyK
    have h4 := mem_closedBall_zero_iff.1 (hρ hyK)
    have h5 := mem_closedBall_iff_norm'.1 hy
    have h6 := norm_sub_norm_le z y
    linarith [hR k]
  have hBV : closedBall z (rad k / 8) ⊆ (K x)ᶜ := fun y hy =>
    hball y (closedBall_subset_closedBall (by linarith [hδ k]) hy)
  have hBQ : closedBall z (rad k / 8) ⊆ closedBall 0 (2 * rad k) := fun y hy => by
    rw [mem_closedBall_zero_iff]
    have h5 := mem_closedBall_iff_norm.1 hy
    have h6 := norm_sub_norm_le y z
    linarith [hR k]
  have hFg : ∀ y ∈ closedBall z (rad k / 8), F k (x, y) = g y := by
    intro y hy
    simp only [hF]
    rw [← hMx]
    refine N26_2.bumpField_eq (hδ k) (hQn k) hVo hg hrep (hBQ hy) fun w hw => hball w ?_
    rw [mem_closedBall] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hb := mean_sq hVo hg (hδ k) hBV
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have h7 : ENNReal.ofReal (g z ^ 2 / 4 ^ k) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    refine le_trans ?_ h1
    have h8 : ∫⁻ y in closedBall z (rad k / 8), ENNReal.ofReal (g y ^ 2) ≤
        ∫⁻ y in closedBall (0 : ℂ) (2 * rad k), ENNReal.ofReal (F k (x, y) ^ 2) := by
      refine le_trans (le_of_eq ?_) (lintegral_mono_set hBQ)
      exact setLIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy => by
        show _ = ENNReal.ofReal (F k (x, y) ^ 2)
        rw [hFg y hy]
    have h9 := hb.trans (mul_le_mul_right h8 _)
    simp only [hS]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv (mc / _),
      ENNReal.ofReal_mul (div_nonneg mc_nonneg (sq_nonneg _)), mul_right_comm]
    exact mul_le_mul_left h9 _
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), div_le_iff₀ h4k] at h7
  have h10 : |g z| ≤ ε / 2 * 2 ^ k := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; norm_num at h7 ⊢; exact h7
  have hzV : z ∈ (K x)ᶜ := hBV (mem_closedBall_self (hδ k).le)
  have h11 := nf_value hVo hKx.2 hzV
  rw [N26_2.hvalue_eq hVo (subset_univ _) hg hrep hzV] at h11
  have h12 : |M x (unitTest ⊤)| ≤ ε / 2 * 2 ^ k := by
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have h13 : hvalue (M x) z = g z + M x (unitTest ⊤) := by linarith
  rw [h13]
  refine (abs_add_le _ _).trans ?_
  linarith

end IGBlueprint.Lib.N30_2FinC1
