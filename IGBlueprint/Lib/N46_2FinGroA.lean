import IGBlueprint.Lib.N30_2FinC1Log

/-!
# Node 46.2: the logarithmic bound of the mean, uniformly in the plane

`Pl.far_log`: the proof of `N30_2FinC1.Pl.log_ball` with regions which grow with the scale. At the scale `n` the bound holds at all
points of modulus at most `2^n` whose distance from the complement of the domain is above `2^(1-n)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N30_2FinC1
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)

/-- `N26_2.ae_eventually_lintegral_lt` for regions of exponential area. -/
theorem ae_lint_lt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : ℕ → Ω × ℂ → ℝ} (hF : ∀ n, Measurable (F n)) {S : ℕ → Set ℂ} {c b d a : ℝ}
    (hS : ∀ n : ℕ, volume (S n) ≤ ENNReal.ofReal (Real.exp (d * n + a)))
    (hmom : ∀ n : ℕ, ∀ y ∈ S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
      ENNReal.ofReal (Real.exp (c * n + b))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|) <
      ENNReal.ofReal (Real.exp ((c + d + 1) * n + (a + b))) := by
  set I : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|) with hI
  have hm : ∀ n, Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp |F n p|) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hF n).abs)
  have hIm : ∀ n, Measurable (I n) := fun n => (hm n).lintegral_prod_right'
  have hEI : ∀ n : ℕ, ∫⁻ ω, I n ω ∂P ≤ ENNReal.ofReal (Real.exp ((c + d) * n + (a + b))) := by
    intro n
    rw [hI, lintegral_lintegral_swap (hm n).aemeasurable]
    calc ∫⁻ y in S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P
        ≤ ∫⁻ _ in S n, ENNReal.ofReal (Real.exp (c * n + b)) := setLIntegral_mono measurable_const fun y hy => hmom n y hy
      _ = ENNReal.ofReal (Real.exp (c * n + b)) * volume (S n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (c * n + b)) * ENNReal.ofReal (Real.exp (d * n + a)) := by gcongr; exact hS n
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1)) with hr
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.2 (by simp)
  have hPF : ∀ n : ℕ, P {ω | ENNReal.ofReal (Real.exp ((c + d + 1) * n + (a + b))) ≤ I n ω} ≤ r ^ n := by
    intro n
    refine (meas_ge_le_lintegral_div (hIm n).aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ((hEI n).trans (le_of_eq ?_))
    rw [hr, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hsum : ∑' n : ℕ, P {ω | ENNReal.ofReal (Real.exp ((c + d + 1) * n + (a + b))) ≤ I n ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, r ^ n) ?_ (ENNReal.tsum_le_tsum hPF)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr1).ne'
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simpa [not_le] using hn

/-- The logarithmic bound at all large scales. -/
def Logs (f : ℂ → ℝ) (A : Set ℂ) : Prop :=
  ∃ (α β : ℝ) (N : ℕ), ∀ n ≥ N, ∀ z, ‖z‖ ≤ 2 ^ n → (∀ w ∉ A, 2 * (1 / 2 : ℝ) ^ n < dist z w) → |f z| ≤ α + β * n

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h M : Ω → PlaneField} {A : Ω → Window}

theorem far_log (H : Pl G P r h M A) : ∀ᵐ x ∂P, Logs (hvalue (nf (M x))) (points (A x)) := by
  obtain ⟨C, hC, hV⟩ := bump_var
  have hπ := Real.pi_pos
  set Q : ℕ → Set ℂ := fun n => closedBall 0 (2 ^ n + 1) with hQ
  have hQc : ∀ n, IsCompact (Q n) := fun n => isCompact_closedBall _ _
  have hδ : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hδle : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hQn : ∀ n : ℕ, cthickening ((1 / 2) ^ n) (Q n) ⊆ points (⊤ : Window) := fun n => subset_univ _
  have hMa := H.nfm
  set F : ℕ → Ω × ℂ → ℝ := fun n p => N26_2.bumpField (Q n) (hδ n) (hQn n) (hMa.mk _ p.1) p.2 with hF
  have hFm : ∀ n, Measurable (F n) := fun n => N26_2.measurable_bumpField (hQc n) (hδ n) (hQn n) hMa.measurable_mk
  have h2e : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := fun n => by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
  have hvol : ∀ n : ℕ, volume (Q n) ≤ ENNReal.ofReal (Real.exp (2 * n + Real.log (4 * π))) := fun n => by
    rw [hQ, Complex.volume_closedBall, Real.exp_add, Real.exp_log (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    have e1 : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [e1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) ^ n + 1 ≤ 2 * Real.exp n := by linarith [h2e n, one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 2 by norm_num)]
    have h2 : ((2 : ℝ) ^ n + 1) ^ 2 ≤ (2 * Real.exp n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp (2 * n) = Real.exp n ^ 2 := by rw [← Real.exp_nat_mul]; norm_cast
    rw [h3]; nlinarith
  have hmom : ∀ n : ℕ, ∀ y ∈ Q n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
      ENNReal.ofReal (Real.exp (C / 2 * n + (Real.log 2 + C / 2))) := by
    intro n y hy
    have e : (fun ω => ENNReal.ofReal (Real.exp |F n (ω, y)|)) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp |1 * nf (M ω) (nbp y (hδ n))|) := by
      filter_upwards [hMa.ae_eq_mk] with ω hω
      simp only [hF]
      rw [bumpField_nbp (hδ n) (hQn n) _ hy, ← hω, one_mul (nf (M ω) _)]
    rw [lintegral_congr_ae e]
    refine (H.expo (nbp y (hδ n)) 1).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hy' : ‖y‖ ≤ Real.exp ((n : ℝ) + 1) := by
      have h1 := mem_closedBall_zero_iff.1 hy
      have h2 : (2 : ℝ) * Real.exp n ≤ Real.exp ((n : ℝ) + 1) := by
        rw [Real.exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      linarith [h2e n, one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 2 by norm_num)]
    have hd1 : Real.exp (-((n : ℝ) + 1)) ≤ (1 / 2) ^ n := by
      rw [Real.exp_neg, one_div, inv_pow]
      exact inv_anti₀ (by positivity) ((h2e n).trans (Real.exp_le_exp.2 (by linarith)))
    have h4 := hV _ (by linarith) y _ (hδ n) hy' hd1 ((hδle n).trans (Real.one_le_exp (by linarith)))
    rw [show C / 2 * n + (Real.log 2 + C / 2) = Real.log 2 + C * (n + 1) / 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    linarith
  have hBC := ae_lint_lt hFm (S := Q) hvol hmom
  filter_upwards [hBC, H.hs.2.2.2.1, hMa.ae_eq_mk] with x hx hKx hMx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  obtain ⟨g, hg, hrep⟩ := nf_harm hKx
  have hVo : IsOpen (points (A x)) := (A x).isOpen
  refine ⟨(Real.log (4 * π) + (Real.log 2 + C / 2)) + Real.log (expNegInvGlue 1) - Real.log bumpMass,
    C / 2 + 2 + 1 - 2 * Real.log (1 / 2), N, fun n hn z hz hzK => ?_⟩
  have hball : ∀ y ∈ closedBall z (2 * (1 / 2) ^ n), y ∈ points (A x) := by
    intro y hy
    by_contra hyK
    have := hzK y hyK
    rw [mem_closedBall, dist_comm] at hy
    linarith
  have hBV : closedBall z ((1 / 2) ^ n) ⊆ points (A x) := fun y hy =>
    hball y (closedBall_subset_closedBall (by linarith [hδ n]) hy)
  have hBQ : closedBall z ((1 / 2) ^ n) ⊆ Q n := fun y hy => by
    rw [hQ, mem_closedBall_zero_iff]
    have h2 : ‖y - z‖ ≤ 1 := (mem_closedBall_iff_norm.1 hy).trans (hδle n)
    have h3 := norm_add_le (y - z) z
    rw [sub_add_cancel] at h3; linarith
  have hFg : ∀ y ∈ closedBall z ((1 / 2) ^ n), F n (x, y) = g y := by
    intro y hy
    simp only [hF]
    rw [← hMx]
    refine N26_2.bumpField_eq (hδ n) (hQn n) hVo hg hrep (hBQ hy) fun w hw => hball w ?_
    rw [mem_closedBall] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hb := N26_2.abs_le_of_lintegral hVo hg (hδ n) hBV hBQ (F := fun y => F n (x, y)) hFg (hN n hn).le
  have hlog : Real.log (((1 / 2) ^ n) ^ 2 * bumpMass) = 2 * n * Real.log (1 / 2) + Real.log bumpMass := by
    rw [Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [N26_2.hvalue_eq hVo (subset_univ _) hg hrep (hball z (mem_closedBall_self (by linarith [hδ n])))]
  linarith

end IGBlueprint.Lib.N46_2Fin
