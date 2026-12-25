import MoT.S03A5A

/-!
# A5, part B: moments of order a little above one (abstract)

The text: "integrate one point `x` of `M_ε` first. Gaussian tilting adds the covariance with `x` to the remaining exponent. Split into
annuli of dyadic radii down to `ε`." In each annulus Hölder's inequality is used again, with the value at `x` at the scale of the annulus.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [MeasurableSpace X]
  {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ b C : ℝ}

namespace LF
variable (H : LF P Y K s₀ b C)
include H

theorem meas_wk_s (s : ℝ) : Measurable fun p : Ω × X => wk Y P (s, p.2) p.1 :=
  H.meas_wk.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- One annulus. -/
theorem annulus {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {ρ s : ℝ} (hρ : s₀ ≤ ρ) (hs : ρ ≤ s) {x : X} (hx : x ∈ K) {A : Set X} (hA : MeasurableSet A)
    {ν : Measure X} [SFinite ν] (hAK : ∀ y ∈ A, y ∈ K ∧ dist y x ≤ Real.exp (-ρ) ∧ (s ≤ ρ ∨ Real.exp (-ρ) / 2 ≤ dist x y)) :
    ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤ ν A ^ p * ex (b * ρ * (p * (1 + p) / 2) + 6 * |C|) := by
  have hP := H.prob
  have hq : 0 < 1 - p := by linarith
  set Z := Y (ρ, x) with hZ
  have hZm : Measurable Z := H.mt _
  have hwm : Measurable (wk Y P (s, x)) := H.meas_wk.comp measurable_prodMk_right
  have hF : Measurable fun ω => ∫⁻ y in A, wk Y P (s, y) ω ∂ν := (H.meas_wk_s s).lintegral_prod_right'
  set Pw := P.withDensity (wk Y P (s, x)) with hPw
  have eR : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ ω, f ω ∂Pw = ∫⁻ ω, wk Y P (s, x) ω * f ω ∂P := fun f hf =>
    lintegral_withDensity_eq_lintegral_mul _ hwm hf
  rw [← eR _ (hF.pow_const p)]
  have v1 : covK Y P (ρ, x) (ρ, x) ≤ b * ρ + C := H.up ρ ρ ρ x hx x hx hρ hρ (Or.inl le_rfl)
  have v2 : covK Y P (s, x) (ρ, x) ≤ b * ρ + C := by
    rw [covK_comm]; exact H.up ρ ρ s x hx x hx hρ (hρ.trans hs) (Or.inl le_rfl)
  have v3 : b * ρ - C ≤ covK Y P (s, x) (ρ, x) := H.lo ρ s ρ x hx x hx hρ hs le_rfl (by rw [dist_self]; exact (Real.exp_pos _).le)
  have c1 : (1 - p) ^ 2 ≤ 1 := by nlinarith
  refine (holder_small hF.aemeasurable hZm.aemeasurable h0 h1 (1 - p)).trans ?_
  have e1 : ∫⁻ ω, (∫⁻ y in A, wk Y P (s, y) ω ∂ν) * ex (-(1 - p) * Z ω) ∂Pw ≤
      ν A * ex (b * ρ * (1 - 2 * (1 - p) + (1 - p) ^ 2 / 2) + 4 * |C|) := by
    have hG : Measurable fun q : Ω × X => wk Y P (s, x) q.1 * (wk Y P (s, q.2) q.1 * ex (-(1 - p) * Z q.1)) :=
      (hwm.comp measurable_fst).mul ((H.meas_wk_s s).mul (measurable_ex.comp ((hZm.comp measurable_fst).const_mul _)))
    rw [eR (fun ω => (∫⁻ y in A, wk Y P (s, y) ω ∂ν) * ex (-(1 - p) * Z ω)) (hF.mul (measurable_ex.comp (hZm.const_mul _)))]
    have : ∀ ω, wk Y P (s, x) ω * ((∫⁻ y in A, wk Y P (s, y) ω ∂ν) * ex (-(1 - p) * Z ω)) =
        ∫⁻ y in A, wk Y P (s, x) ω * (wk Y P (s, y) ω * ex (-(1 - p) * Z ω)) ∂ν := fun ω => by
      rw [lintegral_const_mul' _ _ (show wk Y P (s, x) ω ≠ ⊤ from ex_ne_top _), lintegral_mul_const' _ _ (ex_ne_top _)]
    simp only [this]
    rw [lintegral_lintegral_swap hG.aemeasurable]
    calc _ ≤ ∫⁻ _ in A, ex (b * ρ * (1 - 2 * (1 - p) + (1 - p) ^ 2 / 2) + 4 * |C|) ∂ν := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          obtain ⟨a1, a2, a3⟩ := hAK y hy
          rw [lintegral_wk_wk_tilt H.gauss H.cent (s, x) (s, y) (ρ, x)]
          refine ex_mono ?_
          have w1 := H.up ρ s s x hx y a1 (hρ.trans hs) (hρ.trans hs) a3
          have w2 := H.lo ρ s ρ y a1 x hx hρ hs le_rfl a2
          have k1 := mul_le_mul_of_nonneg_left v1 (sq_nonneg (1 - p))
          have k2 := mul_le_mul_of_nonneg_left v3 hq.le
          have k3 := mul_le_mul_of_nonneg_left w2 hq.le
          have k4 : (1 - p) ^ 2 * C ≤ |C| := (mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg _)).trans (by nlinarith [abs_nonneg C])
          have k5 : (1 - p) * C ≤ |C| := (mul_le_mul_of_nonneg_left (le_abs_self C) hq.le).trans (by nlinarith [abs_nonneg C])
          nlinarith [le_abs_self C, abs_nonneg C]
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have e2 : ∫⁻ ω, ex ((1 - p) * p / (1 - p) * Z ω) ∂Pw ≤ ex (b * ρ * (p + p ^ 2 / 2) + 2 * |C|) := by
    rw [mul_div_cancel_left₀ _ hq.ne', eR (fun ω => ex (p * Z ω)) (measurable_ex.comp (hZm.const_mul _))]
    rw [lintegral_wk_tilt H.gauss H.cent (s, x) (ρ, x)]
    refine ex_mono ?_
    have k1 := mul_le_mul_of_nonneg_left v1 (sq_nonneg p)
    have k2 := mul_le_mul_of_nonneg_left v2 h0.le
    have k4 : p ^ 2 * C ≤ |C| := (mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg _)).trans (by nlinarith [mul_le_mul_of_nonneg_right (show p ^ 2 ≤ 1 by nlinarith) (abs_nonneg C)])
    have k5 : p * C ≤ |C| := (mul_le_mul_of_nonneg_left (le_abs_self C) h0.le).trans (by nlinarith [abs_nonneg C])
    nlinarith [abs_nonneg C]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow e1 h0.le) (ENNReal.rpow_le_rpow e2 hq.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ex_rpow, ex_rpow, mul_assoc, ← ex_add]
  refine mul_le_mul' le_rfl (ex_mono ?_)
  have e3 : (b * ρ * (1 - 2 * (1 - p) + (1 - p) ^ 2 / 2) + 4 * |C|) * p + (b * ρ * (p + p ^ 2 / 2) + 2 * |C|) * (1 - p) =
      b * ρ * (p * (1 + p) / 2) + (4 * p + 2 * (1 - p)) * |C| := by ring
  rw [e3]
  nlinarith [abs_nonneg C]

end LF

/-- Powers of order at most one are subadditive for series. -/
theorem tsum_rpow_le {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (a : ℕ → ℝ≥0∞) : (∑' j, a j) ^ p ≤ ∑' j, a j ^ p := by
  have hf : ∀ s : Finset ℕ, (∑ j ∈ s, a j) ^ p ≤ ∑ j ∈ s, a j ^ p := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add le_rfl ih)
  have ht : Tendsto (fun s : Finset ℕ => (∑ j ∈ s, a j) ^ p) atTop (𝓝 ((∑' j, a j) ^ p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp ENNReal.summable.hasSum
  exact le_of_tendsto' ht fun s => (hf s).trans (ENNReal.sum_le_tsum s)

/-- The annulus number `j` around `x`: `e^{-ρ - (j+1) log 2} < |x-y| ≤ e^{-ρ - j log 2}`. -/
def ann (x : X) (ρ : ℝ) (j : ℕ) : Set X :=
  {y | Real.exp (-(ρ + j * Real.log 2)) / 2 < dist y x ∧ dist y x ≤ Real.exp (-(ρ + j * Real.log 2))}

theorem ann_cover (x : X) (ρ : ℝ) {y : X} (hy : dist y x ≤ Real.exp (-ρ)) (hne : y ≠ x) : ∃ j, y ∈ ann x ρ j := by
  have hd : 0 < dist y x := dist_pos.2 hne
  have he : ∀ j : ℕ, Real.exp (-(ρ + j * Real.log 2)) = Real.exp (-ρ) * (1 / 2) ^ j := fun j => by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [neg_add, Real.exp_add, ← mul_neg, Real.exp_nat_mul, h2]
  have h2 : dist y x / Real.exp (-ρ) ≤ 1 := (div_le_one (Real.exp_pos _)).2 hy
  obtain ⟨j, h3, h4⟩ := exists_nat_pow_near_of_lt_one (y := (1 / 2 : ℝ)) (div_pos hd (Real.exp_pos (-ρ))) h2 (by norm_num) (by norm_num)
  refine ⟨j, ?_, ?_⟩
  · rw [he]
    rw [lt_div_iff₀ (Real.exp_pos _), pow_succ] at h3
    linarith
  · rw [he]
    rw [div_le_iff₀ (Real.exp_pos _)] at h4
    linarith

namespace LF
variable (H : LF P Y K s₀ b C)
include H

/-- **Moments of order `1 + p`** of the measure of a ball at one scale. `ν` has dimension `d`. -/
theorem large [BorelSpace X] [SecondCountableTopology X] {p d c : ℝ} (h0 : 0 < p) (h1 : p < 1) (hc : 0 ≤ c) {θ : ℝ} (hθ : 0 < θ)
    (hθe : θ = p * (d - b * (1 + p) / 2)) {ν : Measure X} [SFinite ν]
    (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) (hν0 : ∀ x, ν {x} = 0) :
    ∃ C' : ℝ, ∀ ρ, s₀ + 1 ≤ ρ → ∀ s, ρ ≤ s → ∀ A ⊆ K, MeasurableSet A → (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 2 * Real.exp (-ρ)) →
      ∫⁻ ω, (∫⁻ x in A, wk Y P (s, x) ω ∂ν) ^ (1 + p) ∂P ≤ ν A * ENNReal.ofReal (C' * Real.exp (-(θ * ρ))) := by
  have hP := H.prob
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  set g := Real.exp (-(θ * Real.log 2)) with hg
  have hg1 : g < 1 := by rw [hg, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [mul_pos hθ hl2])
  have hg0 : 0 < g := Real.exp_pos _
  set M := c ^ p * Real.exp (6 * |C|) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M * (1 - g)⁻¹ * Real.exp (θ * Real.log 2), fun ρ hρ s hs A hAK hA hAd => ?_⟩
  set ρ₁ := ρ - Real.log 2 with hρ₁
  have hr1 : 2 * Real.exp (-ρ) = Real.exp (-ρ₁) := by
    rw [hρ₁, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]
  have one : ∀ x ∈ A, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤
      ENNReal.ofReal (M * (1 - g)⁻¹ * Real.exp (θ * Real.log 2) * Real.exp (-(θ * ρ))) := by
    intro x hx
    have hann : ∀ j, MeasurableSet (ann x ρ₁ j) := fun j =>
      (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
        (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
    have step1 : ∀ ω, (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ≤ ∑' j, (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p := fun ω => by
      refine le_trans (ENNReal.rpow_le_rpow ?_ h0.le) (tsum_rpow_le h0 h1.le _)
      have hsub : A ⊆ {x} ∪ ⋃ j, (A ∩ ann x ρ₁ j) := fun y hy => by
        by_cases h : y = x
        · exact Or.inl h
        · obtain ⟨j, hj⟩ := ann_cover x ρ₁ (by rw [← hr1]; exact hAd y hy x hx) h
          exact Or.inr (mem_iUnion.2 ⟨j, hy, hj⟩)
      refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [Measure.restrict_eq_zero.2 (hν0 x), lintegral_zero_measure, zero_add]
      exact lintegral_iUnion_le _ _
    have mF : ∀ B : Set X, Measurable fun ω => (∫⁻ y in B, wk Y P (s, y) ω ∂ν) ^ p := fun B =>
      ((H.meas_wk_s s).lintegral_prod_right').pow_const p
    have hwm : Measurable (wk Y P (s, x)) := H.meas_wk.comp measurable_prodMk_right
    have term : ∀ j : ℕ, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤
        ENNReal.ofReal (M * Real.exp (-(θ * ρ₁)) * g ^ j) := by
      intro j
      set σ := ρ₁ + j * Real.log 2 with hσ
      have hj : 0 ≤ (j : ℝ) * Real.log 2 := by positivity
      have hσ1 : s₀ ≤ min s σ := le_min (by linarith) (by rw [hσ, hρ₁]; linarith)
      have h := H.annulus h0 h1 (ρ := min s σ) hσ1 (min_le_left _ _) (hAK hx) (hA.inter (hann j)) (ν := ν) fun y hy => by
        refine ⟨hAK hy.1, hy.2.2.trans (Real.exp_le_exp.2 (neg_le_neg (min_le_right _ _))), ?_⟩
        rcases le_total s σ with h | h
        · left; rw [min_eq_left h]
        · right; rw [min_eq_right h, dist_comm]; exact hy.2.1.le
      refine h.trans ?_
      have v1 : ν (A ∩ ann x ρ₁ j) ≤ ENNReal.ofReal (c * Real.exp (-σ) ^ d) :=
        (measure_mono fun y hy => hy.2.2).trans (hν x _ (Real.exp_pos _))
      have hc' : 0 ≤ c * Real.exp (-σ) ^ d := by positivity
      refine (mul_le_mul' (ENNReal.rpow_le_rpow v1 h0.le) (ex_mono (y := b * σ * (p * (1 + p) / 2) + 6 * |C|) ?_)).trans ?_
      · have : b * min s σ ≤ b * σ := mul_le_mul_of_nonneg_left (min_le_right _ _) H.b0
        have h3 : 0 ≤ p * (1 + p) / 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right this h3]
      · rw [ENNReal.ofReal_rpow_of_nonneg hc' h0.le, ex, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.mul_rpow hc (by positivity), ← Real.exp_mul, ← Real.exp_mul, hM, hg, ← Real.exp_nat_mul, Real.exp_add]
        rw [show c ^ p * Real.exp (-σ * d * p) * (Real.exp (b * σ * (p * (1 + p) / 2)) * Real.exp (6 * |C|)) =
          c ^ p * Real.exp (6 * |C|) * (Real.exp (-σ * d * p) * Real.exp (b * σ * (p * (1 + p) / 2))) by ring, ← Real.exp_add,
          mul_assoc (c ^ p * Real.exp (6 * |C|)), ← Real.exp_add]
        congr 2
        rw [hθe, hσ]; ring
    calc _ ≤ ∫⁻ ω, ∑' j, wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (step1 ω)
      _ = ∑' j, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p ∂P :=
          lintegral_tsum fun j => (hwm.mul (mF _)).aemeasurable
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (M * Real.exp (-(θ * ρ₁)) * g ^ j) := ENNReal.tsum_le_tsum term
      _ = ENNReal.ofReal (∑' j : ℕ, M * Real.exp (-(θ * ρ₁)) * g ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_of_lt_one hg0.le hg1).mul_left _)).symm
      _ = _ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hg0.le hg1]
          congr 1
          have : Real.exp (-(θ * ρ₁)) = Real.exp (θ * Real.log 2) * Real.exp (-(θ * ρ)) := by
            rw [← Real.exp_add]; congr 1; rw [hρ₁]; ring
          rw [this]; ring
  have mF : Measurable fun ω => ∫⁻ y in A, wk Y P (s, y) ω ∂ν := (H.meas_wk_s s).lintegral_prod_right'
  calc _ = ∫⁻ ω, ∫⁻ x in A, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂ν ∂P := by
        refine lintegral_congr fun ω => ?_
        have m1 : Measurable fun x => wk Y P (s, x) ω := (H.meas_wk_s s).comp measurable_prodMk_left
        rw [lintegral_mul_const _ m1, ENNReal.rpow_add_of_nonneg _ _ zero_le_one h0.le, ENNReal.rpow_one]
    _ = ∫⁻ x in A, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ∂ν :=
        lintegral_lintegral_swap ((H.meas_wk_s s).mul ((mF.pow_const p).comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (M * (1 - g)⁻¹ * Real.exp (θ * Real.log 2) * Real.exp (-(θ * ρ))) ∂ν :=
        setLIntegral_mono measurable_const one
    _ = _ := by rw [setLIntegral_const, mul_comm]

end LF

end MoT.S03A5
