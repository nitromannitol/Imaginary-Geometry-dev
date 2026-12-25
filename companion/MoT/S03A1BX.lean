import Mathlib
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# A1b, part X: Gaussian sequences with variances `C/n` converge almost surely

`ae_conv`: if `E exp (± t (Y m - Y n)) ≤ e` for `t = √(n / C)`, `n ≤ m`, then `Y` converges almost surely (the whole sequence, not only a
subsequence). `ae_l1`: almost sure convergence and bounded second moments give convergence in mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem pow4_le (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 4 ≤ 24 * Real.exp y := fun y hy => by
    have := Real.pow_div_factorial_le_exp y hy 4
    norm_num [Nat.factorial] at this; linarith
  rcases le_total 0 x with hx | hx
  · linarith [h x hx, Real.exp_pos (-x)]
  · have := h (-x) (by linarith)
    rw [Even.neg_pow (by decide)] at this; linarith [Real.exp_pos x]

/-- The fourth moment from exponential moments. -/
theorem mom4 {X : Ω → ℝ} (hX : Measurable X) {V : ℝ} (hV : 0 < V)
    (h : ∀ t : ℝ, t ^ 2 = V⁻¹ → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P ≤ ENNReal.ofReal 3) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P ≤ ENNReal.ofReal (144 * V ^ 2) := by
  set t := (Real.sqrt V)⁻¹ with ht
  have ht2 : t ^ 2 = V⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt hV.le]
  have h1 := h t ht2
  have h2 := h (-t) (by rw [neg_sq, ht2])
  have hp : ∀ ω, ENNReal.ofReal (X ω ^ 4) ≤ ENNReal.ofReal (24 * V ^ 2) * (ENNReal.ofReal (Real.exp (t * X ω)) + ENNReal.ofReal (Real.exp (-t * X ω))) := fun ω => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := pow4_le (t * X ω)
    have h4 : t ^ 4 * V ^ 2 = 1 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; field_simp
    rw [neg_mul]
    calc X ω ^ 4 = V ^ 2 * (t * X ω) ^ 4 := by rw [mul_pow]; linear_combination -(X ω ^ 4) * h4
      _ ≤ V ^ 2 * (24 * (Real.exp (t * X ω) + Real.exp (-(t * X ω)))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have m1 : ∀ c : ℝ, Measurable fun ω => ENNReal.ofReal (Real.exp (c * X ω)) := fun c => ((hX.const_mul c).exp).ennreal_ofReal
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (m1 t)]
  refine (mul_le_mul_right (add_le_add h1 h2) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem ae_zero_of_mom4 {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {c : ℕ → ℝ} (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n)
    (h : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 4) ∂P ≤ ENNReal.ofReal (c n)) : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have m : ∀ n, Measurable fun ω => ENNReal.ofReal (X n ω ^ 4) := fun n => ((hX n).pow_const 4).ennreal_ofReal
  have h1 : ∫⁻ ω, ∑' n, ENNReal.ofReal (X n ω ^ 4) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (m n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hc]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum m) h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h3 : Tendsto (fun n => X n ω ^ 4) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    refine this.congr fun n => ?_
    simp only [Function.comp, ENNReal.toReal_ofReal (by positivity : 0 ≤ X n ω ^ 4)]
  have h4 := (h3.sqrt).sqrt
  rw [Real.sqrt_zero, Real.sqrt_zero] at h4
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h4.congr fun n => ?_)
  rw [show X n ω ^ 4 = (X n ω ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl

/-- **Almost sure convergence.** -/
theorem ae_conv [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) {C : ℝ} (hC : 0 < C)
    (h : ∀ n m : ℕ, n ≤ m → ∀ t : ℝ, t ^ 2 = (C * ((n : ℝ) + 1)⁻¹)⁻¹ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (Y m ω - Y n ω))) ∂P ≤ ENNReal.ofReal 3) :
    ∀ᵐ ω ∂P, ∃ v, Tendsto (fun n => Y n ω) atTop (𝓝 v) := by
  have h4 : ∀ n m : ℕ, n ≤ m → ∫⁻ ω, ENNReal.ofReal ((Y m ω - Y n ω) ^ 4) ∂P ≤ ENNReal.ofReal (144 * (C * ((n : ℝ) + 1)⁻¹) ^ 2) := fun n m hnm =>
    mom4 ((hY m).sub (hY n)) (by positivity) (h n m hnm)
  -- the dyadic subsequence
  have a1 : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ ((k : ℝ) / 4) * (Y (2 ^ (k + 1)) ω - Y (2 ^ k) ω)) atTop (𝓝 0) := by
    refine ae_zero_of_mom4 (fun k => ((hY _).sub (hY _)).const_mul _) (c := fun k => 144 * C ^ 2 * (3 / 8 : ℝ) ^ k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun k => by positivity) fun k => ?_
    have e : ∀ ω, ENNReal.ofReal (((3 / 2 : ℝ) ^ ((k : ℝ) / 4) * (Y (2 ^ (k + 1)) ω - Y (2 ^ k) ω)) ^ 4) =
        ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * ENNReal.ofReal ((Y (2 ^ (k + 1)) ω - Y (2 ^ k) ω) ^ 4) := fun ω => by
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 1; push_cast; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h4 _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ((((2 ^ k : ℕ) : ℝ) + 1)⁻¹) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
      have : (((2 ^ k : ℕ) : ℝ) + 1)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (by push_cast; linarith)
      refine (pow_le_pow_left₀ (by positivity) this 2).trans (le_of_eq ?_)
      rw [← inv_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    calc (3 / 2 : ℝ) ^ k * (144 * (C * (((2 ^ k : ℕ) : ℝ) + 1)⁻¹) ^ 2) = 144 * C ^ 2 * ((3 / 2 : ℝ) ^ k * ((((2 ^ k : ℕ) : ℝ) + 1)⁻¹) ^ 2) := by ring
      _ ≤ 144 * C ^ 2 * ((3 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  -- the points in between
  have a2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Y n ω - Y (2 ^ Nat.log 2 n) ω) atTop (𝓝 0) := by
    have hs : Summable fun n : ℕ => 144 * C ^ 2 * (16 * (1 / ((n : ℝ) + 1) ^ 2)) :=
      ((((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr fun n => by push_cast; rfl).mul_left _).mul_left _
    have : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Y (n + 1) ω - Y (2 ^ Nat.log 2 (n + 1)) ω) atTop (𝓝 0) := by
      refine ae_zero_of_mom4 (fun k => (hY _).sub (hY _)) hs (fun k => by positivity) fun n => ?_
      refine (h4 _ _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))).trans (ENNReal.ofReal_le_ofReal ?_)
      have h6 : (n : ℝ) + 1 < 2 * ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1)
        rw [pow_succ] at this
        have h7 : ((n + 1 : ℕ) : ℝ) < ((2 ^ Nat.log 2 (n + 1) * 2 : ℕ) : ℝ) := Nat.cast_lt.2 this
        push_cast at h7 ⊢; linarith
      have h8 : (((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) + 1)⁻¹ ≤ 4 * ((n : ℝ) + 1)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc 144 * (C * (((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) + 1)⁻¹) ^ 2 ≤ 144 * (C * (4 * ((n : ℝ) + 1)⁻¹)) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    filter_upwards [this] with ω hω using (tendsto_add_atTop_iff_nat 1).1 hω
  filter_upwards [a1, a2] with ω h1 h2
  have hq1 : (0 : ℝ) < (3 / 2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set q : ℝ := ((3 / 2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ with hq
  have hq2 : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hq0 : 0 < q := inv_pos.2 hq1
  have hk : ∀ k : ℕ, (3 / 2 : ℝ) ^ ((k : ℝ) / 4) = (q ^ k)⁻¹ := fun k => by
    rw [hq, inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsum : Summable fun k : ℕ => dist (Y (2 ^ k) ω) (Y (2 ^ (k + 1)) ω) := by
    have hev : ∀ᶠ k : ℕ in atTop, |(3 / 2 : ℝ) ^ ((k : ℝ) / 4) * (Y (2 ^ (k + 1)) ω - Y (2 ^ k) ω)| < 1 := by
      have := (tendsto_zero_iff_abs_tendsto_zero _).1 h1
      exact this.eventually (gt_mem_nhds one_pos)
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => q ^ k) (summable_geometric_of_lt_one hq0.le hq2) ?_
    filter_upwards [hev] with k hk1
    rw [hk k, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hq0 k)), inv_mul_lt_iff₀ (pow_pos hq0 k), mul_one] at hk1
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]; exact hk1.le
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  refine ⟨v, ?_⟩
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩
  have h3 := h2.add (hv.comp hlog)
  rw [zero_add] at h3
  exact h3.congr fun n => by simp only [Function.comp]; ring

/-- **Almost sure convergence and bounded second moments give convergence in mean.** -/
theorem ae_l1 [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h2 : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (F n ω ^ 2) ∂P ≤ A) :
    Tendsto (fun n => ∫⁻ ω, ‖F n ω - G ω‖ₑ ∂P) atTop (𝓝 0) := by
  have hG2 : ∫⁻ ω, ENNReal.ofReal (G ω ^ 2) ∂P ≤ A := by
    have e : ∀ᵐ ω ∂P, ENNReal.ofReal (G ω ^ 2) = liminf (fun n => ENNReal.ofReal (F n ω ^ 2)) atTop := by
      filter_upwards [h] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae e]
    refine (lintegral_liminf_le fun n => ((hF n).pow_const 2).ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, h3, h4⟩ := (hb.and h2).exists
    exact h3.trans h4
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨η, hη, hηA⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * A + 2 * A) (b := ε / 2) (by finiteness) hε2
  have hη' : (0 : ℝ) < η := hη
  have hp : ∀ n ω, ‖F n ω - G ω‖ₑ ≤ ENNReal.ofReal (min |F n ω - G ω| (η : ℝ)⁻¹) +
      η * (2 * ENNReal.ofReal (F n ω ^ 2) + 2 * ENNReal.ofReal (G ω ^ 2)) := fun n ω => by
    set x := F n ω - G ω with hx
    have e1 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have e2 : (η : ℝ≥0∞) = ENNReal.ofReal η := by simp
    rw [← ofReal_norm, Real.norm_eq_abs, e1, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hη'.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : x ^ 2 ≤ 2 * F n ω ^ 2 + 2 * G ω ^ 2 := by rw [hx]; nlinarith [sq_nonneg (F n ω + G ω)]
    have h4 : (η : ℝ) * x ^ 2 ≤ η * (2 * F n ω ^ 2 + 2 * G ω ^ 2) := mul_le_mul_of_nonneg_left h3 hη'.le
    rcases le_total |x| (η : ℝ)⁻¹ with h5 | h5
    · rw [min_eq_left h5]; nlinarith [mul_nonneg hη'.le (sq_nonneg x)]
    · have h6 : 1 ≤ η * |x| := by rwa [inv_le_iff_one_le_mul₀' hη'] at h5
      have h7 : |x| ≤ η * x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have : (0 : ℝ) ≤ min |x| (η : ℝ)⁻¹ := by positivity
      linarith
  have hlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min |F n ω - G ω| (η : ℝ)⁻¹) ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun n ω => ENNReal.ofReal (min |F n ω - G ω| (η : ℝ)⁻¹)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (η : ℝ)⁻¹) (fun n => (((hF n).sub hG).abs.min measurable_const).ennreal_ofReal)
      (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _)) (by simp) (by
        filter_upwards [h] with ω hω
        have h3 := ((hω.sub_const (G ω)).abs.min (tendsto_const_nhds (x := (η : ℝ)⁻¹)))
        rw [sub_self, abs_zero, min_eq_left (by positivity)] at h3
        have h5 := (ENNReal.continuous_ofReal.tendsto _).comp h3
        rwa [ENNReal.ofReal_zero] at h5)
    simpa using this
  filter_upwards [h2, (ENNReal.tendsto_nhds_zero.1 hlim) (ε / 2) (ENNReal.half_pos hε.ne')] with n h3 h4
  have m1 : Measurable fun ω => ENNReal.ofReal (min |F n ω - G ω| (η : ℝ)⁻¹) := (((hF n).sub hG).abs.min measurable_const).ennreal_ofReal
  have m2 : Measurable fun ω => 2 * ENNReal.ofReal (F n ω ^ 2) := (((hF n).pow_const 2).ennreal_ofReal).const_mul _
  refine (lintegral_mono (hp n)).trans ?_
  rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left m2, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  calc _ ≤ ε / 2 + ε / 2 := add_le_add h4 (le_trans (by gcongr) hηA.le)
    _ = ε := ENNReal.add_halves ε

end MoT.S03A1B
