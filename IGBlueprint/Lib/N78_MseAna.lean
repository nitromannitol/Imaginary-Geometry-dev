import IGBlueprint.Lib.N78_MsePts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Node 78.1, the Markov step: a bounded martingale with weak limit `0`

`mart_zero`: functions `d n`, bounded in `L²`, orthogonal increments, equal along the even numbers and at last to functions with weak limit `0` on one
event and along the odd numbers on another event, where the two events are all. Then `d n = 0` for each `n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}

theorem inn {f g : Ξ → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂Q := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]
  simp [mul_comm]

/-- Functions bounded in `L²` which are at last `0` at almost every point tend to `0` in `L¹`. -/
theorem van [IsProbabilityMeasure Q] {f : ℕ → Ξ → ℝ} {C : ℝ} (hf : ∀ n, MemLp (f n) 2 Q) (hC : ∀ n, ∫ x, f n x ^ 2 ∂Q ≤ C)
    (h0 : ∀ᵐ x ∂Q, ∀ᶠ n in atTop, f n x = 0) : Tendsto (fun n => ∫ x, |f n x| ∂Q) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hC 0)
  have hu : ∀ l : ℝ, 0 < l → Tendsto (fun n => ∫ x, min 1 (l * |f n x|) ∂Q) atTop (𝓝 0) := by
    intro l hl
    have := tendsto_integral_of_dominated_convergence (μ := Q) (F := fun n x => min 1 (l * |f n x|)) (f := fun _ => 0) (fun _ => 1)
      (fun n => aestronglyMeasurable_const.inf ((hf n).1.norm.const_mul l)) (integrable_const _)
      (fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _)
      (h0.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun n e => by simp [e]))
    simpa using this
  have hi : ∀ n, Integrable (fun x => |f n x|) Q := fun n => ((hf n).integrable (by norm_num)).abs
  have hi2 : ∀ n l, Integrable (fun x => min 1 (l * |f n x|)) Q := fun n l => by
    refine ((integrable_const (1 : ℝ)).inf ((hi n).const_mul l))
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun ε hε => ?_⟩
  obtain ⟨l, hl, hlC⟩ : ∃ l : ℝ, 0 < l ∧ l * C < ε / 2 := by
    refine ⟨ε / 2 / (C + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(hu l hl).eventually (gt_mem_nhds (show 0 < l * (ε / 2) by positivity))] with n hn
  have key : ∫ x, |f n x| ∂Q ≤ l * ∫ x, f n x ^ 2 ∂Q + l⁻¹ * ∫ x, min 1 (l * |f n x|) ∂Q := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hf n).integrable_sq.const_mul l) ((hi2 n l).const_mul _)]
    refine integral_mono (hi n) (((hf n).integrable_sq.const_mul l).add ((hi2 n l).const_mul _)) fun x => ?_
    show |f n x| ≤ l * f n x ^ 2 + l⁻¹ * min 1 (l * |f n x|)
    rcases le_total 1 (l * |f n x|) with h | h
    · rw [min_eq_left h, ← sq_abs]
      have : 0 < l⁻¹ := by positivity
      nlinarith [abs_nonneg (f n x)]
    · rw [min_eq_right h, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
      have : 0 ≤ l * f n x ^ 2 := by positivity
      linarith
  have h2 : l⁻¹ * ∫ x, min 1 (l * |f n x|) ∂Q < ε / 2 := by
    rw [inv_mul_lt_iff₀ hl]; exact hn
  have h3 : l * ∫ x, f n x ^ 2 ∂Q ≤ l * C := mul_le_mul_of_nonneg_left (hC n) hl.le
  linarith

theorem bmul {X f : Ξ → ℝ} (hX : Measurable X) (hb : ∀ x, |X x| ≤ 1) (hf : MemLp f 2 Q) : MemLp (fun x => X x * f x) 2 Q :=
  hf.of_le (hX.aestronglyMeasurable.mul hf.1) (.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x))

/-- A weak limit which vanishes against the bounded functions of an event is `0` there. -/
theorem lim_zero [IsProbabilityMeasure Q] {g : Ξ → ℝ} (hg : MemLp g 2 Q) {E : Set Ξ} (hE : MeasurableSet E)
    (h : ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → ∫ x, E.indicator X x * g x ∂Q = 0) : ∀ᵐ x ∂Q, x ∈ E → g x = 0 := by
  obtain ⟨g', hg', e⟩ : ∃ g' : Ξ → ℝ, Measurable g' ∧ g =ᵐ[Q] g' := ⟨hg.1.mk g, hg.1.stronglyMeasurable_mk.measurable, hg.1.ae_eq_mk⟩
  have hX : Measurable fun x => g' x / (1 + |g' x|) := hg'.div (measurable_const.add (measurable_abs.comp hg'))
  have hb : ∀ x, |g' x / (1 + |g' x|)| ≤ 1 := fun x => by
    have : 0 < 1 + |g' x| := by positivity
    rw [abs_div, abs_of_pos this, div_le_one this]
    linarith
  have h1 := h _ hX hb
  have hb' : ∀ x, |E.indicator (fun x => g' x / (1 + |g' x|)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]; exact hb x
    · rw [indicator_of_notMem hx]; simp
  have hi : Integrable (fun x => E.indicator (fun x => g' x / (1 + |g' x|)) x * g x) Q :=
    (bmul (hX.indicator hE) hb' hg).integrable (by norm_num)
  have hnn : 0 ≤ᵐ[Q] fun x => E.indicator (fun x => g' x / (1 + |g' x|)) x * g x := by
    filter_upwards [e] with x ex
    show 0 ≤ E.indicator (fun x => g' x / (1 + |g' x|)) x * g x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, ex, div_mul_eq_mul_div]
      have := mul_self_nonneg (g' x)
      positivity
    · rw [indicator_of_notMem hx, zero_mul]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h1, e] with x hx ex hxE
  have hx' : E.indicator (fun x => g' x / (1 + |g' x|)) x * g x = 0 := hx
  rw [indicator_of_mem hxE, ex, div_mul_eq_mul_div, div_eq_zero_iff] at hx'
  rw [ex]
  rcases hx' with h | h
  · exact mul_self_eq_zero.1 h
  · exact absurd h (by positivity)

/-- Orthogonal increments and bounded second moments: a limit in `L²`. -/
theorem mart_lim [IsProbabilityMeasure Q] {d : ℕ → Ξ → ℝ} {C : ℝ} (hm : ∀ n, MemLp (d n) 2 Q) (hb : ∀ n, ∫ x, d n x ^ 2 ∂Q ≤ C)
    (ho : ∀ m n, m ≤ n → ∫ x, d m x * d n x ∂Q = ∫ x, d m x ^ 2 ∂Q) :
    ∃ G : Ξ → ℝ, MemLp G 2 Q ∧ (∀ (X : Ξ → ℝ) (_ : MemLp X 2 Q), Tendsto (fun n => ∫ x, X x * d n x ∂Q) atTop (𝓝 (∫ x, X x * G x ∂Q))) ∧
      (G =ᵐ[Q] 0 → ∀ m, ∀ᵐ x ∂Q, d m x = 0) := by
  let D : ℕ → Lp ℝ 2 Q := fun n => (hm n).toLp (d n)
  have hin : ∀ m n, m ≤ n → inner ℝ (D m) (D n) = ‖D m‖ ^ 2 := fun m n h => by
    rw [← real_inner_self_eq_norm_sq, inn, inn, ho m n h]
    exact integral_congr_ae (.of_forall fun x => sq _)
  have hns : ∀ n, ‖D n‖ ^ 2 = ∫ x, d n x ^ 2 ∂Q := fun n => by
    rw [← real_inner_self_eq_norm_sq, inn]
    exact integral_congr_ae (.of_forall fun x => (sq _).symm)
  have hdiff : ∀ m n, m ≤ n → ‖D n - D m‖ ^ 2 = ‖D n‖ ^ 2 - ‖D m‖ ^ 2 := fun m n h => by
    rw [norm_sub_sq_real, real_inner_comm, hin m n h]; ring
  have hmono : Monotone fun n => ‖D n‖ ^ 2 := fun m n h => by
    have := hdiff m n h
    have h2 := sq_nonneg ‖D n - D m‖
    show ‖D m‖ ^ 2 ≤ ‖D n‖ ^ 2
    linarith
  have hbd : BddAbove (range fun n => ‖D n‖ ^ 2) := ⟨C, by rintro _ ⟨n, rfl⟩; exact (hns n).trans_le (hb n)⟩
  have hcau : CauchySeq D := by
    have h1 := (tendsto_atTop_ciSup hmono hbd).cauchySeq
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h1 (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    rw [Real.dist_eq, ← hdiff N n hn, abs_of_nonneg (sq_nonneg _)] at h2
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  have hGm : MemLp (G : Ξ → ℝ) 2 Q := Lp.memLp G
  have hlim : ∀ (X : Ξ → ℝ) (hX : MemLp X 2 Q), Tendsto (fun n => ∫ x, X x * d n x ∂Q) atTop (𝓝 (∫ x, X x * G x ∂Q)) := fun X hX => by
    have h1 : Tendsto (fun n => inner ℝ (hX.toLp X) (D n)) atTop (𝓝 (inner ℝ (hX.toLp X) G)) := tendsto_const_nhds.inner hG
    have h2 : inner ℝ (hX.toLp X) G = ∫ x, X x * G x ∂Q := by
      conv_lhs => rw [← Lp.toLp_coeFn G hGm]
      exact inn hX hGm
    rw [h2] at h1
    exact h1.congr fun n => inn hX (hm n)
  refine ⟨G, hGm, hlim, fun hg0 m => ?_⟩
  have hG0 : G = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hg0
  have h1 : Tendsto (fun n => ‖D n‖ ^ 2) atTop (𝓝 0) := by
    have := (hG.norm).pow 2
    rwa [hG0, norm_zero, zero_pow two_ne_zero] at this
  have h2 : ‖D m‖ ^ 2 ≤ 0 := ge_of_tendsto h1 ((eventually_ge_atTop m).mono fun n hn => hmono hn)
  have h3 : ∫ x, d m x ^ 2 ∂Q = 0 := le_antisymm ((hns m).symm.trans_le h2) (integral_nonneg fun x => sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hm m).integrable_sq).1 h3] with x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 hx

omit [MeasurableSpace Ξ] in
theorem ind_le {E : Set Ξ} {X : Ξ → ℝ} (hX : ∀ x, |X x| ≤ 1) (x : Ξ) : |E.indicator X x| ≤ 1 := by
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]; exact hX x
  · rw [indicator_of_notMem hx]; simp

theorem bd_mem [IsProbabilityMeasure Q] {X : Ξ → ℝ} (hX : Measurable X) (hb : ∀ x, |X x| ≤ 1) : MemLp X 2 Q :=
  MemLp.of_bound hX.aestronglyMeasurable 1 (.of_forall hb)

/-- On an event where `d` is at last equal to functions with weak limit `0`, its limit is `0`. -/
theorem side_zero [IsProbabilityMeasure Q] {d : ℕ → Ξ → ℝ} {G : Ξ → ℝ} {C : ℝ} (hm : ∀ n, MemLp (d n) 2 Q) (hb : ∀ n, ∫ x, d n x ^ 2 ∂Q ≤ 2 * C)
    (hGm : MemLp G 2 Q) (hlim : ∀ (X : Ξ → ℝ) (_ : MemLp X 2 Q), Tendsto (fun n => ∫ x, X x * d n x ∂Q) atTop (𝓝 (∫ x, X x * G x ∂Q)))
    {E : Set Ξ} (hE : MeasurableSet E) {K : ℕ → Ξ → ℝ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hK : ∀ n, MemLp (K n) 2 Q ∧ ∫ x, K n x ^ 2 ∂Q ≤ C)
    (hw : ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K n x ∂Q) atTop (𝓝 0))
    (hev : ∀ᵐ x ∂Q, x ∈ E → ∀ᶠ m in atTop, d (φ m) x = K (φ m) x) : ∀ᵐ x ∂Q, x ∈ E → G x = 0 := by
  refine lim_zero hGm hE fun X hX hXb => ?_
  have a1 := (hlim _ (bd_mem (hX.indicator hE) (ind_le hXb))).comp hφ
  refine tendsto_nhds_unique a1 ?_
  have a2 := (hw _ (hX.indicator hE) (ind_le hXb)).comp hφ
  have hf : ∀ m, MemLp (fun x => E.indicator X x * (d (φ m) x - K (φ m) x)) 2 Q := fun m =>
    bmul (hX.indicator hE) (ind_le hXb) ((hm _).sub (hK _).1)
  have a3 := van (C := 6 * C) hf (fun m => ?_) ?_
  · have a4 : Tendsto (fun m => ∫ x, E.indicator X x * (d (φ m) x - K (φ m) x) ∂Q) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => norm_integral_le_integral_norm _) a3
    have a5 := a2.add a4
    rw [add_zero] at a5
    refine a5.congr fun m => ?_
    show ∫ x, E.indicator X x * K (φ m) x ∂Q + ∫ x, E.indicator X x * (d (φ m) x - K (φ m) x) ∂Q = ∫ x, E.indicator X x * d (φ m) x ∂Q
    rw [← integral_add ((bmul (hX.indicator hE) (ind_le hXb) (hK _).1).integrable (by norm_num)) ((hf m).integrable (by norm_num))]
    exact integral_congr_ae (.of_forall fun x => by ring)
  · have b1 : ∀ x, (E.indicator X x * (d (φ m) x - K (φ m) x)) ^ 2 ≤ 2 * d (φ m) x ^ 2 + 2 * K (φ m) x ^ 2 := fun x => by
      have c1 : (E.indicator X x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (ind_le hXb x)
      rw [mul_pow]
      have c2 : (d (φ m) x - K (φ m) x) ^ 2 ≤ 2 * d (φ m) x ^ 2 + 2 * K (φ m) x ^ 2 := by nlinarith [sq_nonneg (d (φ m) x + K (φ m) x)]
      exact (mul_le_of_le_one_left (sq_nonneg _) c1).trans c2
    refine (integral_mono (hf m).integrable_sq (((hm _).integrable_sq.const_mul 2).add ((hK _).1.integrable_sq.const_mul 2)) b1).trans ?_
    refine (integral_add ((hm _).integrable_sq.const_mul 2) ((hK _).1.integrable_sq.const_mul 2)).trans_le ?_
    rw [integral_const_mul, integral_const_mul]
    linarith [hb (φ m), (hK (φ m)).2]
  · filter_upwards [hev] with x hx
    by_cases hxE : x ∈ E
    · exact (hx hxE).mono fun m e => by rw [e, sub_self, mul_zero]
    · exact .of_forall fun m => by rw [indicator_of_notMem hxE, zero_mul]

/-- **A martingale bounded in `L²` with weak limits `0`.** -/
theorem mart_zero [IsProbabilityMeasure Q] {d K₁ K₂ : ℕ → Ξ → ℝ} {C : ℝ} {C₁ C₂ : Set Ξ} (hd : ∀ n, AEStronglyMeasurable (d n) Q)
    (hK₁ : ∀ n, MemLp (K₁ n) 2 Q ∧ ∫ x, K₁ n x ^ 2 ∂Q ≤ C) (hK₂ : ∀ n, MemLp (K₂ n) 2 Q ∧ ∫ x, K₂ n x ^ 2 ∂Q ≤ C)
    (w₁ : ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K₁ n x ∂Q) atTop (𝓝 0))
    (w₂ : ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K₂ n x ∂Q) atTop (𝓝 0))
    (hor : ∀ᵐ x ∂Q, ∀ n, d n x = K₁ n x ∨ d n x = K₂ n x ∨ d n x = 0) (m₁ : MeasurableSet C₁) (m₂ : MeasurableSet C₂)
    (h₁ : ∀ᵐ x ∂Q, x ∈ C₁ → ∀ᶠ m in atTop, d (2 * m) x = K₁ (2 * m) x)
    (h₂ : ∀ᵐ x ∂Q, x ∈ C₂ → ∀ᶠ m in atTop, d (2 * m + 1) x = K₂ (2 * m + 1) x)
    (hc : ∀ᵐ x ∂Q, x ∈ C₁ ∨ x ∈ C₂ ∨ ∀ n, d n x = 0) (ho : ∀ m n, m ≤ n → ∫ x, d m x * d n x ∂Q = ∫ x, d m x ^ 2 ∂Q) :
    ∀ m, ∀ᵐ x ∂Q, d m x = 0 := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hK₁ 0).2
  have hsq : ∀ᵐ x ∂Q, ∀ n, d n x ^ 2 ≤ K₁ n x ^ 2 + K₂ n x ^ 2 := hor.mono fun x h n => by
    rcases h n with e | e | e <;> rw [e] <;> nlinarith [sq_nonneg (K₁ n x), sq_nonneg (K₂ n x)]
  have hm : ∀ n, MemLp (d n) 2 Q := fun n => by
    refine ((hK₁ n).1.norm.add (hK₂ n).1.norm).of_le (hd n) (hor.mono fun x h => ?_)
    show ‖d n x‖ ≤ ‖‖K₁ n x‖ + ‖K₂ n x‖‖
    refine le_trans ?_ (le_abs_self _)
    rcases h n with e | e | e <;> rw [e]
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hb : ∀ n, ∫ x, d n x ^ 2 ∂Q ≤ 2 * C := fun n => by
    refine (integral_mono_ae (hm n).integrable_sq ((hK₁ n).1.integrable_sq.add (hK₂ n).1.integrable_sq) (hsq.mono fun x h => h n)).trans ?_
    refine (integral_add (hK₁ n).1.integrable_sq (hK₂ n).1.integrable_sq).trans_le ?_
    linarith [(hK₁ n).2, (hK₂ n).2]
  obtain ⟨G, hGm, hlim, hfin⟩ := mart_lim hm hb ho
  have z₁ := side_zero hm hb hGm hlim m₁ (φ := fun m => 2 * m) (tendsto_id.const_mul_atTop' two_pos) hK₁ w₁ h₁
  have z₂ := side_zero hm hb hGm hlim m₂ (φ := fun m => 2 * m + 1) (tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m + 1)) tendsto_id) hK₂ w₂ h₂
  have z₃ : ∀ᵐ x ∂Q, x ∈ (C₁ ∪ C₂)ᶜ → G x = 0 := by
    refine lim_zero hGm (m₁.union m₂).compl fun X hX hXb => ?_
    refine tendsto_nhds_unique (hlim _ (bd_mem (hX.indicator (m₁.union m₂).compl) (ind_le hXb))) (tendsto_const_nhds.congr fun n => ?_)
    refine (integral_eq_zero_of_ae (hc.mono fun x h => ?_)).symm
    show (C₁ ∪ C₂)ᶜ.indicator X x * d n x = 0
    by_cases hx : x ∈ (C₁ ∪ C₂)ᶜ
    · rcases h with h | h | h
      · exact absurd (Or.inl h) hx
      · exact absurd (Or.inr h) hx
      · rw [h n, mul_zero]
    · rw [indicator_of_notMem hx, zero_mul]
  refine hfin ?_
  filter_upwards [z₁, z₂, z₃] with x a b c
  by_cases h1 : x ∈ C₁
  · exact a h1
  by_cases h2 : x ∈ C₂
  · exact b h2
  · exact c fun h => h.elim h1 h2

end IGBlueprint.Lib.N78_Mse
