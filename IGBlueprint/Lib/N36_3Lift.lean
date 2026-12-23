import Mathlib

/-!
Elementary facts for the change of target of a radial Loewner chain: the monotone lift of a disk
automorphism on the circle, lifts of differentiable circle functions, the derivative of a solution
of `h (σ x) = k x`, and absolute continuity of a function dominated by absolutely continuous ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N36_3

/-- The lift of `e^{iθ} ↦ (e^{iθ} - a) / (1 - conj a e^{iθ})`. -/
def circleLift (a : ℂ) (θ : ℝ) : ℝ := θ + 2 * arg (1 - a * exp (-(θ * I)))

theorem circleLift_re {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) : 0 < (1 - a * exp (-(θ * I))).re := by
  have h1 : ‖a * exp (-(θ * I))‖ < 1 := by
    rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]; exact ha
  have h2 := (re_le_norm (a * exp (-(θ * I)))).trans_lt h1
  rw [sub_re, one_re]; linarith

theorem circleLift_hasDerivAt {a : ℝ → ℂ} {a' : ℂ} {θ : ℝ → ℝ} {θ' x : ℝ} {s : Set ℝ}
    (ha : HasDerivWithinAt a a' s x) (hθ : HasDerivWithinAt θ θ' s x) (h1 : ‖a x‖ < 1) :
    HasDerivWithinAt (fun y => circleLift (a y) (θ y))
      (θ' + 2 * ((-(a' * exp (-(θ x * I)) + a x * (exp (-(θ x * I)) * (-(θ' * I))))) /
        (1 - a x * exp (-(θ x * I)))).im) s x := by
  have he : HasDerivWithinAt (fun y => exp (-((θ y : ℂ) * I)))
      (exp (-(θ x * I)) * (-(θ' * I))) s x :=
    ((hθ.ofReal_comp.mul_const I).neg).cexp
  have hf := (ha.mul he).const_sub 1
  have hslit : 1 - a x * exp (-(θ x * I)) ∈ slitPlane := Or.inl (circleLift_re h1 _)
  have hlog := hf.clog_real hslit
  have him := imCLM.hasFDerivAt.comp_hasDerivWithinAt x hlog
  refine hθ.add (HasDerivWithinAt.const_mul 2 (him.congr (fun y _ => ?_) ?_))
  · simp [log_im]
  · simp [log_im]

theorem circleLift_strictMono {a : ℂ} (ha : ‖a‖ < 1) : StrictMono (circleLift a) := by
  have hd : ∀ θ : ℝ, HasDerivAt (circleLift a)
      ((1 - normSq a) / normSq (1 - a * exp (-(θ * I)))) θ := by
    intro θ
    have h := circleLift_hasDerivAt (a := fun _ => a) (a' := 0) (θ := id) (θ' := 1) (x := θ)
      (s := univ) (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_id _ _) ha
    rw [hasDerivWithinAt_univ] at h
    refine h.congr_deriv ?_
    have hne : 1 - a * exp (-(θ * I)) ≠ 0 := fun h0 => by
      have := circleLift_re ha θ; rw [h0] at this; simp at this
    have hn : normSq (1 - a * exp (-(θ * I))) ≠ 0 := fun h0 => hne (normSq_eq_zero.1 h0)
    have hunit : normSq (exp (-(θ * I))) = 1 := by
      rw [normSq_eq_norm_sq, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_pow]
    set b := a * exp (-(θ * I)) with hb
    have hab : normSq a = normSq b := by rw [hb, normSq_mul, hunit, mul_one]
    have e : -(0 * exp (-(θ * I)) + a * (exp (-(θ * I)) * (-((1 : ℝ) * I)))) = b * I := by
      rw [hb]; push_cast; ring
    simp only [id_eq]
    rw [e, hab, ← hb]
    clear_value b
    have hN : normSq (1 - b) = (1 - b.re) * (1 - b.re) + b.im * b.im := by
      rw [normSq_apply]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; ring
    rw [eq_div_iff hn, div_im]
    simp only [mul_I_re, mul_I_im, sub_re, one_re, sub_im, one_im, zero_sub]
    rw [div_sub_div_same, add_mul, mul_assoc, div_mul_cancel₀ _ hn, hN, normSq_apply b]
    ring
  refine strictMono_of_deriv_pos fun θ => ?_
  rw [(hd θ).deriv]
  have h1 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  refine div_pos (by linarith) (normSq_pos.2 fun h0 => ?_)
  have := circleLift_re ha θ; rw [h0] at this; simp at this

theorem circleLift_add_two_pi (a : ℂ) (θ : ℝ) :
    circleLift a (θ + 2 * π) = circleLift a θ + 2 * π := by
  have h : exp (-(((θ + 2 * π : ℝ) : ℂ) * I)) = exp (-(θ * I)) := by
    have e : -(((θ + 2 * π : ℝ) : ℂ) * I) = -(θ * I) - 2 * π * I := by push_cast; ring
    rw [e]
    exact exp_periodic.sub_eq _
  unfold circleLift
  rw [h]; ring

theorem exp_circleLift {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    exp (circleLift a θ * I) =
      (exp (θ * I) - a) / (1 - (starRingEnd ℂ) a * exp (θ * I)) := by
  set b := 1 - a * exp (-(θ * I)) with hb
  have hb0 : b ≠ 0 := fun h0 => by
    have := circleLift_re ha θ; rw [← hb, h0] at this; simp at this
  have hconj : (starRingEnd ℂ) b = 1 - (starRingEnd ℂ) a * exp (θ * I) := by
    rw [hb, map_sub, map_one, map_mul, ← exp_conj]
    congr 3
    rw [map_neg, map_mul, conj_ofReal, conj_I]; ring
  have hsq : exp (2 * (arg b : ℂ) * I) = b / (starRingEnd ℂ) b := by
    have h1 := norm_mul_exp_arg_mul_I b
    have h2 : (starRingEnd ℂ) b = ‖b‖ * exp (-((arg b : ℂ) * I)) := by
      conv_lhs => rw [← h1]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    have hn : (‖b‖ : ℂ) ≠ 0 := by simpa using hb0
    have h3 : (starRingEnd ℂ) b ≠ 0 := (map_ne_zero _).2 hb0
    rw [eq_div_iff h3, h2]
    conv_rhs => rw [← h1]
    rw [mul_left_comm, ← exp_add]
    congr 2; ring
  have e : (circleLift a θ : ℂ) * I = θ * I + 2 * (arg b : ℂ) * I := by
    unfold circleLift; rw [← hb]; push_cast; ring
  rw [e, exp_add, hsq, hconj, mul_div_assoc']
  congr 1
  rw [hb, mul_sub, mul_one, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem circleLift_dist_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : r < 1) (θ φ : ℝ) :
    |circleLift a θ - circleLift b φ| ≤ |θ - φ| + 2 / (1 - r) * (‖a - b‖ + r * |θ - φ|) := by
  set S : Set ℂ := {z | 1 - r ≤ z.re} with hS
  have hr1 : 0 < 1 - r := by linarith
  have hmem : ∀ (c : ℂ) (ψ : ℝ), ‖c‖ ≤ r → 1 - c * exp (-(ψ * I)) ∈ S := by
    intro c ψ hc
    have h1 : ‖c * exp (-(ψ * I))‖ ≤ r := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]; exact hc
    have h2 := (re_le_norm (c * exp (-(ψ * I)))).trans h1
    simp only [hS, mem_setOf_eq, sub_re, one_re]; linarith
  have hslit : ∀ z ∈ S, z ∈ slitPlane := fun z hz => Or.inl (hr1.trans_le hz)
  have hlip : ∀ z ∈ S, ∀ w ∈ S, ‖log w - log z‖ ≤ 1 / (1 - r) * ‖w - z‖ := by
    intro z hz w hw
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := S)
      (fun x hx => differentiableAt_log (hslit x hx)) (fun x hx => ?_)
      (convex_halfSpace_re_ge _) hz hw
    rw [(hasDerivAt_log (hslit x hx)).deriv, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hr1 (le_trans hx (re_le_norm x))
  have hexp : ‖exp (-(θ * I)) - exp (-(φ * I))‖ ≤ |θ - φ| := by
    have e : exp (-(θ * I)) - exp (-(φ * I)) =
        exp (-(φ * I)) * (exp (I * ((φ - θ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; push_cast; ring
    rw [e, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul, abs_sub_comm,
      ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h1 := hlip _ (hmem b φ hb) _ (hmem a θ ha)
  have h2 : ‖(1 - a * exp (-(θ * I))) - (1 - b * exp (-(φ * I)))‖ ≤ ‖a - b‖ + r * |θ - φ| := by
    have e : (1 - a * exp (-(θ * I))) - (1 - b * exp (-(φ * I))) =
        -((a - b) * exp (-(θ * I)) + b * (exp (-(θ * I)) - exp (-(φ * I)))) := by ring
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one, ofReal_neg,
      neg_mul]
    exact add_le_add le_rfl (mul_le_mul hb hexp (norm_nonneg _) ((norm_nonneg _).trans hb))
  have h3 : |arg (1 - a * exp (-(θ * I))) - arg (1 - b * exp (-(φ * I)))| ≤
      1 / (1 - r) * (‖a - b‖ + r * |θ - φ|) := by
    rw [← log_im, ← log_im, ← sub_im]
    exact (abs_im_le_norm _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have e : circleLift a θ - circleLift b φ = (θ - φ) +
      2 * (arg (1 - a * exp (-(θ * I))) - arg (1 - b * exp (-(φ * I)))) := by
    unfold circleLift; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_two, div_eq_mul_one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 two_pos.le

/-- A continuous lift of a differentiable circle function is differentiable. -/
theorem hasDerivWithinAt_of_exp_lift {L : ℝ → ℝ} {P : ℝ → ℂ} {P' : ℂ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hL : ContinuousWithinAt L s x) (he : ∀ y ∈ s, exp (L y * I) = P y)
    (hP : HasDerivWithinAt P P' s x) : HasDerivWithinAt L (P' / P x).im s x := by
  have hPx : P x ≠ 0 := by rw [← he x hx]; exact exp_ne_zero _
  have hq : HasDerivWithinAt (fun y => P y / P x) (P' / P x) s x := hP.div_const _
  have h1 : P x / P x = 1 := div_self hPx
  have hlog := hq.clog_real (h1 ▸ one_mem_slitPlane)
  rw [h1, div_one] at hlog
  have him := imCLM.hasFDerivAt.comp_hasDerivWithinAt x hlog
  have hev : ∀ᶠ y in 𝓝[s] x, L y = L x + (log (P y / P x)).im := by
    have hc : Tendsto (fun y => L y - L x) (𝓝[s] x) (𝓝 0) := by
      have := hL.tendsto.sub_const (L x); rwa [sub_self] at this
    filter_upwards [hc.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos),
      self_mem_nhdsWithin] with y hy hys
    have e : P y / P x = exp (((L y - L x : ℝ) : ℂ) * I) := by
      rw [← he y hys, ← he x hx, ← exp_sub]; congr 1; push_cast; ring
    have him' : (((L y - L x : ℝ) : ℂ) * I).im = L y - L x := by simp
    rw [e, log_exp (by rw [him']; exact hy.1) (by rw [him']; exact hy.2.le), him']
    ring
  refine (him.const_add (L x)).congr_of_eventuallyEq ?_ ?_
  · exact hev
  · simp [h1]

/-- The derivative of a continuous solution of `h (σ x) = k x`, for `h` injective with nonzero
derivative. -/
theorem hasDerivWithinAt_of_comp_eq {h k σ : ℝ → ℝ} {h' k' x : ℝ} {A B : Set ℝ}
    (hσ : ContinuousWithinAt σ A x) (hmap : MapsTo σ A B) (hinj : InjOn h B)
    (hh : HasDerivWithinAt h h' B (σ x)) (hh' : h' ≠ 0) (he : ∀ y ∈ A, h (σ y) = k y)
    (hx : x ∈ A) (hk : HasDerivWithinAt k k' A x) : HasDerivWithinAt σ (k' / h') A x := by
  classical
  rw [hasDerivWithinAt_iff_tendsto_slope] at hh hk ⊢
  set Q : ℝ → ℝ := fun y => if σ y = σ x then h' else slope h (σ x) (σ y) with hQ
  have hQt : Tendsto Q (𝓝[A \ {x}] x) (𝓝 h') := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    have h1 := hh.eventually_mem hU
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : ∀ᶠ y in 𝓝[A \ {x}] x, σ y ∈ B \ {σ x} → slope h (σ x) (σ y) ∈ U :=
      (hσ.tendsto.mono_left (nhdsWithin_mono _ diff_subset)).eventually h1
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hyA
    by_cases hc : σ y = σ x
    · simp only [hQ, if_pos hc]; exact mem_of_mem_nhds hU
    · simp only [hQ, if_neg hc]; exact hy ⟨hmap hyA.1, hc⟩
  refine (hk.div hQt hh').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hy.2
  by_cases hc : σ y = σ x
  · have hk0 : k y = k x := by rw [← he y hy.1, ← he x hx, hc]
    simp [slope_def_field, hk0, hc]
  · have hne : h (σ y) - h (σ x) ≠ 0 := sub_ne_zero.2 fun hh0 =>
      hc (hinj (hmap hy.1) (hmap hx) hh0)
    have hc' : σ y - σ x ≠ 0 := sub_ne_zero.2 hc
    simp only [hQ, if_neg hc, Pi.div_apply, slope_def_field, ← he y hy.1, ← he x hx]
    field_simp

/-- A function whose increments are dominated by those of absolutely continuous functions. -/
theorem absolutelyContinuousOnInterval_of_dist_le {D f g j : ℝ → ℝ} {a b C : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b)
    (hj : AbsolutelyContinuousOnInterval j a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (D x) (D y) ≤ C * (dist (f x) (f y) + dist (g x) (g y) + dist (j x) (j y))) :
    AbsolutelyContinuousOnInterval D a b := by
  unfold AbsolutelyContinuousOnInterval at *
  have ht := ((hf.add hg).add hj).const_mul C
  rw [add_zero, add_zero, mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ ht
  have hmem : ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hmem] with E hE
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact h _ (hE.1 i hi).1 _ (hE.1 i hi).2

end IGBlueprint.Lib.N36_3
