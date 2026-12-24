import IGBlueprint.Lib.N78_MvrWal

/-!
# Node 78.1, `PoleFarStep`: continuous arguments on two parameters

`exists_lift`: a function without zeros on a set between a convex open set and its closure has a continuous argument. `far_arg`: the argument of `P - p` for
`p` smaller than `P`. `two_paths`: two paths with the same ends, seen from the points of a connected set which reaches far, turn by the same angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N78_Mvr (key_int)

theorem argOf_exp (w : ℂ) : ArgOf w.im (cexp w) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- **A continuous argument**, also on a part of the boundary. -/
theorem exists_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O S : Set E} (hO : Convex ℝ O) (ho : IsOpen O) (hne : O.Nonempty)
    (h1 : O ⊆ S) (h2 : S ⊆ closure O) {g : E → ℂ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) :
    ∃ a : E → ℝ, ContinuousOn a S ∧ ∀ x ∈ S, ArgOf (a x) (g x) := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex hO ho hne (hg.mono h1) fun x hx => h0 x (h1 hx)
  obtain ⟨m, hm, hme, -⟩ := N29_5Fin.extend_log h1 h2 hg h0 hℓ he (by
    intro b _ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ball b ε, ball_mem_nhds b hε, hεU, ((convex_ball b ε).inter hO).isPreconnected⟩)
  exact ⟨fun x => (m x).im, Complex.continuous_im.comp_continuousOn hm, fun x hx => hme x hx ▸ argOf_exp _⟩

theorem one_sub_re {p P : ℂ} (h : ‖p‖ < ‖P‖) : 0 < (1 - p / P).re := by
  have hP : 0 < ‖P‖ := (norm_nonneg p).trans_lt h
  have h1 : ‖p / P‖ < 1 := by rw [norm_div]; exact (div_lt_one hP).2 h
  have h2 := (Complex.re_le_norm (p / P)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]; linarith

/-- **The argument of `P - p` for small `p`.** -/
theorem far_arg {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {P : ℂ} {p : X → ℂ} (hp : ContinuousOn p S) (hP : ∀ x ∈ S, ‖p x‖ < ‖P‖)
    {a : X → ℝ} (ha : ContinuousOn a S) (h : ∀ x ∈ S, ArgOf (a x) (P - p x)) :
    ∃ i : ℤ, ∀ x ∈ S, a x = P.arg + (1 - p x / P).arg + i * (2 * π) := by
  refine arg_const hS (y := fun x => P.arg + (1 - p x / P).arg) ha (continuousOn_const.add fun x hx => ?_) h fun x hx => ?_
  · exact ContinuousAt.comp_continuousWithinAt (f := fun x => 1 - p x / P) (Complex.continuousAt_arg (Or.inl (one_sub_re (hP x hx))))
      (continuousWithinAt_const.sub ((hp x hx).div_const _))
  · have h0 : P ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hP x hx))
    have h1 : (1 - p x / P) ≠ 0 := fun h => by have := one_sub_re (hP x hx); rw [h] at this; simp at this
    have h2 := N29_1.argOf_product (argOf_principal h0) (argOf_principal h1)
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ h0] at h2

theorem arg_small {p P : ℂ} (h : ‖p‖ < ‖P‖) : |(1 - p / P).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (one_sub_re h))

/-- **Two paths with the same ends turn by the same angle**, seen from any point `F y` of a connected family without zeros which reaches far. -/
theorem two_paths {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S) {F : Y → ℂ} (hF : ∀ R : ℝ, ∃ y ∈ S, R < ‖F y‖)
    {I J : Set ℝ} (hI : IsPreconnected I) (hJ : IsPreconnected J) {p r : ℝ → ℂ} (hp : ContinuousOn p I) (hr : ContinuousOn r J) {R : ℝ}
    (bp : ∀ t ∈ I, ‖p t‖ ≤ R) (br : ∀ t ∈ J, ‖r t‖ ≤ R) {a b : ℝ × Y → ℝ} (ha : ContinuousOn a (I ×ˢ S)) (hb : ContinuousOn b (J ×ˢ S))
    (ha' : ∀ x ∈ I ×ˢ S, ArgOf (a x) (p x.1 - F x.2)) (hb' : ∀ x ∈ J ×ˢ S, ArgOf (b x) (r x.1 - F x.2)) {t₀ t₁ s₀ s₁ : ℝ} (h0 : t₀ ∈ I) (h1 : t₁ ∈ I)
    (k0 : s₀ ∈ J) (k1 : s₁ ∈ J) (e0 : p t₀ = r s₀) (e1 : p t₁ = r s₁) : ∀ y ∈ S, a (t₁, y) - a (t₀, y) = b (s₁, y) - b (s₀, y) := by
  have slice : ∀ {K : Set ℝ} {c : ℝ × Y → ℝ}, ContinuousOn c (K ×ˢ S) → ∀ t ∈ K, ContinuousOn (fun y => c (t, y)) S := fun hc t ht =>
    hc.comp (f := fun y => (t, y)) (by fun_prop) fun y hy => ⟨ht, hy⟩
  obtain ⟨i, hi⟩ := arg_const hS (slice ha _ h1) (slice hb _ k1) (z := fun y => p t₁ - F y) (fun y hy => ha' _ ⟨h1, hy⟩)
    fun y hy => by rw [e1]; exact hb' _ ⟨k1, hy⟩
  obtain ⟨j, hj⟩ := arg_const hS (slice ha _ h0) (slice hb _ k0) (z := fun y => p t₀ - F y) (fun y hy => ha' _ ⟨h0, hy⟩)
    fun y hy => by rw [e0]; exact hb' _ ⟨k0, hy⟩
  obtain ⟨y, hy, hR⟩ := hF R
  -- far away
  have far : ∀ {K : Set ℝ} (_ : IsPreconnected K) {c : ℝ × Y → ℝ} {v : ℝ → ℂ}, ContinuousOn v K → (∀ t ∈ K, ‖v t‖ ≤ R) → ContinuousOn c (K ×ˢ S) →
      (∀ x ∈ K ×ˢ S, ArgOf (c x) (v x.1 - F x.2)) → ∀ s ∈ K, ∀ t ∈ K, c (t, y) - c (s, y) = (1 - v t / F y).arg - (1 - v s / F y).arg := by
    intro K hK c v hv hvR hc hcv s hs t ht
    obtain ⟨n, hn⟩ := far_arg hK (P := -F y) (p := fun t => -v t) hv.neg (fun t ht => by rw [norm_neg, norm_neg]; exact (hvR t ht).trans_lt hR)
      (a := fun t => c (t, y)) (hc.comp (f := fun t => (t, y)) (by fun_prop) fun t ht => ⟨ht, hy⟩) fun t ht => by
        rw [neg_sub_neg, ← neg_sub, ← neg_sub, neg_neg]; exact hcv (t, y) ⟨ht, hy⟩
    have e : ∀ t, -v t / -F y = v t / F y := fun t => neg_div_neg_eq _ _
    rw [hn s hs, hn t ht, e, e]; ring
  have f1 := far hI hp bp ha ha' _ h0 _ h1
  have f2 := far hJ hr br hb hb' _ k0 _ k1
  rw [e0, e1] at f1
  have hi : ∀ y ∈ S, a (t₁, y) = b (s₁, y) + i * (2 * π) := hi
  have hj : ∀ y ∈ S, a (t₀, y) = b (s₀, y) + j * (2 * π) := hj
  have hij : i = j := key_int (by have := hi y hy; have := hj y hy; linarith)
  subst hij
  intro y' hy'
  have := hi y' hy'
  have := hj y' hy'
  linarith

end IGBlueprint.Lib.N78_Mzo
