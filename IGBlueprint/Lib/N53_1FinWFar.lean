import IGBlueprint.Lib.N53_1FinWSid

/-!
# Node 53.1, landing of the arms: far values of the argument on one side

`Gd`: a point from which the vertical ray in the direction of the side `e` stays on this side of `f`. All such points are joined, so
there the argument `Λ` is the explicit branch `Qe` (`Sl.good`). `Sl.far`: the values along a line on this side, far left and far right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair logSecants_spec connected_turn_constant)
open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_arg argOf_mul)

variable {f g : ℝ → ℂ} {s : ℝ} {e : Side} {Λ : ℂ → ℝ}

/-- The branch of the argument of `v` which is cut on the side opposite to `e`. -/
def Qe (e : Side) (v : ℂ) : ℝ := ((e.sign : ℂ) * (-Complex.I) * v).arg + e.sign * (π / 2)

theorem qe_re (e : Side) (v : ℂ) : ((e.sign : ℂ) * (-Complex.I) * v).re = e.sign * v.im := by
  rcases sign_cases e with h | h <;> rw [h] <;> simp

theorem qe_im (e : Side) (v : ℂ) : ((e.sign : ℂ) * (-Complex.I) * v).im = -(e.sign * v.re) := by
  rcases sign_cases e with h | h <;> rw [h] <;> simp

theorem qe_arg (e : Side) {v : ℂ} (hv : v ≠ 0) : ArgOf (Qe e v) v := by
  have h0 : (e.sign : ℂ) * (-Complex.I) ≠ 0 := by
    rcases sign_cases e with h | h <;> rw [h] <;> simp
  have h1 := argOf_arg (mul_ne_zero h0 hv)
  have h2 : ArgOf (e.sign * (π / 2)) ((e.sign : ℂ) * Complex.I) := by
    refine ⟨by rcases sign_cases e with h | h <;> rw [h] <;> simp, ?_⟩
    unfold cis
    rcases sign_cases e with h | h <;> rw [h]
    · simp only [Complex.ofReal_one, one_mul, Complex.norm_I]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, norm_neg, Complex.norm_I]
      rw [Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_mul_I, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two]; simp
  have h3 := argOf_mul h1 h2
  have h4 : (e.sign : ℂ) * (-Complex.I) * v * ((e.sign : ℂ) * Complex.I) = v := by
    have : (e.sign : ℂ) * e.sign = 1 := by rcases sign_cases e with h | h <;> rw [h] <;> simp
    linear_combination (-(Complex.I * Complex.I) * v) * this + (-v) * Complex.I_mul_I
  rwa [h4] at h3

theorem qe_cont (e : Side) {v : ℂ} (h : 0 < e.sign * v.im ∨ v.re ≠ 0) : ContinuousAt (Qe e) v := by
  refine ContinuousAt.add ?_ continuousAt_const
  refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
  rcases h with h | h
  · exact Or.inl (by rw [qe_re]; exact h)
  · refine Or.inr ?_
    rw [qe_im]
    rcases sign_cases e with h1 | h1 <;> rw [h1] <;> simpa using h

theorem two_turns {x y : ℝ} {v : ℂ} (hx : ArgOf x v) (hy : ArgOf y v) (h : |x - y| < fullTurn) : x = y := by
  obtain ⟨j, hj⟩ := argOf_diff hx hy
  have h0 : 0 < fullTurn := by unfold fullTurn; positivity
  rw [hj, abs_mul, abs_of_pos h0] at h
  have h1 : |(j : ℝ)| < 1 := by
    by_contra h2
    nlinarith [not_lt.1 h2]
  have h2 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h2] at hj; simp at hj; linarith

/-- To the right of the base point of the secant the branch is the principal one. -/
theorem qe_right (e : Side) {v : ℂ} (hv : 0 < v.re) : Qe e v = v.arg := by
  have h0 : v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  refine two_turns (qe_arg e h0) (argOf_arg h0) ?_
  have h1 := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv))
  have hπ := Real.pi_pos
  have h2 := Complex.neg_pi_lt_arg ((e.sign : ℂ) * (-Complex.I) * v)
  have h3 := Complex.arg_le_pi ((e.sign : ℂ) * (-Complex.I) * v)
  rw [abs_lt] at h1 ⊢
  unfold Qe fullTurn
  rcases sign_cases e with h | h <;> rw [h] at h2 h3 ⊢ <;> constructor <;> linarith

theorem qe_left (e : Side) {v : ℂ} (hv : v.re < 0) : Qe e v = (-v).arg + e.sign * π := by
  have hv' : 0 < (-v).re := by simpa using hv
  have h0 : v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have h9 : ArgOf (e.sign * π) (-1 : ℂ) := by
    refine ⟨by simp, ?_⟩
    unfold cis
    rcases sign_cases e with h | h <;> rw [h]
    · simp
    · simp [Complex.exp_neg]
  have h8 := argOf_mul (argOf_arg (neg_ne_zero.2 h0)) h9
  rw [show -v * -1 = v by ring] at h8
  refine two_turns (qe_arg e h0) h8 ?_
  have h1 := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv'))
  have hπ := Real.pi_pos
  have h4 : 0 < e.sign * ((e.sign : ℂ) * (-Complex.I) * v).im := by
    rw [qe_im]
    rcases sign_cases e with h | h <;> rw [h] <;> linarith
  have h2 := Complex.neg_pi_lt_arg ((e.sign : ℂ) * (-Complex.I) * v)
  have h3 := Complex.arg_le_pi ((e.sign : ℂ) * (-Complex.I) * v)
  rw [abs_lt] at h1 ⊢
  unfold Qe fullTurn
  rcases sign_cases e with h | h <;> rw [h] at h2 h3 h4 ⊢
  · have h5 := Complex.arg_nonneg_iff.2 (show 0 ≤ (((1 : ℝ) : ℂ) * (-Complex.I) * v).im by linarith)
    constructor <;> linarith
  · have h5 := Complex.arg_neg_iff.2 (show (((-1 : ℝ) : ℂ) * (-Complex.I) * v).im < 0 by linarith)
    constructor <;> linarith

/-- The vertical ray from `y` in the direction of the side stays on the side. -/
def Gd (f : ℝ → ℂ) (e : Side) (y : ℂ) : Prop := ∀ τ : ℝ, 0 ≤ τ → y - ((e.sign * τ : ℝ) : ℂ) * Complex.I ∈ closure (sd1 f e)

theorem mem_of_ray (hf : ProperLine f) (e : Side) {w : ℂ} (h : ∀ τ : ℝ, 0 ≤ τ → w - ((e.sign * τ : ℝ) : ℂ) * Complex.I ∉ range f) :
    w ∈ sd1 f e := by
  cases e with
  | left =>
    refine hf.mem_upSet_of_ray fun t ht => ?_
    have := h t ht
    simpa [Side.sign] using this
  | right =>
    refine hf.mem_downSet_of_ray fun t ht => ?_
    have := h t ht
    simpa [Side.sign] using this

/-- **The explicit branch.** -/
theorem kap (hf : ProperLine f) (hc : ContinuousOn Λ (Csd f s e)) (ha : ∀ w ∈ Csd f s e, ArgOf (Λ w) (f s - w)) {y₁ y₂ : ℂ}
    (h1 : Gd f e y₁) (h2 : Gd f e y₂) (n1 : y₁.re ≠ (f s).re) (n2 : y₂.re ≠ (f s).re) :
    Λ y₁ - Qe e (f s - y₁) = Λ y₂ - Qe e (f s - y₂) := by
  obtain ⟨M, hM⟩ := hf.exists_im_bound (min y₁.re y₂.re) (max y₁.re y₂.re)
  set T := |M| + |(f s).im| + |y₁.im| + |y₂.im| + 1 with hT
  have p1 := abs_nonneg M
  have p2 := abs_nonneg (f s).im
  have p3 := abs_nonneg y₁.im
  have p4 := abs_nonneg y₂.im
  have hE : e.sign * e.sign = 1 := by rcases sign_cases e with h | h <;> rw [h] <;> norm_num
  have hEa : ∀ x : ℝ, |e.sign * x| = |x| := fun x => by rcases sign_cases e with h | h <;> rw [h] <;> simp
  let V : ℂ → Set ℂ := fun y => (fun τ : ℝ => y - ((e.sign * τ : ℝ) : ℂ) * Complex.I) '' Ici 0
  let Z : Set ℂ := (fun r : ℝ => (r : ℂ) - ((e.sign * T : ℝ) : ℂ) * Complex.I) '' uIcc y₁.re y₂.re
  have vre : ∀ (y : ℂ) (τ : ℝ), (y - ((e.sign * τ : ℝ) : ℂ) * Complex.I).re = y.re := fun y τ => by simp
  have vim : ∀ (y : ℂ) (τ : ℝ), (y - ((e.sign * τ : ℝ) : ℂ) * Complex.I).im = y.im - e.sign * τ := fun y τ => by simp
  have hV : ∀ y, IsPreconnected (V y) := fun y => isPreconnected_Ici.image _ (by fun_prop)
  have hZ : IsPreconnected Z := isPreconnected_uIcc.image _ (by fun_prop)
  have cr : ∀ y : ℂ, |y.im| < T → y.re ∈ uIcc y₁.re y₂.re → ∃ w, w ∈ V y ∧ w ∈ Z := fun y hy hr => by
    refine ⟨(y.re : ℂ) - ((e.sign * T : ℝ) : ℂ) * Complex.I, ⟨T + e.sign * y.im, ?_, ?_⟩, ⟨_, hr, rfl⟩⟩
    · have := neg_abs_le (e.sign * y.im); rw [hEa] at this
      show 0 ≤ T + e.sign * y.im; linarith
    · refine Complex.ext (by simp) ?_
      show (y - ((e.sign * (T + e.sign * y.im) : ℝ) : ℂ) * Complex.I).im = _
      rw [vim, vim, Complex.ofReal_im, mul_add, ← mul_assoc, hE]; ring
  obtain ⟨w₁, a1, a2⟩ := cr y₁ (by linarith) left_mem_uIcc
  obtain ⟨w₂, a3, a4⟩ := cr y₂ (by linarith) right_mem_uIcc
  set P := V y₁ ∪ Z ∪ V y₂ with hP
  have hPc : IsPreconnected P := ((hV y₁).union w₁ a1 a2 hZ).union w₂ (Or.inr a4) a3 (hV y₂)
  have hprop : ∀ w ∈ P, w ∈ Csd f s e ∧ (0 < e.sign * (f s - w).im ∨ (f s - w).re ≠ 0) := by
    have hv : ∀ y, Gd f e y → y.re ≠ (f s).re → ∀ w ∈ V y, w ∈ Csd f s e ∧ (0 < e.sign * (f s - w).im ∨ (f s - w).re ≠ 0) := by
      rintro y hy hn _ ⟨τ, hτ, rfl⟩
      refine ⟨⟨hy τ hτ, fun h => hn ?_⟩, Or.inr ?_⟩
      · have := congrArg Complex.re (show _ = f s from h)
        rwa [vre] at this
      · rw [Complex.sub_re, vre]; exact sub_ne_zero.2 hn.symm
    rintro w ((hw | ⟨r, hr, rfl⟩) | hw)
    · exact hv _ h1 n1 w hw
    · have h3 : 0 < e.sign * (f s - ((r : ℂ) - ((e.sign * T : ℝ) : ℂ) * Complex.I)).im := by
        rw [Complex.sub_im, vim, Complex.ofReal_im]
        have := neg_abs_le (e.sign * (f s).im); rw [hEa] at this
        have h4 : e.sign * ((f s).im - (0 - e.sign * T)) = e.sign * (f s).im + e.sign * e.sign * T := by ring
        rw [h4, hE]; linarith
      refine ⟨⟨subset_closure (mem_of_ray hf e ?_), fun h => ?_⟩, Or.inl h3⟩
      · rintro τ hτ ⟨u, hu⟩
        have hu1 := congrArg Complex.re hu
        have hu2 := congrArg Complex.im hu
        rw [vre, vre, Complex.ofReal_re] at hu1
        rw [vim, vim, Complex.ofReal_im] at hu2
        have h5 := hM u (by rw [hu1]; exact hr)
        rw [hu2, ← hEa] at h5
        have h6 : e.sign * (0 - e.sign * T - e.sign * τ) = -(T + τ) := by linear_combination (-(T + τ)) * hE
        rw [h6, abs_neg, abs_of_nonneg (by linarith)] at h5
        linarith [le_abs_self M]
      · rw [show (r : ℂ) - ((e.sign * T : ℝ) : ℂ) * Complex.I = f s from h] at h3; simp at h3
    · exact hv _ h2 n2 w hw
  have hcont : ContinuousOn (fun w => Λ w - Qe e (f s - w)) P := by
    refine (hc.mono fun w hw => (hprop w hw).1).sub fun w hw => ?_
    exact (ContinuousAt.comp (g := Qe e) (f := fun w => f s - w) (qe_cont e (hprop w hw).2) (by fun_prop)).continuousWithinAt
  have m0 : ∀ y, y ∈ V y := fun y => ⟨0, self_mem_Ici, by simp⟩
  exact connected_turn_constant hPc hcont (fun w hw => argOf_diff (ha w (hprop w hw).1)
    (qe_arg e (sub_ne_zero.2 fun h => (hprop w hw).1.2 h.symm))) (Or.inl (Or.inl (m0 y₁))) (Or.inr (m0 y₂))

end IGBlueprint.Lib.N53_1Fin
