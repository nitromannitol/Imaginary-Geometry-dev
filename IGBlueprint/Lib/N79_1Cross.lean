import Mathlib

/-! ## Two paths with interlaced ends in the closed half plane meet -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1

open Set Complex unitInterval
open scoped Real

/-- A path from `a` to `c` in the closed upper half plane meets every path in it from a point `b ∈ (a, c)` of the line to a
point higher than the whole first path. -/
theorem cross_half {γ δ : I → ℂ} (hγ : Continuous γ) (hδ : Continuous δ) (hγ0 : ∀ s, 0 ≤ (γ s).im)
    (hδ0 : ∀ t, 0 ≤ (δ t).im) {a b c : ℝ} (hab : a < b) (hbc : b < c) (ha : γ 0 = a) (hc : γ 1 = c) (hb : δ 0 = b)
    (htop : ∀ s, (γ s).im < (δ 1).im) : ∃ s t, γ s = δ t := by
  by_contra h
  have hne : ∀ x : I × I, γ x.1 - δ x.2 ≠ 0 := fun x e => h ⟨x.1, x.2, sub_eq_zero.1 e⟩
  -- a continuous logarithm on the square
  have pc : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hF : Continuous fun x : ℝ × ℝ => γ (projIcc 0 1 zero_le_one x.1) - δ (projIcc 0 1 zero_le_one x.2) :=
    (hγ.comp (pc.comp continuous_fst)).sub (hδ.comp (pc.comp continuous_snd))
  obtain ⟨L, hLc, hL⟩ : ∃ L : I × I → ℂ, Continuous L ∧ ∀ x, exp (L x) = γ x.1 - δ x.2 := by
    let q : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨exp z, exp_ne_zero z⟩
    have hq : IsCoveringMap q := Complex.isCoveringMap_exp
    let F : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x =>
      ⟨γ (projIcc 0 1 zero_le_one x.1) - δ (projIcc 0 1 zero_le_one x.2), hne (_, _)⟩, hF.subtype_mk _⟩
    have h0 : q (log (F (0, 0)).1) = F (0, 0) := Subtype.ext (exp_log (F (0, 0)).2)
    obtain ⟨G, ⟨-, hG⟩, -⟩ := hq.existsUnique_continuousMap_lifts F (0, 0) _ h0
    refine ⟨fun x => G ((x.1 : ℝ), (x.2 : ℝ)), by fun_prop, fun x => ?_⟩
    have h2 := congrArg Subtype.val (congrFun hG ((x.1 : ℝ), (x.2 : ℝ)))
    refine h2.trans ?_
    show γ (projIcc 0 1 zero_le_one (x.1 : ℝ)) - δ (projIcc 0 1 zero_le_one (x.2 : ℝ)) = _
    rw [projIcc_val, projIcc_val]
  -- on each side of the square the argument is known
  have side : ∀ (u : I → I × I), Continuous u → ∀ θ : I → ℝ, Continuous θ →
      (∀ r, (‖γ (u r).1 - δ (u r).2‖ : ℂ) * exp (θ r * Complex.I) = γ (u r).1 - δ (u r).2) →
      (L (u 1)).im - (L (u 0)).im = θ 1 - θ 0 := by
    intro u hu θ hθ hpol
    set k : I → ℝ := fun r => ((L (u r)).im - θ r) / (2 * π) with hk
    have kc : Continuous k := ((continuous_im.comp (hLc.comp hu)).sub hθ).div_const _
    have kint : ∀ r, ∃ n : ℤ, k r = n := by
      intro r
      set z := γ (u r).1 - δ (u r).2 with hz
      have hz0 : z ≠ 0 := hne (u r)
      have e : exp (L (u r)) = exp (Real.log ‖z‖ + θ r * Complex.I) := by
        rw [hL, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hz0), hpol r]
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp [-ofReal_log] at this
      rw [hk]
      show ((L (u r)).im - θ r) / (2 * π) = n
      rw [this]
      field_simp
      ring
    have kconst : k 0 = k 1 := by
      by_contra hk01
      obtain ⟨n, hn⟩ := kint 0
      obtain ⟨m, hm⟩ := kint 1
      have hnm : n ≠ m := fun e => hk01 (by rw [hn, hm, e])
      have half : ∀ q : ℤ, (q : ℝ) + 1/2 ∈ uIcc (k 0) (k 1) → False := by
        intro q hq
        obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := (0 : I)) (b := 1) kc.continuousOn hq
        obtain ⟨j, hj⟩ := kint r
        rw [hj] at hr
        have : (2 : ℤ) * j = 2 * q + 1 := by
          have h2 : (2 : ℝ) * j = 2 * q + 1 := by rw [hr]; ring
          exact_mod_cast h2
        omega
      rcases lt_or_gt_of_ne hnm with hl | hl
      · refine half n (mem_uIcc_of_le ?_ ?_)
        · rw [hn]; linarith
        · rw [hm]
          have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hl
          linarith
      · refine half m (mem_uIcc_of_ge ?_ ?_)
        · rw [hm]; linarith
        · rw [hn]
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hl
          linarith
    simp only [hk] at kconst
    have h2 := (div_left_inj' (by positivity : (2 * π : ℝ) ≠ 0)).1 kconst
    linarith
  have up : ∀ z : ℂ, (‖z‖ : ℂ) * exp (arg z * Complex.I) = z := norm_mul_exp_arg_mul_I
  have low : ∀ z : ℂ, (‖z‖ : ℂ) * exp ((-arg (starRingEnd ℂ z) : ℝ) * Complex.I) = z := by
    intro z
    have h2 := congrArg (starRingEnd ℂ) (up (starRingEnd ℂ z))
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_ofReal, conj_I, conj_conj, norm_conj] at h2
    rw [ofReal_neg, neg_mul, ← mul_neg]
    exact h2
  have argc : ∀ f : I → ℂ, Continuous f → (∀ r, 0 ≤ (f r).im) → (∀ r, f r ≠ 0) → Continuous fun r => arg (f r) := by
    intro f hf him h0
    refine continuous_iff_continuousAt.2 fun r => ?_
    by_cases hs : f r ∈ slitPlane
    · exact (continuousAt_arg hs).comp hf.continuousAt
    · rw [mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at hs
      have hre : (f r).re < 0 := lt_of_le_of_ne hs.1 fun e => h0 r (Complex.ext e hs.2)
      have h2 := continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2
      exact h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt, Filter.Eventually.of_forall him⟩)
  have lowc : ∀ f : I → ℂ, Continuous f → (∀ r, (f r).im ≤ 0) → (∀ r, f r ≠ 0) →
      Continuous fun r => -arg (starRingEnd ℂ (f r)) := by
    intro f hf him h0
    refine (argc _ (continuous_conj.comp hf) (fun r => ?_) fun r => ?_).neg
    · show 0 ≤ (starRingEnd ℂ (f r)).im
      rw [conj_im]; exact neg_nonneg.2 (him r)
    · exact fun e => h0 r (by simpa using congrArg (starRingEnd ℂ) e)
  -- the four sides
  have him0 : ∀ s, 0 ≤ (γ s - δ 0).im := fun s => by rw [hb, sub_im, ofReal_im, sub_zero]; exact hγ0 s
  have him1 : ∀ s, (γ s - δ 1).im ≤ 0 := fun s => by rw [sub_im]; exact sub_nonpos.2 (htop s).le
  have hima : ∀ t, (γ 0 - δ t).im ≤ 0 := fun t => by
    rw [ha, sub_im, ofReal_im, zero_sub]; exact neg_nonpos.2 (hδ0 t)
  have himc : ∀ t, (γ 1 - δ t).im ≤ 0 := fun t => by
    rw [hc, sub_im, ofReal_im, zero_sub]; exact neg_nonpos.2 (hδ0 t)
  have A := side (fun s => (s, 0)) (by fun_prop) (fun s => arg (γ s - δ 0))
    (argc _ (hγ.sub continuous_const) him0 fun s => hne (s, 0)) (fun s => up _)
  have B := side (fun s => (s, 1)) (by fun_prop) (fun s => -arg (starRingEnd ℂ (γ s - δ 1)))
    (lowc _ (hγ.sub continuous_const) him1 fun s => hne (s, 1)) (fun s => low _)
  have C := side (fun t => (0, t)) (by fun_prop) (fun t => -arg (starRingEnd ℂ (γ 0 - δ t)))
    (lowc _ (continuous_const.sub hδ) hima fun t => hne (0, t)) (fun t => low _)
  have D := side (fun t => (1, t)) (by fun_prop) (fun t => -arg (starRingEnd ℂ (γ 1 - δ t)))
    (lowc _ (continuous_const.sub hδ) himc fun t => hne (1, t)) (fun t => low _)
  -- the values at the two corners on the line
  have e00 : γ 0 - δ 0 = ((a - b : ℝ) : ℂ) := by rw [ha, hb, ofReal_sub]
  have e10 : γ 1 - δ 0 = ((c - b : ℝ) : ℂ) := by rw [hc, hb, ofReal_sub]
  have a1 : arg (γ 0 - δ 0) = π := by rw [e00]; exact arg_ofReal_of_neg (by linarith)
  have a2 : arg (γ 1 - δ 0) = 0 := by rw [e10]; exact arg_ofReal_of_nonneg (by linarith)
  have a3 : arg (starRingEnd ℂ (γ 0 - δ 0)) = π := by rw [e00, conj_ofReal]; exact arg_ofReal_of_neg (by linarith)
  have a4 : arg (starRingEnd ℂ (γ 1 - δ 0)) = 0 := by
    rw [e10, conj_ofReal]; exact arg_ofReal_of_nonneg (by linarith)
  simp only [a1, a2] at A
  simp only [a3] at C
  simp only [a4] at D
  have := Real.pi_pos
  linarith

/-- A simple path from a point `v` of the line to a point `x` of the line, which near `x` lies in a set `K`, and can
be continued higher than itself: if a point right of `x` is joined near `x`, off `K`, to the continuation, then `v` is
left of `x`. -/
theorem start_left {L : ℝ → ℂ} (hL : ContinuousOn L (Icc 0 1)) (hi : InjOn L (Icc 0 1))
    (him : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (L s).im) {t x v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h0 : L 0 = v) (htx : L t = x)
    (deep : ∀ s ∈ Icc 0 t, (L s).im < (L 1).im) {K : Set ℂ} {δ0 : ℝ} (hδ0 : 0 < δ0)
    (near : ∀ s ∈ Icc 0 t, ‖L s - x‖ < δ0 → L s ∈ K)
    (sig : ∀ δ > 0, ∃ t' ∈ Ioc t 1, ∃ x' ∈ Ioo x (x + δ), ∃ sg : Path (x' : ℂ) (L t'),
      ∀ r, 0 ≤ (sg r).im ∧ ‖sg r - x‖ < δ ∧ sg r ∉ K) : v < x := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hvx : v ≠ x := fun e => ht.1.ne (hi h0I htI (by rw [h0, htx, e]))
  refine lt_of_le_of_ne (le_of_not_gt fun hxv => ?_) hvx
  obtain ⟨t', ht', x', hx', sg, hsg⟩ := sig (min δ0 (v - x)) (lt_min hδ0 (sub_pos.2 hxv))
  have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le.trans ht'.1.le, ht'.2⟩
  -- the rest of the path after `t'`
  have mr : ∀ r : unitInterval, t' + r * (1 - t') ∈ Icc t' 1 := fun r => by
    have h1 : 0 ≤ 1 - t' := sub_nonneg.2 ht'.2
    have h2 := mul_le_mul_of_nonneg_right r.2.2 h1
    exact ⟨le_add_of_nonneg_right (mul_nonneg r.2.1 h1), by linarith⟩
  have m01 : ∀ r : unitInterval, t' + r * (1 - t') ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨ht'I.1.trans (mr r).1, (mr r).2⟩
  let ℓ : Path (L t') (L 1) :=
    { toFun := fun r => L (t' + r * (1 - t'))
      continuous_toFun := hL.comp_continuous (by fun_prop) m01
      source' := by simp
      target' := by
        show L (t' + 1 * (1 - t')) = L 1
        rw [one_mul, add_sub_cancel] }
  have mg : ∀ r : unitInterval, t * (1 - r) ∈ Icc 0 t := fun r =>
    ⟨mul_nonneg ht.1.le (sub_nonneg.2 r.2.2), mul_le_of_le_one_right ht.1.le (sub_le_self _ r.2.1)⟩
  have mg1 : ∀ r : unitInterval, t * (1 - r) ∈ Icc (0 : ℝ) 1 := fun r => ⟨(mg r).1, (mg r).2.trans ht.2.le⟩
  have gc : Continuous fun r : unitInterval => L (t * (1 - r)) := hL.comp_continuous (by fun_prop) mg1
  set τ := sg.trans ℓ with hτ
  have split : ∀ r, (∃ a, τ r = sg a) ∨ ∃ a, τ r = ℓ a := by
    intro r
    rw [hτ, Path.trans_apply]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have τim : ∀ r, 0 ≤ (τ r).im := by
    intro r
    rcases split r with ⟨a, e⟩ | ⟨a, e⟩
    · rw [e]; exact (hsg a).1
    · rw [e]; exact him _ (m01 a)
  obtain ⟨s, r, hsr⟩ := cross_half (γ := fun r : unitInterval => L (t * (1 - r))) (δ := τ) gc τ.continuous
    (fun s => him _ (mg1 s)) τim (a := x) (b := x') (c := v) hx'.1
    (hx'.2.trans_le (by linarith [min_le_right δ0 (v - x)]))
    (by simp [htx]) (by simp [h0]) τ.source (fun s => by rw [τ.target]; exact deep _ (mg s))
  rcases split r with ⟨a, e⟩ | ⟨a, e⟩
  · rw [e] at hsr
    refine (hsg a).2.2 (hsr ▸ near _ (mg s) ?_)
    rw [hsr]; exact (hsg a).2.1.trans_le (min_le_left _ _)
  · rw [e] at hsr
    have h1 : t * (1 - (s : ℝ)) = t' + a * (1 - t') := hi (mg1 s) (m01 a) hsr
    exact (lt_of_lt_of_le ((mg s).2.trans_lt ht'.1) (mr a).1).ne h1

end IGBlueprint.Lib.N79_1
