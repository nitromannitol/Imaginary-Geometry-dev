import Mathlib

/-!
# Node 79.1: an arc which crosses a strip does not turn

Let `Γ` be an injective C¹ arc with nonzero derivative which starts on one vertical line, ends on another and stays
strictly between them, pointing to the right at both ends.  Then a continuous argument of `Γ'` changes by the difference of
the principal arguments at the two ends.  In particular a conformal map of one strip into another which keeps both
edges has the same branch of the argument of its derivative on the two edges.
-/

set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory intervalIntegral
open scoped Real

namespace IGBlueprint.Lib.N79_1

/-- A continuous logarithm of `1` on the unit interval is constant. -/
theorem eq_of_exp_eq_one {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, exp (f t) = 1) :
    f 1 = f 0 := by
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, f t = n * (2 * π * I) := fun t ht => exp_eq_one_iff.1 (h t ht)
  set g : ℝ → ℝ := fun t => (f t).im / (2 * π) with hg
  have hgc : ContinuousOn g (Icc 0 1) := (continuous_im.comp_continuousOn hf).div_const _
  have hgn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, f t = n * (2 * π * I) → g t = n := by
    intro t _ n hfn
    have : (f t).im = n * (2 * π) := by rw [hfn]; simp
    simp only [hg, this]
    field_simp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨n0, e0⟩ := hn 0 h0
  obtain ⟨n1, e1⟩ := hn 1 h1
  have hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, g t ≠ m + 1 / 2 := by
    intro t ht m hm
    obtain ⟨n, en⟩ := hn t ht
    rw [hgn t ht n en] at hm
    have : (2 * n : ℤ) = 2 * m + 1 := by
      have : (2 * n : ℝ) = 2 * m + 1 := by linarith
      exact_mod_cast this
    omega
  have hn01 : n0 = n1 := by
    have g0 := hgn 0 h0 n0 e0
    have g1 := hgn 1 h1 n1 e1
    rcases lt_trichotomy n0 n1 with hlt | heq | hlt
    · have hle : (n0 : ℝ) + 1 ≤ n1 := by exact_mod_cast Int.add_one_le_iff.2 hlt
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hgc
        (show (n0 : ℝ) + 1 / 2 ∈ Icc (g 0) (g 1) by rw [g0, g1]; constructor <;> linarith)
      exact absurd e (hno t ht n0)
    · exact heq
    · have hle : (n1 : ℝ) + 1 ≤ n0 := by exact_mod_cast Int.add_one_le_iff.2 hlt
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hgc
        (show (n1 : ℝ) + 1 / 2 ∈ Icc (g 1) (g 0) by rw [g0, g1]; constructor <;> linarith)
      exact absurd e (hno t ht n1)
  rw [e0, e1, hn01]

/-- Two continuous logarithms of the same function on the unit interval differ by a constant. -/
theorem sub_eq_of_exp_eq {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, exp (f t) = exp (g t)) : f 1 - f 0 = g 1 - g 0 := by
  have := eq_of_exp_eq_one (f := fun t => f t - g t) (hf.sub hg)
    (fun t ht => by rw [exp_sub, h t ht, div_self (exp_ne_zero _)])
  linear_combination this

/-- **The turning of an arc which crosses a strip.** -/
theorem crossing_turning {Γ Γ' : ℝ → ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Γ (Γ' t) (Icc 0 1) t)
    (hc : ContinuousOn Γ' (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, Γ' t ≠ 0) (hinj : InjOn Γ (Icc 0 1))
    (hlo : ∀ t ∈ Ioc (0 : ℝ) 1, (Γ 0).re < (Γ t).re) (hhi : ∀ t ∈ Ico (0 : ℝ) 1, (Γ t).re < (Γ 1).re)
    (h0 : 0 < (Γ' 0).re) (h1 : 0 < (Γ' 1).re) {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 1))
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1, (‖Γ' t‖ : ℂ) * exp (θ t * I) = Γ' t) :
    θ 1 - θ 0 = (Γ' 1).arg - (Γ' 0).arg := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set P : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) with hP
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPm : ∀ x, P x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc (0 : ℝ) 1 zero_le_one x).2
  have hPi : ∀ x ∈ Icc (0 : ℝ) 1, P x = x := fun x hx => by
    simp only [hP, projIcc_of_mem _ hx]
  set g : ℝ → ℂ := fun x => Γ' (P x) with hg
  have hgc : Continuous g := hc.comp_continuous hPc hPm
  -- the secant of the arc, with the derivative on the diagonal
  set S : ℝ → ℝ → ℂ := fun a b => ∫ s in (0 : ℝ)..1, g (a + s * (b - a)) with hS
  have hSc : Continuous fun p : ℝ × ℝ => S p.1 p.2 := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hgc.comp (by fun_prop)
  have hSd : ∀ a ∈ Icc (0 : ℝ) 1, S a a = Γ' a := fun a ha => by
    simp [hS, hg, hPi a ha]
  have hSs : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ((b - a : ℝ) : ℂ) * S a b = Γ b - Γ a := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    have hF : ∫ x in a..b, g x = Γ b - Γ a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      · exact fun x hx => ((hd x (hsub hx)).continuousWithinAt).mono hsub
      · intro x hx
        have hx' : x ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx)
        have : g x = Γ' x := by simp only [hg, hPi x hx']
        rw [this]
        exact (hd x hx').hasDerivAt (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
      · exact hgc.intervalIntegrable _ _
    have hC := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g (b - a) a
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hC
    rw [← hF, ← hC, Complex.real_smul]
    congr 1
    simp only [hS]
    exact intervalIntegral.integral_congr fun s _ => by rw [mul_comm]
  have hSne : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → S a b ≠ 0 := by
    intro a b ha hab hb
    rcases hab.lt_or_eq with hlt | rfl
    · intro h
      have := hSs a b ha hlt hb
      rw [h, mul_zero, eq_comm, sub_eq_zero] at this
      exact hlt.ne' (hinj ⟨ha.trans hab, hb⟩ ⟨ha, hab.trans hb⟩ this)
    · rw [hSd a ⟨ha, hb⟩]
      exact hne a ⟨ha, hb⟩
  -- a retraction of the plane onto the triangle `0 ≤ a ≤ b ≤ 1`, and a logarithm of the secant there
  set R : ℝ × ℝ → ℂ := fun p => S (P p.1) (max (P p.1) (P p.2)) with hR
  have hRc : Continuous R := hSc.comp (f := fun p : ℝ × ℝ => (P p.1, max (P p.1) (P p.2))) (by fun_prop)
  have hRne : ∀ p, R p ≠ 0 := fun p =>
    hSne _ _ (hPm _).1 (le_max_left _ _) (max_le (hPm _).2 (hPm _).2)
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨R p, hRne p⟩, hRc.subtype_mk _⟩
  have hbase : (⟨exp (log (R 0)), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = f 0 :=
    Subtype.ext (exp_log (hRne 0))
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 (log (R 0)) hbase
  have hLR : ∀ p, exp (L p) = R p := fun p => congrArg Subtype.val (congrFun hL p)
  have hLS : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → exp (L (a, b)) = S a b := by
    intro a ha b hb hab
    rw [hLR]
    simp only [hR, hPi a ha, hPi b hb, max_eq_right hab]
  -- the two sides on which the secant points to the right
  have hre : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (Γ a).re < (Γ b).re → 0 < (S a b).re := by
    intro a b ha hab hb h
    have := congrArg re (hSs a b ha hab hb)
    rw [re_ofReal_mul, sub_re] at this
    exact pos_of_mul_pos_right (this ▸ sub_pos.2 h) (sub_pos.2 hab).le
  have hre0 : ∀ b ∈ Icc (0 : ℝ) 1, 0 < (S 0 b).re := by
    intro b hb
    rcases hb.1.lt_or_eq with hlt | rfl
    · exact hre 0 b le_rfl hlt hb.2 (hlo b ⟨hlt, hb.2⟩)
    · rwa [hSd 0 h00]
  have hre1 : ∀ a ∈ Icc (0 : ℝ) 1, 0 < (S a 1).re := by
    intro a ha
    rcases ha.2.lt_or_eq with hlt | rfl
    · exact hre a 1 ha.1 hlt le_rfl (hhi a ⟨ha.1, hlt⟩)
    · rwa [hSd 1 h11]
  have hside0 : L (0, 1) - L (0, 0) = log (S 0 1) - log (S 0 0) := by
    refine sub_eq_of_exp_eq (f := fun b => L (0, b)) (g := fun b => log (S 0 b)) ?_ ?_ ?_
    · exact (L.continuous.comp (by fun_prop)).continuousOn
    · exact (hSc.comp (f := fun b : ℝ => ((0 : ℝ), b)) (by fun_prop)).continuousOn.clog
        fun b hb => Or.inl (hre0 b hb)
    · intro b hb
      rw [hLS 0 h00 b hb hb.1, exp_log (hSne 0 b le_rfl hb.1 hb.2)]
  have hside1 : L (1, 1) - L (0, 1) = log (S 1 1) - log (S 0 1) := by
    refine sub_eq_of_exp_eq (f := fun a => L (a, 1)) (g := fun a => log (S a 1)) ?_ ?_ ?_
    · exact (L.continuous.comp (by fun_prop)).continuousOn
    · exact (hSc.comp (f := fun a : ℝ => (a, (1 : ℝ))) (by fun_prop)).continuousOn.clog
        fun a ha => Or.inl (hre1 a ha)
    · intro a ha
      rw [hLS a ha 1 h11 ha.2, exp_log (hSne a 1 ha.1 ha.2 le_rfl)]
  have hdiag : L (1, 1) - L (0, 0) = (θ 1 : ℂ) * I + (Real.log ‖Γ' 1‖ : ℂ)
      - ((θ 0 : ℂ) * I + (Real.log ‖Γ' 0‖ : ℂ)) := by
    refine sub_eq_of_exp_eq (f := fun t => L (t, t))
      (g := fun t => (θ t : ℂ) * I + (Real.log ‖Γ' t‖ : ℂ)) ?_ ?_ ?_
    · exact (L.continuous.comp (by fun_prop)).continuousOn
    · exact ((continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const).add
        (continuous_ofReal.comp_continuousOn (hc.norm.log fun t ht => norm_ne_zero_iff.2 (hne t ht)))
    · intro t ht
      rw [hLS t ht t ht le_rfl, hSd t ht, exp_add, ← ofReal_exp,
        Real.exp_log (norm_pos_iff.2 (hne t ht)), mul_comm, hθ t ht]
  have key : (θ 1 : ℂ) * I + (Real.log ‖Γ' 1‖ : ℂ) - ((θ 0 : ℂ) * I + (Real.log ‖Γ' 0‖ : ℂ))
      = log (Γ' 1) - log (Γ' 0) := by
    rw [← hdiag, ← hSd 1 h11, ← hSd 0 h00]
    linear_combination hside0 + hside1
  have := congrArg im key
  simpa [log_im] using this

/-- The sign of a derivative read from the right. -/
theorem deriv_nonneg_of_right {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) (h : ∀ᶠ t in nhdsWithin x (Ioi x), f x ≤ f t) :
    0 ≤ d := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun t ht => ne_of_gt ht))
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with t h1 h2
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_of_lt h2))

/-- **A map between strips has no winding on the left edge.** `Φ` is holomorphic near the closed strip `0 ≤ re ≤ s` around
the two edges, maps the open strip injectively into the strip of width `S`, the right line to the right line and a piece of
the left line to the left line.  A continuous argument `Θ` of `Φ'` which vanishes at the point `s` vanishes on that piece. -/
theorem left_turn_zero {s S : ℝ} (hs : 0 < s) {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hne : ∀ z ∈ U, deriv Φ z ≠ 0) {Θ : ℂ → ℝ} (hΘ : ContinuousOn Θ U)
    (hlift : ∀ z ∈ U, (‖deriv Φ z‖ : ℂ) * exp (Θ z * I) = deriv Φ z)
    (hstrip : ∀ z : ℂ, 0 < z.re → z.re < s → z ∈ U) (hout : ∀ y : ℝ, (s : ℂ) + y * I ∈ U)
    {y0 : ℝ} (hy0 : (y0 : ℂ) * I ∈ U)
    (hmaps : ∀ z : ℂ, 0 < z.re → z.re < s → 0 < (Φ z).re ∧ (Φ z).re < S)
    (hinj : InjOn Φ {z : ℂ | 0 < z.re ∧ z.re < s}) (houter : ∀ y : ℝ, (Φ (s + y * I)).re = S)
    (hleft : ∀ᶠ y : ℝ in nhds y0, (Φ (y * I)).re = 0) (h0 : Θ s = 0) : Θ (y0 * I) = 0 := by
  have hd : ∀ z ∈ U, HasDerivAt Φ (deriv Φ z) z := fun z hz =>
    (hΦ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  -- derivatives of the real part along horizontal and vertical lines
  have hH : ∀ (x y : ℝ), (x : ℂ) + y * I ∈ U →
      HasDerivAt (fun t : ℝ => (Φ (t + y * I)).re) (deriv Φ (x + y * I)).re x := by
    intro x y hz
    have h1 : HasDerivAt (fun w : ℂ => Φ (w + y * I)) (deriv Φ (x + y * I)) (x : ℂ) :=
      (hd _ hz).comp_add_const (x : ℂ) (y * I)
    exact h1.real_of_complex
  have hV : ∀ (x y : ℝ), (x : ℂ) + y * I ∈ U →
      HasDerivAt (fun t : ℝ => (Φ (x + t * I)).re) (-(deriv Φ (x + y * I)).im) y := by
    intro x y hz
    have h0' : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
    have h1 := (hd _ hz).comp (y : ℂ) h0'
    have h2 := h1.real_of_complex
    simpa [mul_comm, mul_re] using h2
  have hpos : ∀ z ∈ U, (deriv Φ z).im = 0 → 0 ≤ (deriv Φ z).re → exp (Θ z * I) = 1 := by
    intro z hz him hre
    have hn : (‖deriv Φ z‖ : ℂ) = deriv Φ z := by
      apply Complex.ext
      · rw [ofReal_re, eq_comm, re_eq_norm]
        exact ⟨hre, him.symm⟩
      · rw [ofReal_im, him]
    have := hlift z hz
    rw [hn] at this
    exact mul_left_cancel₀ (hne z hz) (by rw [this, mul_one])
  -- the right line
  have hR : ∀ y : ℝ, exp (Θ (s + y * I) * I) = 1 ∧ 0 < (deriv Φ (s + y * I)).re ∧ (deriv Φ (s + y * I)).im = 0 := by
    intro y
    have him : (deriv Φ (s + y * I)).im = 0 := by
      have h1 := hV s y (hout y)
      have h2 : (fun t : ℝ => (Φ (s + t * I)).re) = fun _ => S := funext houter
      rw [h2] at h1
      exact neg_eq_zero.1 (h1.unique (hasDerivAt_const y S))
    have hre : 0 ≤ (deriv Φ (s + y * I)).re := by
      have h1 := (hH s y (hout y))
      have h2 : HasDerivAt (fun t : ℝ => -(Φ ((-t : ℝ) + y * I)).re) (deriv Φ (s + y * I)).re (-s) := by
        have h3 : HasDerivAt (fun t : ℝ => (Φ (t + y * I)).re) (deriv Φ (s + y * I)).re (- -s) := by
          rwa [neg_neg]
        have h4 : HasDerivAt (fun t : ℝ => -(Φ ((-t : ℝ) + y * I)).re) (-((deriv Φ (s + y * I)).re * -1)) (-s) :=
          (h3.comp (-s) (hasDerivAt_neg (-s))).neg
        rwa [mul_neg_one, neg_neg] at h4
      refine deriv_nonneg_of_right h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (show -s < 0 by linarith)] with t ht
      have := (hmaps ((-t : ℝ) + y * I) (by simp; linarith [ht.2]) (by simp; linarith [ht.1])).2
      rw [neg_neg, houter]
      linarith
    have hre' : 0 < (deriv Φ (s + y * I)).re :=
      hre.lt_of_ne fun h => hne _ (hout y) (Complex.ext h.symm him)
    exact ⟨hpos _ (hout y) him hre, hre', him⟩
  have hΘR : ∀ y : ℝ, Θ (s + y * I) = 0 := by
    intro y
    have hc : ContinuousOn (fun t : ℝ => (Θ (s + (t * y : ℝ) * I) : ℂ) * I) (Icc 0 1) := by
      refine (continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
      exact hΘ.comp (Continuous.continuousOn (by fun_prop)) fun t _ => hout _
    have h1 := eq_of_exp_eq_one hc (fun t _ => (hR (t * y)).1)
    simp only [one_mul, zero_mul, ofReal_zero, add_zero, h0] at h1
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right I_ne_zero
  -- the left point
  have hL : 0 < (deriv Φ (y0 * I)).re ∧ (deriv Φ (y0 * I)).im = 0 := by
    have hz : ((0 : ℝ) : ℂ) + y0 * I ∈ U := by rwa [ofReal_zero, zero_add]
    have him : (deriv Φ (y0 * I)).im = 0 := by
      have h1 := hV 0 y0 hz
      simp only [ofReal_zero, zero_add] at h1
      have h2 : (fun t : ℝ => (Φ (t * I)).re) =ᶠ[nhds y0] fun _ => (0 : ℝ) := hleft
      exact neg_eq_zero.1 (h1.unique ((hasDerivAt_const y0 (0 : ℝ)).congr_of_eventuallyEq h2))
    have hre : 0 ≤ (deriv Φ (y0 * I)).re := by
      have h1 := hH 0 y0 hz
      simp only [ofReal_zero, zero_add] at h1
      refine deriv_nonneg_of_right h1 ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      have h3 := (hmaps (t + y0 * I) (by simpa using ht.1) (by simpa using ht.2)).1
      have h4 : (Φ (y0 * I)).re = 0 := hleft.self_of_nhds
      simp only [ofReal_zero, zero_add, h4]
      exact h3.le
    exact ⟨hre.lt_of_ne fun h => hne _ hy0 (Complex.ext h.symm him), him⟩
  -- the segment across the strip
  set c : ℝ → ℂ := fun t => ((t * s : ℝ) : ℂ) + y0 * I with hc
  have hcre : ∀ t, (c t).re = t * s := fun t => by simp [hc]
  have c0 : c 0 = y0 * I := by simp [hc]
  have c1 : c 1 = s + y0 * I := by simp [hc]
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).re ∧ (c t).re < s := by
    intro t ht
    rw [hcre]
    exact ⟨mul_pos ht.1 hs, by nlinarith [ht.2]⟩
  have hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := by
    intro t ht
    rcases ht.1.lt_or_eq with h | rfl
    · rcases ht.2.lt_or_eq with h' | rfl
      · exact hstrip _ (hmid t ⟨h, h'⟩).1 (hmid t ⟨h, h'⟩).2
      · rw [c1]; exact hout y0
    · rwa [c0]
  have hcc : Continuous c := by fun_prop
  have hcd : ∀ t : ℝ, HasDerivAt c (s : ℂ) t := by
    intro t
    have := (((hasDerivAt_id t).mul_const s).ofReal_comp).add_const ((y0 : ℂ) * I)
    rw [one_mul] at this
    exact this
  have hΓ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => Φ (c t)) ((s : ℂ) * deriv Φ (c t)) t := by
    intro t ht
    have := (hd _ (hcU t ht)).comp_of_eq t (hcd t) rfl
    simpa [Function.comp_def, mul_comm] using this
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have re0 : (Φ (c 0)).re = 0 := by rw [c0]; exact hleft.self_of_nhds
  have re1 : (Φ (c 1)).re = S := by rw [c1]; exact houter y0
  have hS : 0 < S := by
    have h := hmaps _ (hmid (1 / 2) (by norm_num)).1 (hmid (1 / 2) (by norm_num)).2
    exact h.1.trans h.2
  have hdc : ContinuousOn (deriv Φ) U := (hΦ.deriv hU).continuousOn
  have key := crossing_turning (Γ := fun t => Φ (c t)) (Γ' := fun t => (s : ℂ) * deriv Φ (c t))
    (θ := fun t => Θ (c t)) (fun t ht => (hΓ t ht).hasDerivWithinAt)
    (continuousOn_const.mul (hdc.comp hcc.continuousOn hcU))
    (fun t ht => mul_ne_zero (ofReal_ne_zero.2 hs.ne') (hne _ (hcU t ht)))
    (by
      intro a ha b hb hab
      have hre : ∀ t ∈ Icc (0 : ℝ) 1, (t = 0 → (Φ (c t)).re = 0) ∧ (t = 1 → (Φ (c t)).re = S) ∧
          (t ∈ Ioo (0 : ℝ) 1 → 0 < (Φ (c t)).re ∧ (Φ (c t)).re < S) := fun t _ =>
        ⟨fun h => h ▸ re0, fun h => h ▸ re1, fun h => hmaps _ (hmid t h).1 (hmid t h).2⟩
      have cls : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
        rcases ht.1.lt_or_eq with h | h
        · rcases ht.2.lt_or_eq with h' | h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)
          · exact Or.inr (Or.inl h')
        · exact Or.inl h.symm
      have hab' : (Φ (c a)).re = (Φ (c b)).re := congrArg re hab
      rcases cls a ha with h | h | h <;> rcases cls b hb with k | k | k
      · rw [h, k]
      · rw [(hre a ha).1 h, (hre b hb).2.1 k] at hab'; exact absurd hab' hS.ne
      · rw [(hre a ha).1 h] at hab'; exact absurd hab' ((hre b hb).2.2 k).1.ne
      · rw [(hre a ha).2.1 h, (hre b hb).1 k] at hab'; exact absurd hab' hS.ne'
      · rw [h, k]
      · rw [(hre a ha).2.1 h] at hab'; exact absurd hab' ((hre b hb).2.2 k).2.ne'
      · rw [(hre b hb).1 k] at hab'; exact absurd hab' ((hre a ha).2.2 h).1.ne'
      · rw [(hre b hb).2.1 k] at hab'; exact absurd hab' ((hre a ha).2.2 h).2.ne
      · have := hinj (hmid a h) (hmid b k) hab
        have h2 := congrArg re this
        rw [hcre, hcre] at h2
        exact mul_right_cancel₀ hs.ne' h2)
    (by
      intro t ht
      rw [re0]
      rcases ht.2.lt_or_eq with h | h
      · exact (hmaps _ (hmid t ⟨ht.1, h⟩).1 (hmid t ⟨ht.1, h⟩).2).1
      · rw [h, re1]; exact hS)
    (by
      intro t ht
      rw [re1]
      rcases ht.1.lt_or_eq with h | h
      · exact (hmaps _ (hmid t ⟨h, ht.2⟩).1 (hmid t ⟨h, ht.2⟩).2).2
      · rw [← h, re0]; exact hS)
    (by rw [re_ofReal_mul, c0]; exact mul_pos hs hL.1)
    (by rw [re_ofReal_mul, c1]; exact mul_pos hs (hR y0).2.1)
    (hΘ.comp hcc.continuousOn hcU)
    (by
      intro t ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le, ofReal_mul, mul_assoc, hlift _ (hcU t ht)])
  have a0 : ((s : ℂ) * deriv Φ (c 0)).arg = 0 := by
    rw [arg_real_mul _ hs, c0, arg_eq_zero_iff]; exact ⟨hL.1.le, hL.2⟩
  have a1 : ((s : ℂ) * deriv Φ (c 1)).arg = 0 := by
    rw [arg_real_mul _ hs, c1, arg_eq_zero_iff]; exact ⟨(hR y0).2.1.le, (hR y0).2.2⟩
  rw [a0, a1, sub_self, sub_eq_zero, c1, c0, hΘR] at key
  exact key.symm

end IGBlueprint.Lib.N79_1
