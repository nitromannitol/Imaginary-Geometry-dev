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

/-- A continuous logarithm of `1` on a convex set is constant. -/
theorem eq_of_exp_eq_one_convex {S : Set ℂ} (hS : Convex ℝ S) {f : ℂ → ℂ} (hf : ContinuousOn f S)
    (h : ∀ z ∈ S, exp (f z) = 1) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : f b = f a := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ S := fun t ht => hS.lineMap_mem ha hb ht
  have := eq_of_exp_eq_one (f := fun t : ℝ => f (AffineMap.lineMap a b t))
    (hf.comp AffineMap.lineMap_continuous.continuousOn hm) (fun t ht => h _ (hm t ht))
  simpa using this

/-- A continuous argument of a direction which tends to the positive real one tends to a multiple of `2π`. -/
theorem arg_limit {θ : ℝ → ℝ} {u : ℝ → ℂ} {l : Filter ℝ} {x δ : ℝ} (hδ : 0 < δ) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJl : J ∈ l) (hθ : ContinuousOn θ J) (hu : ContinuousOn u J) (he : ∀ t ∈ J, exp (θ t * I) = exp (u t * I))
    {c : ℝ} (hc : Filter.Tendsto (fun t => (u t).re) l (nhds c)) (hci : Filter.Tendsto (fun t => (u t).im) l (nhds 0))
    (hui : ∀ t ∈ J, (u t).im = 0) [l.NeBot] : ∃ n : ℤ, Filter.Tendsto θ l (nhds (c + n * (2 * π))) := by
  obtain ⟨t0, ht0⟩ := Filter.nonempty_of_mem hJl
  have hur : ∀ t ∈ J, u t = ((u t).re : ℂ) := fun t ht => Complex.ext rfl (by simp [hui t ht])
  have key : ∀ t ∈ J, θ t - (u t).re = θ t0 - (u t0).re := by
    intro t ht
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap t0 t s ∈ J := fun s hs => hJ.lineMap_mem ht0 ht hs
    have hlc : ContinuousOn (fun s : ℝ => AffineMap.lineMap t0 t s) (Icc (0 : ℝ) 1) :=
      AffineMap.lineMap_continuous.continuousOn
    have hcont : ContinuousOn (fun s : ℝ => ((θ (AffineMap.lineMap t0 t s) - (u (AffineMap.lineMap t0 t s)).re : ℝ) : ℂ) * I)
        (Icc 0 1) :=
      (continuous_ofReal.comp_continuousOn ((hθ.comp hlc hm).sub
        (continuous_re.comp_continuousOn (hu.comp hlc hm)))).mul continuousOn_const
    have := eq_of_exp_eq_one hcont (fun s hs => by
      rw [ofReal_sub, sub_mul, exp_sub, he _ (hm s hs), ← hur _ (hm s hs), div_self (exp_ne_zero _)])
    simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at this
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have h1 : exp (((θ t0 - (u t0).re : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_sub, sub_mul, exp_sub, he _ ht0, ← hur _ ht0, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
  have hn' : θ t0 - (u t0).re = n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  refine ⟨n, ?_⟩
  have h2 : Filter.Tendsto (fun t => (u t).re + n * (2 * π)) l (nhds (c + n * (2 * π))) := hc.add_const _
  refine h2.congr' ?_
  filter_upwards [hJl] with t ht
  rw [← hn', ← key t ht]
  ring

/-- **A map between strips has no winding on the left edge.** `Φ` is holomorphic on an open set containing the open strip
`0 < re < s`, the point `s` and the point `i y0`, maps the open strip injectively into the strip of width `S`, the right line
near `s` to the right line and the left line near `i y0` to the left line.  A continuous argument `Θ` of `Φ'` on the strip which
tends to `0` at `s` is the principal argument of `Φ'` near `i y0`. -/
theorem left_turn_zero {s S : ℝ} (hs : 0 < s) {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hne : ∀ z ∈ U, deriv Φ z ≠ 0) (hstrip : ∀ z : ℂ, 0 < z.re → z.re < s → z ∈ U) (hsU : (s : ℂ) ∈ U)
    {y0 : ℝ} (hy0 : (y0 : ℂ) * I ∈ U)
    (hmaps : ∀ z : ℂ, 0 < z.re → z.re < s → 0 < (Φ z).re ∧ (Φ z).re < S)
    (hinj : InjOn Φ {z : ℂ | 0 < z.re ∧ z.re < s}) (houter : ∀ᶠ y : ℝ in nhds 0, (Φ (s + y * I)).re = S)
    (hleft : ∀ᶠ y : ℝ in nhds y0, (Φ (y * I)).re = 0)
    {Θ : ℂ → ℝ} (hΘ : ContinuousOn Θ {z : ℂ | 0 < z.re ∧ z.re < s})
    (hlift : ∀ z : ℂ, 0 < z.re → z.re < s → (‖deriv Φ z‖ : ℂ) * exp (Θ z * I) = deriv Φ z)
    (h0 : Filter.Tendsto Θ (nhdsWithin (s : ℂ) {z : ℂ | 0 < z.re ∧ z.re < s}) (nhds 0)) :
    ∀ᶠ z in nhdsWithin ((y0 : ℂ) * I) {z : ℂ | 0 < z.re ∧ z.re < s}, Θ z = (deriv Φ z).arg := by
  set T : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < s} with hT
  have hd : ∀ z ∈ U, HasDerivAt Φ (deriv Φ z) z := fun z hz =>
    (hΦ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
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
  -- the two ends: the derivative is positive
  have hR : 0 < (deriv Φ s).re ∧ (deriv Φ s).im = 0 := by
    have hz : (s : ℂ) + ((0 : ℝ) : ℂ) * I ∈ U := by rwa [ofReal_zero, zero_mul, add_zero]
    have him : (deriv Φ s).im = 0 := by
      have h1 := hV s 0 hz
      simp only [ofReal_zero, zero_mul, add_zero] at h1
      have h2 : (fun t : ℝ => (Φ (s + t * I)).re) =ᶠ[nhds 0] fun _ => S := houter
      exact neg_eq_zero.1 (h1.unique ((hasDerivAt_const (0 : ℝ) S).congr_of_eventuallyEq h2))
    have hre : 0 ≤ (deriv Φ s).re := by
      have h1 := hH s 0 hz
      simp only [ofReal_zero, zero_mul, add_zero] at h1
      have h2 : HasDerivAt (fun t : ℝ => -(Φ ((-t : ℝ))).re) (deriv Φ s).re (-s) := by
        have h3 : HasDerivAt (fun t : ℝ => (Φ t).re) (deriv Φ s).re (- -s) := by rwa [neg_neg]
        have h4 : HasDerivAt (fun t : ℝ => -(Φ ((-t : ℝ))).re) (-((deriv Φ s).re * -1)) (-s) :=
          (h3.comp (-s) (hasDerivAt_neg (-s))).neg
        rwa [mul_neg_one, neg_neg] at h4
      refine deriv_nonneg_of_right h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (show -s < 0 by linarith)] with t ht
      have h5 := (hmaps ((-t : ℝ)) (by simp; linarith [ht.2]) (by simp; linarith [ht.1])).2
      have h6 : (Φ s).re = S := by simpa using houter.self_of_nhds
      rw [neg_neg, h6]
      linarith
    exact ⟨hre.lt_of_ne fun h => hne _ hsU (Complex.ext h.symm him), him⟩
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
  -- a path across the strip which leaves and arrives horizontally
  set c : ℝ → ℂ := fun t => ((t * s : ℝ) : ℂ) + ((y0 * (1 - 3 * t ^ 2 + 2 * t ^ 3) : ℝ) : ℂ) * I with hc
  set c' : ℝ → ℂ := fun t => (s : ℂ) + ((y0 * (6 * t ^ 2 - 6 * t) : ℝ) : ℂ) * I with hc'
  have hcre : ∀ t, (c t).re = t * s := fun t => by
    simp only [hc, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have c0 : c 0 = y0 * I := by simp [hc]
  have c1 : c 1 = s := by
    have : y0 * (1 - 3 * (1 : ℝ) ^ 2 + 2 * 1 ^ 3) = 0 := by ring
    simp only [hc, this]
    simp
  have c'0 : c' 0 = s := by simp [hc']
  have c'1 : c' 1 = s := by
    have : y0 * (6 * (1 : ℝ) ^ 2 - 6 * 1) = 0 := by ring
    simp only [hc', this]
    simp
  have c're : ∀ t, (c' t).re = s := fun t => by
    simp only [hc', add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have c'ne : ∀ t, c' t ≠ 0 := fun t h => by
    have := congrArg re h
    rw [c're, zero_re] at this
    exact hs.ne' this
  have c'slit : ∀ t, c' t ∈ slitPlane := fun t => Or.inl (by rw [c're]; exact hs)
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ T := by
    intro t ht
    show 0 < (c t).re ∧ (c t).re < s
    rw [hcre]
    exact ⟨mul_pos ht.1 hs, by nlinarith [ht.2]⟩
  have hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := by
    intro t ht
    rcases ht.1.lt_or_eq with h | rfl
    · rcases ht.2.lt_or_eq with h' | rfl
      · exact hstrip _ (hmid t ⟨h, h'⟩).1 (hmid t ⟨h, h'⟩).2
      · rwa [c1]
    · rwa [c0]
  have hcc : Continuous c := by
    simp only [hc]
    fun_prop
  have hc'c : Continuous c' := by
    simp only [hc']
    fun_prop
  have hcd : ∀ t : ℝ, HasDerivAt c (c' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t * s) s t := by simpa using (hasDerivAt_id t).mul_const s
    have h2 : HasDerivAt (fun t : ℝ => y0 * (1 - 3 * t ^ 2 + 2 * t ^ 3)) (y0 * (6 * t ^ 2 - 6 * t)) t := by
      have := ((((hasDerivAt_pow 2 t).const_mul 3).const_sub 1).add ((hasDerivAt_pow 3 t).const_mul 2)).const_mul y0
      refine this.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
      push_cast
      ring
    exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have hΓ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => Φ (c t)) (c' t * deriv Φ (c t)) t := by
    intro t ht
    have := (hd _ (hcU t ht)).comp_of_eq t (hcd t) rfl
    simpa [Function.comp_def, mul_comm] using this
  have hdc : ContinuousOn (deriv Φ) U := (hΦ.deriv hU).continuousOn
  have hΓ'c : ContinuousOn (fun t => c' t * deriv Φ (c t)) (Icc 0 1) :=
    hc'c.continuousOn.mul (hdc.comp hcc.continuousOn hcU)
  set θ : ℝ → ℝ := fun t => Θ (c t) + (c' t).arg with hθdef
  have hargc : Continuous fun t => (c' t).arg := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (continuousAt_arg (c'slit t)).comp hc'c.continuousAt
  have hθc : ContinuousOn θ (Ioo 0 1) := (hΘ.comp hcc.continuousOn hmid).add hargc.continuousOn
  have hθlift : ∀ t ∈ Ioo (0 : ℝ) 1,
      (‖c' t * deriv Φ (c t)‖ : ℂ) * exp (θ t * I) = c' t * deriv Φ (c t) := by
    intro t ht
    have h1 := hlift _ (hmid t ht).1 (hmid t ht).2
    have h2 := norm_mul_exp_arg_mul_I (c' t)
    have e : (θ t : ℂ) * I = (c' t).arg * I + Θ (c t) * I := by
      simp only [hθdef, ofReal_add]
      ring
    rw [norm_mul, ofReal_mul, e, exp_add, mul_mul_mul_comm, h2, h1]
  -- the direction along the path
  set Γ' : ℝ → ℂ := fun t => c' t * deriv Φ (c t) with hΓ'
  have hΓ'ne : ∀ t ∈ Icc (0 : ℝ) 1, Γ' t ≠ 0 := fun t ht => mul_ne_zero (c'ne t) (hne _ (hcU t ht))
  have end0 : 0 < (Γ' 0).re ∧ (Γ' 0).im = 0 := by
    simp only [hΓ', c'0, c0, re_ofReal_mul, im_ofReal_mul]
    exact ⟨mul_pos hs hL.1, by rw [hL.2, mul_zero]⟩
  have end1 : 0 < (Γ' 1).re ∧ (Γ' 1).im = 0 := by
    simp only [hΓ', c'1, c1, re_ofReal_mul, im_ofReal_mul]
    exact ⟨mul_pos hs hR.1, by rw [hR.2, mul_zero]⟩
  have a0 : (Γ' 0).arg = 0 := arg_eq_zero_iff.2 ⟨end0.1.le, end0.2⟩
  have a1 : (Γ' 1).arg = 0 := arg_eq_zero_iff.2 ⟨end1.1.le, end1.2⟩
  -- the argument has limits at both ends, multiples of `2π`
  have lim : ∀ (x : ℝ) (l : Filter ℝ) [l.NeBot], l ≤ nhdsWithin x (Icc 0 1) → l ≤ nhds x → x ∈ Icc (0 : ℝ) 1 →
      (Γ' x).arg = 0 → 0 < (Γ' x).re → (Γ' x).im = 0 → Ioo (0 : ℝ) 1 ∈ l →
      ∃ n : ℤ, Filter.Tendsto θ l (nhds (n * (2 * π))) := by
    intro x l _ hl hlx hx ha hre him hJ
    have hslit : Γ' x ∈ slitPlane := Or.inl hre
    have hat : Filter.Tendsto (fun t => (Γ' t).arg) l (nhds 0) := by
      rw [← ha]
      exact (continuousAt_arg hslit).tendsto.comp ((hΓ'c x hx).mono_left hl)
    have hsl : ∀ᶠ t in l, Γ' t ∈ slitPlane :=
      ((hΓ'c x hx).mono_left hl).eventually (isOpen_slitPlane.mem_nhds hslit)
    obtain ⟨V, hV1, hVs⟩ : ∃ V ∈ nhds x, ∀ t ∈ V ∩ Ioo (0 : ℝ) 1, Γ' t ∈ slitPlane := by
      have h1 : ∀ᶠ t in nhdsWithin x (Icc (0 : ℝ) 1), Γ' t ∈ slitPlane :=
        (hΓ'c x hx).eventually (isOpen_slitPlane.mem_nhds hslit)
      obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      exact ⟨V, hV, fun t ht => hsub ⟨ht.1, Ioo_subset_Icc_self ht.2⟩⟩
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 hV1
    set J := Metric.ball x e ∩ Ioo (0 : ℝ) 1 with hJdef
    have hJc : Convex ℝ J := (convex_ball x e).inter (convex_Ioo 0 1)
    have hJm : J ∈ l := Filter.inter_mem (hlx (Metric.ball_mem_nhds x he)) hJ
    have hJs : ∀ t ∈ J, Γ' t ∈ slitPlane := fun t ht => hVs t ⟨hball ht.1, ht.2⟩
    have hac : ContinuousOn (fun t => (((Γ' t).arg : ℝ) : ℂ)) J := by
      refine continuous_ofReal.comp_continuousOn fun t ht => ?_
      exact (continuousAt_arg (hJs t ht)).comp_continuousWithinAt
        ((hΓ'c t (Ioo_subset_Icc_self ht.2)).mono (fun s hs => Ioo_subset_Icc_self hs.2))
    have := arg_limit (θ := θ) (u := fun t => (((Γ' t).arg : ℝ) : ℂ)) (l := l) (x := x) one_pos hJc hJm
      (hθc.mono inter_subset_right) hac (fun t ht => by
        have h1 := hθlift t ht.2
        have h2 := norm_mul_exp_arg_mul_I (Γ' t)
        have h3 : (‖Γ' t‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hΓ'ne t (Ioo_subset_Icc_self ht.2)))
        exact mul_left_cancel₀ h3 (h1.trans h2.symm)) (c := 0) (by simpa using hat)
      (by simp) (fun t _ => ofReal_im _)
    simpa using this
  have l0 : ∃ n : ℤ, Filter.Tendsto θ (nhdsWithin 0 (Ioi 0)) (nhds (n * (2 * π))) :=
    lim 0 _ (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)) nhdsWithin_le_nhds ⟨le_rfl, zero_le_one⟩ a0 end0.1 end0.2
      (Ioo_mem_nhdsGT one_pos)
  have l1 : ∃ n : ℤ, Filter.Tendsto θ (nhdsWithin 1 (Iio 1)) (nhds (n * (2 * π))) :=
    lim 1 _ (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_pos)) nhdsWithin_le_nhds ⟨zero_le_one, le_rfl⟩ a1 end1.1 end1.2
      (Ioo_mem_nhdsLT one_pos)
  obtain ⟨n0, l0⟩ := l0
  obtain ⟨n1, l1⟩ := l1
  -- at the outer end the limit is `0`
  have l1' : Filter.Tendsto θ (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h1 : Filter.Tendsto c (nhdsWithin 1 (Iio 1)) (nhdsWithin (s : ℂ) T) := by
      refine tendsto_nhdsWithin_iff.2 ⟨c1 ▸ hcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using hmid t ht
    have h2 : Filter.Tendsto (fun t => (c' t).arg) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have : (c' 1).arg = 0 := by rw [c'1]; exact arg_ofReal_of_nonneg hs.le
      exact this ▸ hargc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hθdef] using (h0.comp h1).add h2
  set θb := extendFrom (Ioo (0 : ℝ) 1) θ with hθb
  have hθbc : ContinuousOn θb (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hθc l0 l1'
  have hb0 : θb 0 = n0 * (2 * π) := eq_lim_at_left_extendFrom_Ioo one_pos l0
  have hb1 : θb 1 = 0 := eq_lim_at_right_extendFrom_Ioo one_pos l1'
  have hbm : ∀ t ∈ Ioo (0 : ℝ) 1, θb t = θ t := fun t ht =>
    extendFrom_extends hθc t ht
  have hblift : ∀ t ∈ Icc (0 : ℝ) 1, (‖Γ' t‖ : ℂ) * exp (θb t * I) = Γ' t := by
    intro t ht
    have key : ∀ x : ℝ, (‖Γ' x‖ : ℂ) = Γ' x → ∀ n : ℤ,
        (‖Γ' x‖ : ℂ) * exp (((n * (2 * π) : ℝ) : ℂ) * I) = Γ' x := by
      intro x hx n
      have : (((n * (2 * π) : ℝ) : ℂ)) * I = n * (2 * π * I) := by push_cast; ring
      rw [this, exp_int_mul_two_pi_mul_I, mul_one, hx]
    have pos : ∀ x : ℝ, 0 < (Γ' x).re → (Γ' x).im = 0 → (‖Γ' x‖ : ℂ) = Γ' x := by
      intro x hre him
      apply Complex.ext
      · rw [ofReal_re, eq_comm, re_eq_norm]
        exact ⟨hre.le, him.symm⟩
      · rw [ofReal_im, him]
    rcases ht.1.lt_or_eq with h | h
    · rcases ht.2.lt_or_eq with h' | h'
      · rw [hbm t ⟨h, h'⟩]
        exact hθlift t ⟨h, h'⟩
      · rw [h', hb1]
        simpa using key 1 (pos 1 end1.1 end1.2) 0
    · rw [← h, hb0]
      exact key 0 (pos 0 end0.1 end0.2) n0
  have re0 : (Φ (c 0)).re = 0 := by rw [c0]; exact hleft.self_of_nhds
  have re1 : (Φ (c 1)).re = S := by rw [c1]; simpa using houter.self_of_nhds
  have hS : 0 < S := by
    have h := hmaps _ (hmid (1 / 2) (by norm_num)).1 (hmid (1 / 2) (by norm_num)).2
    exact h.1.trans h.2
  have key := crossing_turning (Γ := fun t => Φ (c t)) (Γ' := Γ') (θ := θb)
    (fun t ht => (hΓ t ht).hasDerivWithinAt) hΓ'c hΓ'ne
    (by
      intro a ha b hb hab
      have cls : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
        rcases ht.1.lt_or_eq with h | h
        · rcases ht.2.lt_or_eq with h' | h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)
          · exact Or.inr (Or.inl h')
        · exact Or.inl h.symm
      have inner : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (Φ (c t)).re ∧ (Φ (c t)).re < S := fun t h =>
        hmaps _ (hmid t h).1 (hmid t h).2
      have hab' : (Φ (c a)).re = (Φ (c b)).re := congrArg re hab
      rcases cls a ha with h | h | h <;> rcases cls b hb with k | k | k
      · rw [h, k]
      · rw [h, k, re0, re1] at hab'; exact absurd hab' hS.ne
      · rw [h, re0] at hab'; exact absurd hab' (inner b k).1.ne
      · rw [h, k, re0, re1] at hab'; exact absurd hab' hS.ne'
      · rw [h, k]
      · rw [h, re1] at hab'; exact absurd hab' (inner b k).2.ne'
      · rw [k, re0] at hab'; exact absurd hab' (inner a h).1.ne'
      · rw [k, re1] at hab'; exact absurd hab' (inner a h).2.ne
      · have h1 := hinj (hmid a h) (hmid b k) hab
        have h2 := congrArg re h1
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
    end0.1 end1.1 hθbc hblift
  rw [a0, a1, sub_self, hb0, hb1, zero_sub, neg_eq_zero] at key
  have hn0 : (n0 : ℝ) * (2 * π) = 0 := key
  -- near `i y0` the argument differs from the principal one by a constant, which is `0` along the path
  have hslit : deriv Φ (y0 * I) ∈ slitPlane := Or.inl hL.1
  have hdca : ContinuousAt (deriv Φ) (y0 * I) := hdc.continuousAt (hU.mem_nhds hy0)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hU.mem_nhds hy0) (hdca.eventually (isOpen_slitPlane.mem_nhds hslit)))
  set V := Metric.ball ((y0 : ℂ) * I) e ∩ T with hVdef
  have hTc : Convex ℝ T := by
    have : T = reLm ⁻¹' Ioo 0 s := rfl
    rw [this]
    exact (convex_Ioo (0 : ℝ) s).linear_preimage reLm
  have hVc : Convex ℝ V := (convex_ball _ _).inter hTc
  set f : ℂ → ℂ := fun z => ((Θ z - (deriv Φ z).arg : ℝ) : ℂ) * I with hf
  have hfc : ContinuousOn f V := by
    refine (continuous_ofReal.comp_continuousOn ((hΘ.mono inter_subset_right).sub fun z hz => ?_)).mul
      continuousOn_const
    exact (continuousAt_arg (hball hz.1).2).comp_continuousWithinAt
      (hdc.continuousAt (hU.mem_nhds (hball hz.1).1)).continuousWithinAt
  have hf1 : ∀ z ∈ V, exp (f z) = 1 := by
    intro z hz
    have h1 := hlift z hz.2.1 hz.2.2
    have h2 := norm_mul_exp_arg_mul_I (deriv Φ z)
    have h3 : (‖deriv Φ z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _ (hball hz.1).1))
    have h4 := mul_left_cancel₀ h3 (h1.trans h2.symm)
    simp only [hf, ofReal_sub, sub_mul, exp_sub, h4, div_self (exp_ne_zero _)]
  have hpath : Filter.Tendsto c (nhdsWithin 0 (Ioi 0)) (nhds ((y0 : ℂ) * I)) :=
    c0 ▸ hcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), c t ∈ V ∧ t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hpath.eventually_mem (Metric.ball_mem_nhds _ he), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with t h1 h2 using ⟨⟨h1, hmid t h2⟩, h2⟩
  obtain ⟨t1, ht1, -⟩ := hev.exists
  have hlim : Filter.Tendsto (fun t => Θ (c t) - (deriv Φ (c t)).arg) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t => (c' t).arg) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have e : (c' 0).arg = 0 := by rw [c'0]; exact arg_ofReal_of_nonneg hs.le
      have := (hargc.tendsto 0).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      rwa [e] at this
    have h2 : Filter.Tendsto (fun t => (deriv Φ (c t)).arg) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h3 : (deriv Φ (y0 * I)).arg = 0 := arg_eq_zero_iff.2 ⟨hL.1.le, hL.2⟩
      have := (continuousAt_arg hslit).tendsto.comp (hdca.tendsto.comp hpath)
      rwa [h3] at this
    have := ((l0.sub h1).sub h2)
    rw [hn0, sub_zero, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hθdef, add_sub_cancel_right]
  have hconst : ∀ z ∈ V, Θ z - (deriv Φ z).arg = Θ (c t1) - (deriv Φ (c t1)).arg := by
    intro z hz
    have := eq_of_exp_eq_one_convex hVc hfc hf1 ht1 hz
    simp only [hf] at this
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have hzero : Θ (c t1) - (deriv Φ (c t1)).arg = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [hev] with t ht
    exact (hconst _ ht.1).symm
  have hVm : V ∈ nhdsWithin ((y0 : ℂ) * I) T :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ he)) self_mem_nhdsWithin
  filter_upwards [hVm] with z hz
  have := hconst z hz
  rw [hzero, sub_eq_zero] at this
  exact this

end IGBlueprint.Lib.N79_1
