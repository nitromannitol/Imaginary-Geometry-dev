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

end IGBlueprint.Lib.N79_1
