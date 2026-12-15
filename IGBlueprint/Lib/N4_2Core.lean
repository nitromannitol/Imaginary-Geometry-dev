import IGBlueprint.Lib.N4_2
import IGBlueprint.Lib.N4_2Reflect

/-! Helpers for node 4.2: the argument computation of the printed proof in plane coordinates.

`core` takes a univalent holomorphic `f` on an open `U` in the upper half plane, real increasing
collars at two real points `p ≠ q`, and a simple curve `γ` from `p` to `q` through `U`; for a
continuous lift `a` of `arg f'(γ)` pinned at `a 1 = 0` it computes `a 0` as in IG.tex 1593-1608
(divided difference on the square, edges `(p,p) → (q,p) → (q,q)`). -/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N4_2

lemma argOf_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    IGBlueprint.ArgOf (arg u - arg v) (u / v) := by
  refine ⟨div_ne_zero hu hv, ?_⟩
  have hu' := norm_mul_exp_arg_mul_I u
  have hv' := norm_mul_exp_arg_mul_I v
  have key : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * exp (((arg u - arg v : ℝ) : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, ofReal_div]
    conv_lhs => rw [← hu', ← hv']
    rw [mul_div_mul_comm]
  rw [norm_div, IGBlueprint.cis]
  exact key

lemma argOf_arg {u : ℂ} (hu : u ≠ 0) : IGBlueprint.ArgOf (arg u) u := by
  simpa using argOf_div hu one_ne_zero

lemma arg_div_of_upper {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 < v.im) (hu0 : u ≠ 0) :
    arg (u / v) = arg u - arg v := by
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_im] at hv; exact lt_irrefl _ hv
  obtain ⟨hne, hk⟩ := argOf_div hu0 hv0
  have hθ : arg u - arg v ∈ Ioc (-π) π := by
    have h1 := arg_nonneg_iff.2 hu
    have h2 := arg_nonneg_iff.2 hv.le
    have h3 := arg_le_pi u
    have h4 : arg v < π := arg_lt_pi_iff.2 (Or.inr hv.ne')
    constructor <;> linarith
  have hr : 0 < ‖u / v‖ := norm_pos_iff.2 hne
  conv_lhs => rw [hk]
  rw [IGBlueprint.cis, exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr hθ

lemma arg_eq_zero_of_pos {z : ℂ} (him : z.im = 0) (hre : 0 < z.re) : arg z = 0 := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [this, arg_ofReal_of_nonneg hre.le]

lemma continuousWithinAt_arg_upper {z : ℂ} (hz : z ≠ 0) (him : 0 ≤ z.im) :
    ContinuousWithinAt arg {w : ℂ | 0 ≤ w.im} z := by
  by_cases hs : z ∈ slitPlane
  · exact (continuousAt_arg hs).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 :=
      lt_of_le_of_ne hs.1 fun h => hz (Complex.ext (by simpa using h) (by simpa using hs.2))
    exact continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2

lemma argOf_Icc_of_Ioo {A : ℝ → ℂ} {a : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 1))
    (ha : ContinuousOn a (Icc 0 1)) (hA0 : ∀ t ∈ Icc (0 : ℝ) 1, A t ≠ 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (A t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (A t) := by
  have hc : Continuous IGBlueprint.cis := by unfold IGBlueprint.cis; fun_prop
  have heq : EqOn A (fun t => (‖A t‖ : ℂ) * IGBlueprint.cis (a t)) (Icc 0 1) := by
    refine EqOn.of_subset_closure (fun t ht => (h t ht).2) hA ?_ Ioo_subset_Icc_self ?_
    · exact (continuous_ofReal.comp_continuousOn hA.norm).mul (hc.comp_continuousOn ha)
    · rw [closure_Ioo zero_ne_one]
  exact fun t ht => ⟨hA0 t ht, heq ht⟩

/-- An edge of the square: the lift `arg N - arg D` of `R = N / D`, where `N, D` vanish only at
the corner `t0`, have nonnegative imaginary parts, and `R t0` is a positive real. -/
lemma edge (N D R : ℝ → ℂ) (t0 : ℝ)
    (hN : ContinuousOn N (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hR : ContinuousOn R (Icc 0 1)) (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hN0 : N t0 = 0) (hD0 : D t0 = 0)
    (hNne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t0 → N t ≠ 0)
    (hDne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t0 → D t ≠ 0)
    (hNim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (N t).im) (hDim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (D t).im)
    (hRe : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t0 → R t = N t / D t)
    (hRt0 : (R t0).im = 0 ∧ 0 < (R t0).re)
    (hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t0, t ≠ t0 → 0 < (D t).im) :
    ContinuousOn (fun t => arg (N t) - arg (D t)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IGBlueprint.ArgOf (arg (N t) - arg (D t)) (R t) := by
  have hE0 : arg (N t0) - arg (D t0) = 0 := by rw [hN0, hD0, sub_self]
  have hR0 : R t0 ≠ 0 := fun h => by rw [h] at hRt0; simp at hRt0
  have harg0 : arg (R t0) = 0 := arg_eq_zero_of_pos hRt0.1 hRt0.2
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases htt : t = t0
    · subst htt
      have hc : ContinuousWithinAt (fun s => arg (R s)) (Icc 0 1) t :=
        (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hRt0.2))).comp_continuousWithinAt (hR t ht)
      refine hc.congr_of_eventuallyEq ?_ (by show arg (N t) - arg (D t) = arg (R t); rw [hE0, harg0])
      filter_upwards [hnear, self_mem_nhdsWithin] with s hs hs'
      by_cases hst : s = t
      · subst hst
        rw [hE0, harg0]
      · rw [hRe s hs' hst, arg_div_of_upper (hNim s hs') (hs hst) (hNne s hs' hst)]
    · have h1 : ContinuousWithinAt (fun s => arg (N s)) (Icc 0 1) t :=
        (continuousWithinAt_arg_upper (hNne t ht htt) (hNim t ht)).comp (hN t ht)
          (fun s hs => hNim s hs)
      have h2 : ContinuousWithinAt (fun s => arg (D s)) (Icc 0 1) t :=
        (continuousWithinAt_arg_upper (hDne t ht htt) (hDim t ht)).comp (hD t ht)
          (fun s hs => hDim s hs)
      exact h1.sub h2
  · by_cases htt : t = t0
    · subst htt
      rw [hE0]
      have := argOf_arg hR0
      rwa [harg0] at this
    · rw [hRe t ht htt]
      exact argOf_div (hNne t ht htt) (hDne t ht htt)

lemma final_arith (A B x y a0 : ℝ) (hxy : x ≠ y) (hAB : A ≠ B)
    (h : a0 = (arg ((A : ℂ) - B) - arg ((x : ℂ) - y)) - (arg ((B : ℂ) - A) - arg ((y : ℂ) - x))) :
    (0 < (y - x) * (B - A) → a0 = 0) ∧ ((y - x) * (B - A) < 0 → |a0| = 2 * π) := by
  have arg_r : ∀ u : ℝ, arg (u : ℂ) = if u < 0 then π else 0 := by
    intro u
    split_ifs with h1
    · exact arg_ofReal_of_neg h1
    · exact arg_ofReal_of_nonneg (not_lt.1 h1)
  rw [← ofReal_sub, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, arg_r, arg_r, arg_r, arg_r] at h
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hAB with h2 | h2
  · rw [if_pos (show A - B < 0 by linarith), if_pos (show x - y < 0 by linarith),
      if_neg (show ¬ B - A < 0 by linarith), if_neg (show ¬ y - x < 0 by linarith)] at h
    exact ⟨fun _ => by linarith,
      fun hr => absurd hr (not_lt.2 (mul_pos (by linarith) (by linarith)).le)⟩
  · rw [if_neg (show ¬ A - B < 0 by linarith), if_pos (show x - y < 0 by linarith),
      if_pos (show B - A < 0 by linarith), if_neg (show ¬ y - x < 0 by linarith)] at h
    refine ⟨fun hr => absurd hr (not_lt.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith)).le),
      fun _ => ?_⟩
    rw [h, abs_of_neg (by linarith)]
    ring
  · rw [if_pos (show A - B < 0 by linarith), if_neg (show ¬ x - y < 0 by linarith),
      if_neg (show ¬ B - A < 0 by linarith), if_pos (show y - x < 0 by linarith)] at h
    refine ⟨fun hr => absurd hr (not_lt.2 (mul_neg_of_neg_of_pos (by linarith) (by linarith)).le),
      fun _ => ?_⟩
    rw [h, abs_of_pos (by linarith)]
    ring
  · rw [if_neg (show ¬ A - B < 0 by linarith), if_neg (show ¬ x - y < 0 by linarith),
      if_pos (show B - A < 0 by linarith), if_pos (show y - x < 0 by linarith)] at h
    exact ⟨fun _ => by linarith,
      fun hr => absurd hr (not_lt.2 (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le)⟩

/-- The argument computation of node 4.2 in plane coordinates. -/
theorem core (f : ℂ → ℂ) (γ : ℝ → ℂ) (U : Set ℂ) (p q δ : ℝ) (a : ℝ → ℝ)
    (hU : IsOpen U) (hUH : ∀ z ∈ U, 0 < z.im) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hmap : ∀ z ∈ U, 0 < (f z).im)
    (hδ : 0 < δ) (hpq : 2 * δ ≤ |q - p|)
    (hpU : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → z ∈ U)
    (hqU : ∀ z ∈ ball (q : ℂ) δ, 0 < z.im → z ∈ U)
    (hpc : ContinuousOn f (ball (p : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hqc : ContinuousOn f (ball (q : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hpr : ∀ t ∈ Ioo (p - δ) (p + δ), (f t).im = 0)
    (hqr : ∀ t ∈ Ioo (q - δ) (q + δ), (f t).im = 0)
    (hpm : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (p - δ) (p + δ)))
    (hqm : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (q - δ) (q + δ)))
    (hγc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hγU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U) (hγinj : InjOn γ (Icc 0 1))
    (ha : ContinuousOn a (Icc 0 1)) (hn : a 1 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (deriv f (γ t))) :
    (0 < (q - p) * ((f q).re - (f p).re) → a 0 = 0) ∧
      ((q - p) * ((f q).re - (f p).re) < 0 → |a 0| = 2 * π) := by
  by_cases hfr : (f q).re = (f p).re
  · rw [hfr, sub_self, mul_zero]
    exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have ofReal_mem : ∀ x t : ℝ, t ∈ Ioo (x - δ) (x + δ) → (t : ℂ) ∈ ball (x : ℂ) δ := by
    intro x t ht
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have re_mem : ∀ (x : ℝ) (z : ℂ), z ∈ ball (x : ℂ) δ → z.re ∈ Ioo (x - δ) (x + δ) := by
    intro x z hz
    rw [mem_ball, Complex.dist_eq] at hz
    have h1 := abs_re_le_norm (z - x)
    rw [sub_re, ofReal_re] at h1
    have h2 := lt_of_le_of_lt h1 hz
    rw [abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  have real_eq : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h =>
    Complex.ext (by simp) (by simp [h])
  have hp_mem : (p : ℂ) ∈ ball (p : ℂ) δ := mem_ball_self hδ
  have hq_mem : (q : ℂ) ∈ ball (q : ℂ) δ := mem_ball_self hδ
  have hdisj : ∀ z ∈ ball (p : ℂ) δ, z ∉ ball (q : ℂ) δ := by
    intro z hzp hzq
    rw [mem_ball] at hzp hzq
    have h1 : dist (p : ℂ) (q : ℂ) < 2 * δ := by
      calc dist (p : ℂ) (q : ℂ) ≤ dist z p + dist z q := dist_triangle_left _ _ _
        _ < 2 * δ := by linarith
    rw [Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    linarith
  have hpq_ne : p ≠ q := by
    intro h
    rw [h, sub_self, abs_zero] at hpq
    linarith
  -- reflection at both ends
  have hreal : ∀ x : ℝ, (∀ t ∈ Ioo (x - δ) (x + δ), (f t).im = 0) →
      ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0 := by
    intro x hx z hz hz0
    rw [real_eq z hz0]
    exact hx _ (re_mem x z hz)
  obtain ⟨gp, hgpd, hgpf⟩ := reflection f p δ hpc
    (hf.mono fun z hz => hpU z hz.1 hz.2) (hreal p hpr)
  obtain ⟨gq, hgqd, hgqf⟩ := reflection f q δ hqc
    (hf.mono fun z hz => hqU z hz.1 hz.2) (hreal q hqr)
  have hpos : ∀ (x : ℝ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (x : ℂ) δ) →
      (∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → g z = f z) →
      (∀ z ∈ ball (x : ℂ) δ, 0 < z.im → z ∈ U) →
      (∀ t ∈ Ioo (x - δ) (x + δ), (f t).im = 0) →
      StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (x - δ) (x + δ)) →
      (deriv g x).im = 0 ∧ 0 < (deriv g x).re := by
    intro x g hgd hgf hxU hxr hxm
    refine deriv_pos_of_upper g x δ hδ hgd (fun z hz him => ?_) (fun t ht => ?_) ?_
    · rw [hgf z hz him.le]
      exact hmap z (hxU z hz him)
    · rw [hgf _ (ofReal_mem x t ht) (by simp)]
      exact hxr t ht
    · intro s hs t ht hst
      have e1 := hgf _ (ofReal_mem x s hs) (by simp)
      have e2 := hgf _ (ofReal_mem x t ht) (by simp)
      show (g s).re < (g t).re
      rw [e1, e2]
      exact hxm hs ht hst
  obtain ⟨hgp_im, hgp_re⟩ := hpos p gp hgpd hgpf hpU hpr hpm
  obtain ⟨hgq_im, hgq_re⟩ := hpos q gq hgqd hgqf hqU hqr hqm
  -- the glued holomorphic function
  let G : ℂ → ℂ := fun z =>
    if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z
  have hGp : ∀ z ∈ ball (p : ℂ) δ, G z = gp z := fun z hz => if_pos hz
  have hGq : ∀ z ∈ ball (q : ℂ) δ, G z = gq z := fun z hz => by
    show (if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z) = gq z
    rw [if_neg (fun h => hdisj z h hz), if_pos hz]
  have hGU : ∀ z ∈ U, G z = f z := by
    intro z hz
    by_cases h1 : z ∈ ball (p : ℂ) δ
    · rw [hGp z h1]
      exact hgpf z h1 (hUH z hz).le
    by_cases h2 : z ∈ ball (q : ℂ) δ
    · rw [hGq z h2]
      exact hgqf z h2 (hUH z hz).le
    show (if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z) = f z
    rw [if_neg h1, if_neg h2]
  have hVo : IsOpen (U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ) :=
    (hU.union isOpen_ball).union isOpen_ball
  have hGd : DifferentiableOn ℂ G (U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases hz with (hzU | hzp) | hzq
    · refine (hf.differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hzU] with w hw using hGU w hw
    · refine (hgpd.differentiableAt (isOpen_ball.mem_nhds hzp)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzp] with w hw using hGp w hw
    · refine (hgqd.differentiableAt (isOpen_ball.mem_nhds hzq)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzq] with w hw using hGq w hw
  -- the curve
  have hfp : (f p).im = 0 := hpr p ⟨by linarith, by linarith⟩
  have hfq : (f q).im = 0 := hqr q ⟨by linarith, by linarith⟩
  have hGpp : G p = f p := by rw [hGp p hp_mem]; exact hgpf p hp_mem (by simp)
  have hGqq : G q = f q := by rw [hGq q hq_mem]; exact hgqf q hq_mem (by simp)
  have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · rw [hγ0]; exact Or.inl (Or.inr hp_mem)
    · rw [hγ1]; exact Or.inr hq_mem
    · exact Or.inl (Or.inl (hγU t h))
  have hGγ : ∀ t ∈ Icc (0 : ℝ) 1, G (γ t) = f (γ t) := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · rw [hγ0, hGpp]
    · rw [hγ1, hGqq]
    · exact hGU _ (hγU t h)
  have hfγc : ContinuousOn (fun t => f (γ t)) (Icc 0 1) :=
    (hGd.continuousOn.comp hγc hγV).congr fun t ht => (hGγ t ht).symm
  have himf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f (γ t)).im := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · simp [hγ0, hfp]
    · simp [hγ1, hfq]
    · exact (hmap _ (hγU t h)).le
  have himγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · simp [hγ0]
    · simp [hγ1]
    · exact (hUH _ (hγU t h)).le
  have hfpq : f p ≠ f q := fun h => hfr (by rw [h])
  have hfγinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f (γ s) = f (γ t) → s = t := by
    intro s hs t ht h
    rcases hcases s hs with rfl | rfl | hs' <;> rcases hcases t ht with rfl | rfl | ht'
    · rfl
    · rw [hγ0, hγ1] at h; exact absurd h hfpq
    · rw [hγ0] at h
      have := hmap _ (hγU t ht')
      rw [← h, hfp] at this
      exact absurd this (lt_irrefl 0)
    · rw [hγ0, hγ1] at h; exact absurd h.symm hfpq
    · rfl
    · rw [hγ1] at h
      have := hmap _ (hγU t ht')
      rw [← h, hfq] at this
      exact absurd this (lt_irrefl 0)
    · rw [hγ0] at h
      have := hmap _ (hγU s hs')
      rw [h, hfp] at this
      exact absurd this (lt_irrefl 0)
    · rw [hγ1] at h
      have := hmap _ (hγU s hs')
      rw [h, hfq] at this
      exact absurd this (lt_irrefl 0)
    · exact hγinj hs ht (hinj (hγU s hs') (hγU t ht') h)
  -- the divided difference on the square
  let Q : ℝ × ℝ → ℂ := fun x => dd G (γ x.1) (γ x.2)
  have hQc : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => (γ x.1, γ x.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hγc.comp continuousOn_fst fun x hx => hx.1).prodMk
        (hγc.comp continuousOn_snd fun x hx => hx.2)
    exact (continuousOn_dd hVo hGd).comp h1 fun x hx => ⟨hγV _ hx.1, hγV _ hx.2⟩
  have hQdiag : ∀ t, Q (t, t) = deriv G (γ t) := fun t => by
    show dd G (γ t) (γ t) = _
    rw [dd, if_pos rfl]
  have hQoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t →
      Q (s, t) = (f (γ s) - f (γ t)) / (γ s - γ t) := by
    intro s hs t ht hst
    show dd G (γ s) (γ t) = _
    rw [dd, if_neg (fun h => hst (hγinj hs ht h)), hGγ s hs, hGγ t ht]
  have hderU : ∀ t ∈ Ioo (0 : ℝ) 1, deriv G (γ t) = deriv f (γ t) := by
    intro t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds (hγU t ht)] with w hw using hGU w hw
  have hderp : deriv G p = deriv gp p := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds hp_mem] with w hw using hGp w hw
  have hderq : deriv G q = deriv gq q := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds hq_mem] with w hw using hGq w hw
  have hQ0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q x ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    by_cases hst : s = t
    · subst hst
      rw [hQdiag]
      rcases hcases s hs with rfl | rfl | h
      · rw [hγ0, hderp]
        intro h0
        rw [h0] at hgp_re
        simp at hgp_re
      · rw [hγ1, hderq]
        intro h0
        rw [h0] at hgq_re
        simp at hgq_re
      · rw [hderU s h]
        exact (hd s h).1
    · rw [hQoff s hs t ht hst]
      exact div_ne_zero (sub_ne_zero.2 fun h => hst (hfγinj s hs t ht h))
        (sub_ne_zero.2 fun h => hst (hγinj hs ht h))
  -- the three lifts
  have hdiagc : ContinuousOn (fun t => Q (t, t)) (Icc 0 1) :=
    hQc.comp (continuousOn_id.prodMk continuousOn_id) fun t ht => ⟨ht, ht⟩
  have hαQ : ∀ t ∈ Icc (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (Q (t, t)) :=
    argOf_Icc_of_Ioo hdiagc ha (fun t ht => hQ0 _ ⟨ht, ht⟩) fun t ht => by
      rw [hQdiag, hderU t ht]
      exact hd t ht
  have hnear0 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), t ≠ 0 → 0 < (γ t - p).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht1 htt
    rw [sub_im, ofReal_im, sub_zero]
    exact hUH _ (hγU t ⟨lt_of_le_of_ne ht.1 (Ne.symm htt), ht1⟩)
  have hnear1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), t ≠ 1 → 0 < (γ t - q).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
      with t ht ht0 htt
    rw [sub_im, ofReal_im, sub_zero]
    exact hUH _ (hγU t ⟨ht0, lt_of_le_of_ne ht.2 htt⟩)
  have hβ := edge (fun s => f (γ s) - f p) (fun s => γ s - p) (fun s => Q (s, 0)) 0
    (hfγc.sub continuousOn_const) (hγc.sub continuousOn_const)
    (hQc.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, h0S⟩) h0S
    (by simp only [hγ0, sub_self]) (by simp only [hγ0, sub_self])
    (fun t ht htt => sub_ne_zero.2 fun h => htt (hfγinj t ht 0 h0S (by rw [hγ0]; exact h)))
    (fun t ht htt => sub_ne_zero.2 fun h => htt (hγinj ht h0S (by rw [hγ0]; exact h)))
    (fun t ht => by rw [sub_im, hfp, sub_zero]; exact himf t ht)
    (fun t ht => by rw [sub_im, ofReal_im, sub_zero]; exact himγ t ht)
    (fun t ht htt => by rw [hQoff t ht 0 h0S htt, hγ0])
    (by rw [hQdiag, hγ0, hderp]; exact ⟨hgp_im, hgp_re⟩) hnear0
  have hε := edge (fun t => f (γ t) - f q) (fun t => γ t - q) (fun t => Q (1, t)) 1
    (hfγc.sub continuousOn_const) (hγc.sub continuousOn_const)
    (hQc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨h1S, ht⟩) h1S
    (by simp only [hγ1, sub_self]) (by simp only [hγ1, sub_self])
    (fun t ht htt => sub_ne_zero.2 fun h => htt (hfγinj t ht 1 h1S (by rw [hγ1]; exact h)))
    (fun t ht htt => sub_ne_zero.2 fun h => htt (hγinj ht h1S (by rw [hγ1]; exact h)))
    (fun t ht => by rw [sub_im, hfq, sub_zero]; exact himf t ht)
    (fun t ht => by rw [sub_im, ofReal_im, sub_zero]; exact himγ t ht)
    (fun t ht htt => by
      rw [hQoff 1 h1S t ht (Ne.symm htt), hγ1, ← neg_sub (f (γ t)) (f q), ← neg_sub (γ t) (q : ℂ),
        neg_div_neg_eq])
    (by rw [hQdiag, hγ1, hderq]; exact ⟨hgq_im, hgq_re⟩) hnear1
  have key := square_increment_arg Q hQc hQ0 a _ _ ha hβ.1 hε.1 hαQ hβ.2 hε.2
  simp only [hγ0, hγ1, sub_self, arg_zero, hn] at key
  have hform : a 0 = (arg (((f p).re : ℂ) - (f q).re) - arg ((p : ℂ) - q)) -
      (arg (((f q).re : ℂ) - (f p).re) - arg ((q : ℂ) - p)) := by
    rw [← real_eq (f p) hfp, ← real_eq (f q) hfq]
    linarith
  exact final_arith (f p).re (f q).re p q (a 0) hpq_ne (Ne.symm hfr) hform

end IGBlueprint.Lib.N4_2
