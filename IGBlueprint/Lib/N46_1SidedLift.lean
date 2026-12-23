import IGBlueprint.Meetings
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.Koebe

/-! Node 46.1: the sided secant lift of an injective function on the closed half disk, and its value
read as the change of the argument along one path of secants. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The continuous change of the argument of `g` on `[0,1]`. -/
def argChange (g : ℝ → ℂ) : ℝ :=
  limUnder atTop fun n : ℕ =>
    ∑ i ∈ Finset.range n, (g (((i : ℝ) + 1) / n) / g ((i : ℝ) / n)).arg

theorem argChange_eq {g : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (θ t) (g t)) : argChange g = θ 1 - θ 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hθ
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hstep : ∀ i ∈ Finset.range n, (g (((i : ℝ) + 1) / n) / g ((i : ℝ) / n)).arg
      = θ (((i + 1 : ℕ) : ℝ) / n) - θ ((i : ℝ) / n) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have e1 : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e1]
    have hx : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn0).2 (by linarith)⟩
    have hy : ((i : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn0).2 hi'⟩
    have hd : dist (((i : ℝ) + 1) / n) ((i : ℝ) / n) < δ := by
      rw [Real.dist_eq, show ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n by ring,
        abs_of_pos (by positivity)]
      refine lt_of_le_of_lt ?_ hN
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
    have hlt := hδ' _ hy _ hx hd
    rw [Real.dist_eq, abs_lt] at hlt
    obtain ⟨hgx, ex⟩ := h _ hx
    obtain ⟨hgy, ey⟩ := h _ hy
    set x : ℝ := (i : ℝ) / n
    set y : ℝ := ((i : ℝ) + 1) / n
    have hax : 0 < ‖g x‖ := norm_pos_iff.2 hgx
    have hay : 0 < ‖g y‖ := norm_pos_iff.2 hgy
    have e : g y / g x = ((‖g y‖ / ‖g x‖ : ℝ) : ℂ) * cis (θ y - θ x) := by
      rw [div_eq_iff hgx]
      set a := ‖g x‖
      set b := ‖g y‖
      have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hax.ne'
      rw [ex, ey]
      unfold cis
      rw [show ((θ y - θ x : ℝ) : ℂ) * Complex.I = θ y * Complex.I - θ x * Complex.I by
        push_cast; ring, Complex.exp_sub, Complex.ofReal_div]
      field_simp [Complex.exp_ne_zero]
    rw [e]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have := Complex.arg_mul_cos_add_sin_mul_I (div_pos hay hax)
      (show θ y - θ x ∈ Ioc (-π) π from ⟨hlt.1, hlt.2.le⟩)
    rwa [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun i : ℕ => θ ((i : ℝ) / n))]
  simp [hn0.ne']

theorem measurable_argChange {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℂ}
    (hg : ∀ t, Measurable fun ω => g ω t) : Measurable fun ω => argChange (g ω) := by
  refine (MeasureTheory.StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact Finset.measurable_sum _ fun i _ => Complex.measurable_arg.comp ((hg _).div (hg _))

/-- The point at time `t` of the segment from `a` to `z`. -/
def homPt (a z : ℂ) (t : ℝ) : ℂ := a + t * (z - a)

/-- The secant of `f` along the homothety towards `a`, completed by the derivative at time `0`. -/
def secPath (f : ℂ → ℂ) (a z w : ℂ) (t : ℝ) : ℂ :=
  if t = 0 then deriv f a else (f (homPt a w t) - f (homPt a z t)) / (homPt a w t - homPt a z t)

/-- A continuous function on a preconnected set whose exponentials are `1` and which vanishes
somewhere vanishes everywhere. -/
private theorem zero_of_cis_one {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {D : X → ℝ} (hc : ContinuousOn D s) (h1 : ∀ x ∈ s, cis (D x) = 1)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (h0 : D x = 0) : D y = 0 := by
  have hpi : ∀ u : ℝ, cis u = 1 → u = 0 ∨ 2 * π ≤ |u| := by
    intro u hu
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hu
    have e : u = k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    rcases eq_or_ne k 0 with rfl | hk0
    · left; simpa using e
    · right
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
      exact le_mul_of_one_le_left Real.two_pi_pos.le h1
  have hne : ∀ u : ℝ, |u| = π → cis u ≠ 1 := by
    intro u hu h
    rcases hpi u h with h | h
    · rw [h, abs_zero] at hu
      exact Real.pi_ne_zero hu.symm
    · rw [hu] at h
      linarith [Real.pi_pos]
  rcases hpi _ (h1 y hy) with h | h
  · exact h
  exfalso
  rcases le_or_gt 0 (D y) with h' | h'
  · rw [abs_of_nonneg h'] at h
    obtain ⟨z, hz, e⟩ := hs.intermediate_value hx hy hc
      (show π ∈ Icc (D x) (D y) from ⟨by rw [h0]; exact Real.pi_pos.le,
        by linarith [Real.pi_pos]⟩)
    exact hne _ (by rw [e, abs_of_pos Real.pi_pos]) (h1 z hz)
  · rw [abs_of_neg h'] at h
    obtain ⟨z, hz, e⟩ := hs.intermediate_value hy hx hc
      (show -π ∈ Icc (D y) (D x) from ⟨by linarith [Real.pi_pos],
        by rw [h0]; linarith [Real.pi_pos]⟩)
    exact hne _ (by rw [e, abs_neg, abs_of_pos Real.pi_pos]) (h1 z hz)

private theorem cis_sub_of_argOf {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    cis (x - y) = 1 := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using hx.1
  have e : cis x = cis y := mul_left_cancel₀ hz (hx.2.symm.trans hy.2)
  unfold cis at e ⊢
  rw [show ((x - y : ℝ) : ℂ) * Complex.I = x * Complex.I - y * Complex.I by push_cast; ring,
    Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]

/-- The lift exists, and every such lift reads `arg f'` plus the change of the argument of the
secant along the homothety. -/
theorem sided_lift {f : ℂ → ℂ} {r : ℚ} (hr : 0 < r) (hc : ContinuousOn f (closure (halfDisk r)))
    (hi : InjOn f (closure (halfDisk r))) (hd : DifferentiableOn ℂ f (halfDisk r)) :
    let a : ℂ := r/2*Complex.I
    (∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk r)) f L ∧
      Tendsto (L a) (𝓝[closure (halfDisk r) \ {a}] a) (𝓝 (deriv f a).arg)) ∧
    ∀ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk r)) f L →
      Tendsto (L a) (𝓝[closure (halfDisk r) \ {a}] a) (𝓝 (deriv f a).arg) →
      L (-(r : ℂ)/2) ((r : ℂ)/2) = (deriv f a).arg + argChange (secPath f a (-(r : ℂ)/2) ((r : ℂ)/2)) := by
  intro a
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set K : Set ℂ := closure (halfDisk r) with hKdef
  have hmem : ∀ z : ℂ, z ∈ halfDisk r ↔ 0 < z.im ∧ ‖z‖ < r := by
    intro z
    have e : halfDisk (r : ℝ) = {z : ℂ | 0 < z.im} ∩ ball 0 (r : ℝ) := rfl
    rw [e, mem_inter_iff, mem_ball_zero_iff]
    rfl
  have hopen : IsOpen (halfDisk (r : ℝ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hcon : Convex ℝ (halfDisk (r : ℝ)) :=
    (convex_halfSpace_im_gt 0).inter (convex_ball 0 _)
  have hKc : Convex ℝ K := hcon.closure
  have ea : a = ((r : ℝ) / 2 : ℝ) * Complex.I := by
    show (r : ℂ) / 2 * Complex.I = _
    push_cast
    ring
  have haim : a.im = (r : ℝ) / 2 := by rw [ea]; simp
  have hanorm : ‖a‖ = (r : ℝ) / 2 := by
    rw [ea, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have ha : a ∈ halfDisk (r : ℝ) := (hmem a).2 ⟨by rw [haim]; positivity, by rw [hanorm]; linarith⟩
  have haK : a ∈ K := subset_closure ha
  have hhom : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, homPt a z t ∈ K := by
    intro z hz t ht
    have := hKc.add_smul_sub_mem haK hz ht
    rwa [Complex.real_smul] at this
  set d : ℂ := deriv f a with hddef
  have hsd : HasStrictDerivAt f d a := (hd.analyticAt (hopen.mem_nhds ha)).hasStrictDerivAt
  have hd0 : d ≠ 0 := by
    let g : ℂ → ℂ := fun w => f (a + ((r : ℝ) / 4 : ℝ) * w)
    have hmap : MapsTo (fun w : ℂ => a + ((r : ℝ) / 4 : ℝ) * w) (ball 0 1) (halfDisk (r : ℝ)) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have hn : ‖(((r : ℝ) / 4 : ℝ) : ℂ) * w‖ < (r : ℝ) / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_lt_of_lt_one_right (by positivity) hw
      refine (hmem _).2 ⟨?_, ?_⟩
      · rw [Complex.add_im, haim]
        have := (Complex.abs_im_le_norm ((((r : ℝ) / 4 : ℝ) : ℂ) * w)).trans_lt hn
        rw [abs_lt] at this
        linarith [this.1]
      · refine (norm_add_le _ _).trans_lt ?_
        rw [hanorm]
        linarith
    have hgd : DifferentiableOn ℂ g (ball 0 1) :=
      hd.comp ((differentiable_const _).add (differentiable_id.const_mul _)).differentiableOn hmap
    have hgi : InjOn g (ball 0 1) := by
      intro x hx y hy e
      have := hi (subset_closure (hmap hx)) (subset_closure (hmap hy)) e
      have h4 : ((((r : ℝ) / 4 : ℝ)) : ℂ) ≠ 0 := by
        exact_mod_cast (show (r : ℝ) / 4 ≠ 0 by positivity)
      exact mul_left_cancel₀ h4 (add_left_cancel this)
    have h1 := Koebe.deriv_ne_zero hgd hgi (mem_ball_self one_pos)
    have h2 : HasDerivAt g (d * (((r : ℝ) / 4 : ℝ) : ℂ)) 0 := by
      have hlin : HasDerivAt (fun w : ℂ => a + (((r : ℝ) / 4 : ℝ) : ℂ) * w)
          (((r : ℝ) / 4 : ℝ) : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (((r : ℝ) / 4 : ℝ) : ℂ)).const_add a
      have hfa : HasDerivAt f d (a + (((r : ℝ) / 4 : ℝ) : ℂ) * 0) := by
        simpa using hsd.hasDerivAt
      exact hfa.comp (0 : ℂ) hlin
    rw [h2.deriv] at h1
    exact left_ne_zero_of_mul h1
  have hest : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ ball a δ, ∀ w ∈ ball a δ,
      ‖f w - f z - (w - z) * d‖ ≤ ε * ‖w - z‖ := by
    intro ε hε
    have := (hsd.hasStrictFDerivAt.isLittleO).def hε
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 this
    refine ⟨δ, hδ, fun z hz w hw => ?_⟩
    have hp : (w, z) ∈ ball (a, a) δ := by
      rw [← ball_prod_same]
      exact ⟨hw, hz⟩
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h (w, z) hp
  set S : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} with hSdef
  have hne : ∀ s : S, ∀ t : I, secPath f a s.1.1 s.1.2 t ≠ 0 := by
    intro s t
    unfold secPath
    split_ifs with h0
    · exact hd0
    have hne : homPt a s.1.2 t ≠ homPt a s.1.1 t := by
      intro e
      unfold homPt at e
      have := mul_left_cancel₀ (show ((t : ℝ) : ℂ) ≠ 0 by exact_mod_cast h0) (add_left_cancel e)
      exact s.2.2.2 (sub_left_inj.1 this).symm
    refine div_ne_zero (sub_ne_zero.2 fun e => hne ?_) (sub_ne_zero.2 hne)
    exact hi (hhom _ s.2.2.1 t t.2) (hhom _ s.2.1 t t.2) e
  have hcont : Continuous fun q : I × S => secPath f a q.2.1.1 q.2.1.2 q.1 := by
    have hh1 : Continuous fun q : I × S => homPt a q.2.1.1 q.1 := by unfold homPt; fun_prop
    have hh2 : Continuous fun q : I × S => homPt a q.2.1.2 q.1 := by unfold homPt; fun_prop
    refine continuous_iff_continuousAt.2 fun q0 => ?_
    by_cases h0 : (q0.1 : ℝ) = 0
    · have hv : secPath f a q0.2.1.1 q0.2.1.2 q0.1 = d := by
        unfold secPath; rw [if_pos h0]
      rw [ContinuousAt, hv, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hest (ε / 2) (half_pos hε)
      have e1 : homPt a q0.2.1.1 q0.1 = a := by unfold homPt; rw [h0]; simp
      have e2 : homPt a q0.2.1.2 q0.1 = a := by unfold homPt; rw [h0]; simp
      have h1 := (hh1.tendsto q0).eventually (ball_mem_nhds (homPt a q0.2.1.1 q0.1) hδ)
      have h2 := (hh2.tendsto q0).eventually (ball_mem_nhds (homPt a q0.2.1.2 q0.1) hδ)
      rw [e1] at h1
      rw [e2] at h2
      filter_upwards [h1, h2] with q hq1 hq2
      unfold secPath
      split_ifs with hq0
      · rw [← hddef, dist_self]
        exact hε
      have hne' : homPt a q.2.1.2 q.1 - homPt a q.2.1.1 q.1 ≠ 0 := by
        refine sub_ne_zero.2 fun e => ?_
        unfold homPt at e
        have := mul_left_cancel₀ (show ((q.1 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hq0)
          (add_left_cancel e)
        exact q.2.2.2.2 (sub_left_inj.1 this).symm
      have hb := h _ hq1 _ hq2
      set x := homPt a q.2.1.1 q.1
      set y := homPt a q.2.1.2 q.1
      rw [dist_eq_norm, show (f y - f x) / (y - x) - d = (f y - f x - (y - x) * d) / (y - x) by
        field_simp, norm_div, div_lt_iff₀ (norm_pos_iff.2 hne')]
      exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 hne'))
    · have hev : ∀ᶠ q : I × S in 𝓝 q0, (q.1 : ℝ) ≠ 0 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne h0
      have hf1 : Continuous fun q : I × S => f (homPt a q.2.1.1 q.1) :=
        hc.comp_continuous hh1 fun q => hhom _ q.2.2.1 _ q.1.2
      have hf2 : Continuous fun q : I × S => f (homPt a q.2.1.2 q.1) :=
        hc.comp_continuous hh2 fun q => hhom _ q.2.2.2.1 _ q.1.2
      have hden : homPt a q0.2.1.2 q0.1 - homPt a q0.2.1.1 q0.1 ≠ 0 := by
        refine sub_ne_zero.2 fun e => ?_
        unfold homPt at e
        have := mul_left_cancel₀ (show ((q0.1 : ℝ) : ℂ) ≠ 0 by exact_mod_cast h0)
          (add_left_cancel e)
        exact q0.2.2.2.2 (sub_left_inj.1 this).symm
      refine (((hf2.sub hf1).continuousAt (x := q0)).div ((hh2.sub hh1).continuousAt) hden).congr ?_
      filter_upwards [hev] with q hq
      unfold secPath
      rw [if_neg hq]
      rfl
  have cov := Complex.isCoveringMap_exp
  set H : C(I × S, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨secPath f a q.2.1.1 q.2.1.2 q.1, hne q.2 q.1⟩, hcont.subtype_mk _⟩ with hH
  set e0 : C(S, ℂ) := ContinuousMap.const S (Complex.log d) with he0
  have H0 : ∀ s : S, H (0, s) = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (e0 s) := by
    intro s
    refine Subtype.ext ?_
    show secPath f a s.1.1 s.1.2 ((0 : I) : ℝ) = Complex.exp (Complex.log d)
    rw [Complex.exp_log hd0]
    unfold secPath
    rw [if_pos (by simp)]
  set G := cov.liftHomotopy H e0 H0 with hGdef
  have hG : ∀ (t : I) (s : S), Complex.exp (G (t, s)) = secPath f a s.1.1 s.1.2 t := by
    intro t s
    exact congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H e0 H0) (t, s))
  have hG0 : ∀ s : S, G (0, s) = Complex.log d := fun s => cov.liftHomotopy_zero H e0 H0 s
  have hGarg : ∀ (t : I) (s : S), ArgOf (G (t, s)).im (secPath f a s.1.1 s.1.2 t) := by
    intro t s
    refine ⟨hne s t, ?_⟩
    rw [← hG t s, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  classical
  set L : ℂ → ℂ → ℝ := fun z w => if h : (z, w) ∈ S then (G (1, ⟨(z, w), h⟩)).im else 0 with hLdef
  have hLS : ∀ s : S, L s.1.1 s.1.2 = (G (1, s)).im := by
    intro s
    have h : (s.1.1, s.1.2) ∈ S := s.2
    simp only [hLdef, dif_pos h]
  have h1ne : ((1 : I) : ℝ) ≠ 0 := by simp
  have hsec1 : ∀ z w : ℂ, secPath f a z w 1 = (f w - f z) / (w - z) := by
    intro z w
    have e : ∀ x : ℂ, homPt a x 1 = x := fun x => by unfold homPt; push_cast; ring
    unfold secPath
    rw [if_neg one_ne_zero, e, e]
  have hLarg : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → ArgOf (L z w) ((f w - f z) / (w - z)) := by
    intro z hz w hw hzw
    have h := hGarg 1 ⟨(z, w), hz, hw, hzw⟩
    rw [show ((1 : I) : ℝ) = 1 from rfl, hsec1] at h
    rwa [hLS ⟨(z, w), hz, hw, hzw⟩]
  have hLc : ContinuousOn (Function.uncurry L) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : S.domRestrict (Function.uncurry L) = fun s : S => (G (1, s)).im := funext fun s => hLS s
    rw [e]
    exact Complex.continuous_im.comp (G.continuous.comp (continuous_const.prodMk continuous_id))
  have hLsym : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → L z w = L w z := by
    intro z hz w hw hzw
    set s : S := ⟨(z, w), hz, hw, hzw⟩ with hs
    set s' : S := ⟨(w, z), hw, hz, hzw.symm⟩ with hs'
    have hsw : ∀ t : I, secPath f a z w t = secPath f a w z t := by
      intro t
      unfold secPath
      split_ifs
      · rfl
      rw [← neg_sub (f (homPt a z t)), ← neg_sub (homPt a z t), neg_div_neg_eq]
    have e : (fun t : I => G (t, s)) = fun t : I => G (t, s') := by
      refine cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
        (G.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
      · funext t
        refine Subtype.ext ?_
        show Complex.exp (G (t, s)) = Complex.exp (G (t, s'))
        rw [hG, hG]
        exact hsw t
      · rw [hG0, hG0]
    exact (hLS s).trans ((congrArg Complex.im (congrFun e 1)).trans (hLS s').symm)
  have hLpair : PairLift K f L :=
    ⟨hLc, fun z hz w hw hzw => ⟨hLarg z hz w hw hzw, hLsym z hz w hw hzw⟩⟩
  have hLlim : Tendsto (L a) (𝓝[K \ {a}] a) (𝓝 d.arg) := by
    obtain ⟨δ, hδ, h⟩ := hest (‖d‖ / 2) (half_pos (norm_pos_iff.2 hd0))
    have hsl : ∀ w ∈ ball a δ, w ≠ a → ∀ t : I,
        secPath f a a w t / d ∈ Complex.slitPlane := by
      intro w hw hwa t
      have hclose : ‖secPath f a a w t - d‖ ≤ ‖d‖ / 2 := by
        unfold secPath
        split_ifs with h0
        · rw [← hddef, sub_self, norm_zero]
          positivity
        have e0 : homPt a a t = a := by unfold homPt; ring
        rw [e0]
        have hy : homPt a w t ∈ ball a δ := by
          have := (convex_ball a δ).add_smul_sub_mem (mem_ball_self hδ) hw t.2
          rwa [Complex.real_smul] at this
        have hne' : homPt a w t - a ≠ 0 := by
          unfold homPt
          rw [add_sub_cancel_left]
          exact mul_ne_zero (by exact_mod_cast h0) (sub_ne_zero.2 hwa)
        have hb := h a (mem_ball_self hδ) _ hy
        set y := homPt a w t
        rw [show (f y - f a) / (y - a) - d = (f y - f a - (y - a) * d) / (y - a) by field_simp,
          norm_div, div_le_iff₀ (norm_pos_iff.2 hne')]
        exact hb
      refine Or.inl ?_
      have h1 : ‖secPath f a a w t / d - 1‖ ≤ 1 / 2 := by
        rw [show secPath f a a w t / d - 1 = (secPath f a a w t - d) / d by field_simp,
          norm_div, div_le_iff₀ (norm_pos_iff.2 hd0)]
        linarith
      have h2 := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, Complex.one_re, abs_le] at h2
      linarith [h2.1]
    have hform : ∀ w ∈ K, w ∈ ball a δ → w ≠ a →
        L a w = d.arg + ((f w - f a) / (w - a) / d).arg := by
      intro w hwK hw hwa
      set s : S := ⟨(a, w), haK, hwK, hwa.symm⟩ with hs
      have hsec : Continuous fun t : I => secPath f a a w t :=
        hcont.comp (continuous_id.prodMk (continuous_const (y := s)))
      have hcand : Continuous fun t : I => Complex.log d + Complex.log (secPath f a a w t / d) :=
        continuous_const.add ((hsec.div_const d).clog (hsl w hw hwa))
      have e : (fun t : I => G (t, s))
          = fun t : I => Complex.log d + Complex.log (secPath f a a w t / d) := by
        refine cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
          hcand ?_ 0 ?_
        · funext t
          refine Subtype.ext ?_
          show Complex.exp (G (t, s)) = Complex.exp (_ + _)
          have h0 : secPath f a a w t / d ≠ 0 := Complex.slitPlane_ne_zero (hsl w hw hwa t)
          rw [hG, Complex.exp_add, Complex.exp_log hd0, Complex.exp_log h0, mul_div_cancel₀ _ hd0]
        · have h0 : secPath f a a w ((0 : I) : ℝ) = d := by
            unfold secPath; rw [if_pos (by simp), ← hddef]
          rw [hG0, h0, div_self hd0, Complex.log_one, add_zero]
      have h1 := congrArg Complex.im (congrFun e 1)
      rw [hLS s, h1, Complex.add_im, Complex.log_im, Complex.log_im,
        show ((1 : I) : ℝ) = 1 from rfl, hsec1]
    have hlim : Tendsto (fun w => d.arg + ((f w - f a) / (w - a) / d).arg) (𝓝[K \ {a}] a)
        (𝓝 d.arg) := by
      have hsl1 : Tendsto (fun w => (f w - f a) / (w - a) / d) (𝓝[K \ {a}] a) (𝓝 1) := by
        have hs := (hasDerivAt_iff_tendsto_slope.1 hsd.hasDerivAt).mono_left
          (nhdsWithin_mono a (show K \ {a} ⊆ {a}ᶜ from fun x hx => hx.2))
        have := hs.div_const d
        rw [div_self hd0] at this
        refine this.congr fun w => ?_
        rw [slope_def_field]
      have harg := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hsl1
      rw [Complex.arg_one] at harg
      simpa using harg.const_add d.arg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)] with w h1 h2
    exact (hform w h1.1 h2 h1.2).symm
  refine ⟨⟨L, hLpair, hLlim⟩, fun L' hL' hL'lim => ?_⟩
  have hzK : ∀ z : ℂ, z.im = 0 → ‖z‖ = (r : ℝ) / 2 → z ∈ K := by
    intro z hzim hzn
    have htend : Tendsto (fun t : ℝ => homPt a z t) (𝓝[<] 1) (𝓝 z) := by
      have h : Continuous fun t : ℝ => homPt a z t := by unfold homPt; fun_prop
      have e : homPt a z 1 = z := by unfold homPt; push_cast; ring
      have := h.tendsto 1
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    refine (hmem _).2 ⟨?_, ?_⟩
    · have e : (homPt a z t).im = (1 - t) * ((r : ℝ) / 2) := by
        unfold homPt
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hzim, haim]
        ring
      rw [e]
      exact mul_pos (by linarith [ht.2]) (by positivity)
    · have e : homPt a z t = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * z := by
        unfold homPt; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul ((1 - t : ℝ) : ℂ) a, norm_mul ((t : ℝ) : ℂ) z, hanorm, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), abs_of_pos ht.1, hzn]
      linarith
  set z : ℂ := -(r : ℂ) / 2 with hzdef
  set w : ℂ := (r : ℂ) / 2 with hwdef
  have ew : w = (((r : ℝ) / 2 : ℝ) : ℂ) := by rw [hwdef]; push_cast; ring
  have ez : z = ((-((r : ℝ) / 2) : ℝ) : ℂ) := by rw [hzdef]; push_cast; ring
  have hwK : w ∈ K := by
    refine hzK w (by rw [ew, Complex.ofReal_im]) ?_
    rw [ew, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hzK' : z ∈ K := by
    refine hzK z (by rw [ez, Complex.ofReal_im]) ?_
    rw [ez, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hzw : z ≠ w := by
    intro e
    rw [ez, ew, Complex.ofReal_inj] at e
    linarith
  -- every lift agrees with `L` near `a`
  have hnear : ∃ η > (0 : ℝ), ∀ x y : ℂ, ∀ m ∈ ball a η, ∀ h : ℂ, h ≠ 0 → ‖h‖ < η →
      x = m - h → y = m + h → L' x y = L x y := by
    obtain ⟨δ, hδ, h⟩ := hest (‖d‖ / 2) (half_pos (norm_pos_iff.2 hd0))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 hopen a ha
    set η := min δ ρ / 3 with hη
    have hη0 : 0 < η := by positivity
    have h2η : 2 * η < min δ ρ := by
      have : 0 < min δ ρ := lt_min hδ hρ
      rw [hη]; linarith
    set U : Set (ℂ × ℂ) := (fun q : ℂ × ℝ × ℝ =>
      (q.1 - (q.2.1 : ℂ) * cis q.2.2, q.1 + (q.2.1 : ℂ) * cis q.2.2)) ''
        (ball a η ×ˢ (Ioo 0 η ×ˢ univ)) with hU
    have hUc : IsPreconnected U := by
      refine IsPreconnected.image ?_ _ ?_
      · exact ((convex_ball a η).isPreconnected).prod
          (isPreconnected_Ioo.prod isPreconnected_univ)
      · refine Continuous.continuousOn ?_
        unfold cis
        fun_prop
    have hcis : ∀ θ : ℝ, ‖cis θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
    have hUS : ∀ p ∈ U, (p.1 ∈ K ∧ p.1 ∈ ball a δ) ∧ (p.2 ∈ K ∧ p.2 ∈ ball a δ) ∧ p.1 ≠ p.2 := by
      rintro p ⟨⟨m, s, θ⟩, ⟨hm, hs, -⟩, rfl⟩
      have hn : ‖(s : ℂ) * cis θ‖ < η := by
        rw [norm_mul, hcis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
        exact hs.2
      have hm' : ‖m - a‖ < η := by rwa [mem_ball, dist_eq_norm] at hm
      have hin : ∀ x : ℂ, ‖x - a‖ < 2 * η → x ∈ K ∧ x ∈ ball a δ := by
        intro x hx
        have hx' : ‖x - a‖ < min δ ρ := hx.trans h2η
        refine ⟨subset_closure (hρs ?_), ?_⟩
        · rw [mem_ball, dist_eq_norm]; exact hx'.trans_le (min_le_right _ _)
        · rw [mem_ball, dist_eq_norm]; exact hx'.trans_le (min_le_left _ _)
      refine ⟨hin _ ?_, hin _ ?_, ?_⟩
      · rw [show m - (s : ℂ) * cis θ - a = (m - a) - (s : ℂ) * cis θ by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [show m + (s : ℂ) * cis θ - a = (m - a) + (s : ℂ) * cis θ by ring]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · intro e
        have h0 : (s : ℂ) * cis θ = 0 := by linear_combination (-(1 : ℂ) / 2) * e
        exact mul_ne_zero (by exact_mod_cast hs.1.ne') (Complex.exp_ne_zero _) h0
    have hUmem : ∀ x y m v : ℂ, m ∈ ball a η → v ≠ 0 → ‖v‖ < η → x = m - v → y = m + v →
        (x, y) ∈ U := by
      intro x y m v hm hv hvn hx hy
      refine ⟨(m, ‖v‖, v.arg), ⟨hm, ⟨norm_pos_iff.2 hv, hvn⟩, mem_univ _⟩, ?_⟩
      have e : (‖v‖ : ℂ) * cis v.arg = v := Complex.norm_mul_exp_arg_mul_I v
      simp only [e, hx, hy]
    refine ⟨η, hη0, fun x y m hm v hv hvn hx hy => ?_⟩
    have hDc : ContinuousOn (fun p : ℂ × ℂ => L' p.1 p.2 - L p.1 p.2) U := by
      have hsub : U ⊆ S := fun p hp => ⟨(hUS p hp).1.1, (hUS p hp).2.1.1, (hUS p hp).2.2⟩
      exact (hL'.1.mono hsub).sub (hLc.mono hsub)
    have hD1 : ∀ p ∈ U, cis (L' p.1 p.2 - L p.1 p.2) = 1 := by
      intro p hp
      have h1 := (hUS p hp).1.1
      have h2 := (hUS p hp).2.1.1
      have h3 := (hUS p hp).2.2
      exact cis_sub_of_argOf (hL'.2 _ h1 _ h2 h3).1 (hLarg _ h1 _ h2 h3)
    -- a point `(a, w₀)` of `U` where the two lifts agree
    have hD0 : Tendsto (fun w => L' a w - L a w) (𝓝[K \ {a}] a) (𝓝 0) := by
      simpa using hL'lim.sub hLlim
    have hnb : (𝓝[K \ {a}] a).NeBot := by
      have h1 : 𝓝[K \ {a}] a = 𝓝[≠] a := by
        rw [diff_eq, nhdsWithin_inter_of_mem]
        exact mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (hopen.mem_nhds ha) subset_closure)
      rw [h1]
      infer_instance
    have hev : ∀ᶠ w₀ in 𝓝[K \ {a}] a, |L' a w₀ - L a w₀| < 2 * π ∧ w₀ ∈ ball a η ∧ w₀ ≠ a := by
      have h1 := Metric.tendsto_nhds.1 hD0 (2 * π) Real.two_pi_pos
      filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hη0),
        self_mem_nhdsWithin] with w₀ e1 e2 e3
      rw [Real.dist_eq, sub_zero] at e1
      exact ⟨e1, e2, e3.2⟩
    obtain ⟨w₀, hw1, hw2, hw3⟩ := hev.exists
    have hw2' : ‖w₀ - a‖ < η := by rwa [mem_ball, dist_eq_norm] at hw2
    have hmemU : (a, w₀) ∈ U := by
      have hhalf : ‖(w₀ - a) / 2‖ < η := by
        rw [norm_div, Complex.norm_two]
        linarith [norm_nonneg (w₀ - a)]
      refine hUmem a w₀ ((a + w₀) / 2) ((w₀ - a) / 2) ?_
        (div_ne_zero (sub_ne_zero.2 hw3) two_ne_zero) hhalf (by ring) (by ring)
      rw [mem_ball, dist_eq_norm, show (a + w₀) / 2 - a = (w₀ - a) / 2 by ring]
      exact hhalf
    have hw0 : L' a w₀ - L a w₀ = 0 := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hD1 _ hmemU)
      have e : L' a w₀ - L a w₀ = k * (2 * π) := by
        have := congrArg Complex.im hk
        simpa using this
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using e
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [e, abs_mul, abs_of_pos Real.two_pi_pos] at hw1
      exact absurd hw1 (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le h1))
    have := zero_of_cis_one hUc hDc hD1 hmemU (hUmem x y m v hm hv hvn hx hy) hw0
    exact sub_eq_zero.1 this
  -- along the homothety the difference stays zero
  have huniq : L' z w = L z w := by
    obtain ⟨η, hη, h⟩ := hnear
    set D : ℝ → ℝ := fun t => L' (homPt a z t) (homPt a w t) - L (homPt a z t) (homPt a w t) with hD
    have hS : ∀ t ∈ Ioc (0 : ℝ) 1, (homPt a z t, homPt a w t) ∈ S := by
      intro t ht
      refine ⟨hhom z hzK' t ⟨ht.1.le, ht.2⟩, hhom w hwK t ⟨ht.1.le, ht.2⟩, fun e => hzw ?_⟩
      unfold homPt at e
      exact sub_left_inj.1 (mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.1.ne')
        (add_left_cancel e))
    have hDc : ContinuousOn D (Ioc 0 1) := by
      have hg : Continuous fun t : ℝ => (homPt a z t, homPt a w t) := by unfold homPt; fun_prop
      exact (hL'.1.comp hg.continuousOn hS).sub (hLc.comp hg.continuousOn hS)
    have hD1 : ∀ t ∈ Ioc (0 : ℝ) 1, cis (D t) = 1 := by
      intro t ht
      have h1 := (hS t ht).1
      have h2 := (hS t ht).2.1
      have h3 := (hS t ht).2.2
      exact cis_sub_of_argOf (hL'.2 _ h1 _ h2 h3).1 (hLarg _ h1 _ h2 h3)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 ∧ D t = 0 := by
      have hm : Continuous fun t : ℝ => (homPt a z t + homPt a w t) / 2 := by unfold homPt; fun_prop
      have hv : Continuous fun t : ℝ => (homPt a w t - homPt a z t) / 2 := by unfold homPt; fun_prop
      have e0 : ∀ x : ℂ, homPt a x 0 = a := fun x => by unfold homPt; push_cast; ring
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, (homPt a z t + homPt a w t) / 2 ∈ ball a η := by
        refine (hm.tendsto 0).eventually (p := fun x => x ∈ ball a η) ?_
        rw [e0, e0, show (a + a) / 2 = a by ring]
        exact ball_mem_nhds a hη
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, ‖(homPt a w t - homPt a z t) / 2‖ < η := by
        refine (hv.norm.tendsto 0).eventually (p := fun x => x < η) ?_
        rw [e0, e0, sub_self, zero_div, norm_zero]
        exact Iio_mem_nhds hη
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
        Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht1 ht2 ht
      refine ⟨ht, sub_eq_zero.2 (h _ _ _ ht1 _ ?_ ht2 (by ring) (by ring))⟩
      exact div_ne_zero (sub_ne_zero.2 (hS t ht).2.2.symm) two_ne_zero
    obtain ⟨t₀, ht₀, h0⟩ := hsmall.exists
    have := zero_of_cis_one isPreconnected_Ioc hDc hD1 ht₀ (right_mem_Ioc.2 one_pos) h0
    have e1 : ∀ x : ℂ, homPt a x 1 = x := fun x => by unfold homPt; push_cast; ring
    rw [hD] at this
    simp only [e1] at this
    exact sub_eq_zero.1 this
  -- the value
  rw [huniq]
  set s : S := ⟨(z, w), hzK', hwK, hzw⟩ with hs
  set θ : ℝ → ℝ := fun t => (G (projIcc 0 1 zero_le_one t, s)).im with hθ
  have hθc : Continuous θ :=
    Complex.continuous_im.comp (G.continuous.comp (continuous_projIcc.prodMk continuous_const))
  have hch := argChange_eq (g := secPath f a z w) (θ := θ) hθc.continuousOn (fun t ht => by
    have h := hGarg (projIcc 0 1 zero_le_one t) s
    simp only [hθ]
    rw [projIcc_of_mem zero_le_one ht] at h ⊢
    exact h)
  have h1 : θ 1 = L z w := by
    rw [hθ]
    simp only [projIcc_right]
    exact (hLS s).symm
  have h0 : θ 0 = d.arg := by
    rw [hθ]
    simp only [projIcc_left]
    show (G (0, s)).im = d.arg
    rw [hG0, Complex.log_im]
  rw [hch, h1, h0]
  ring

end IGBlueprint.Lib.N46_1
