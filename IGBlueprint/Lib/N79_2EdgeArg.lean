import IGBlueprint.Geometry
import IGBlueprint.Lib.N79_2LeftEdge
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Topology.ExtendFrom

/-! The argument of a strip map and of its derivative on the left edge.

For a map `F` as in `left_edge` with a tip at height `driver` going to `cis wt`, the continuous
argument of `F` which tends to `wt` at the tip exists, is unique, and has on the left edge the limit
`α`, a strictly decreasing function with `α (y + 2π) = α y - 2π`. The continuous argument of `F'` which
is `π` more than it at one edge point exists, is unique, and is `π` more than it at every edge point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

/-- A holomorphic function without zeros on the strip has a holomorphic logarithm. -/
theorem exists_strip_log {m : ℝ} (hm : 0 < m) {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (strip m))
    (h0 : ∀ w ∈ strip m, g w ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (strip m) ∧ ∀ w ∈ strip m, exp (L w) = g w := by
  classical
  have hne : (strip m).Nonempty := ⟨(m / 2 : ℝ), by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [ofReal_re]; exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace (strip m) := (convex_strip m).contractibleSpace hne
  have : LocallyPathConnectedSpace (strip m) := (isOpen_strip m).locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := N27_3.exists_log_lift (X := strip m)
    ⟨(strip m).restrict g, hd.continuousOn.restrict⟩ (fun x => h0 x x.2)
  set L : ℂ → ℂ := fun w => if h : w ∈ strip m then F ⟨w, h⟩ else 0 with hL
  have hLe : ∀ w ∈ strip m, exp (L w) = g w := fun w hw => by
    simp only [hL, dif_pos hw]; exact hF ⟨w, hw⟩
  have hLc : ContinuousOn L (strip m) := by
    rw [continuousOn_iff_continuous_restrict]
    refine F.continuous.congr fun x => ?_
    simp only [restrict_apply, hL, dif_pos x.2, Subtype.coe_eta]
  refine ⟨L, fun w hw => ?_, hLe⟩
  have hwn := (isOpen_strip m).mem_nhds hw
  have hcont : ContinuousAt L w := hLc.continuousAt hwn
  have hdiff : DifferentiableAt ℂ (fun z => log (g z / g w) + L w) w := by
    refine (((hd.differentiableAt hwn).div_const _).clog ?_).add_const _
    rw [div_self (h0 w hw)]; exact one_mem_slitPlane
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hsmall : ∀ᶠ z in 𝓝 w, ‖L z - L w‖ < π := by
    have := (hcont.tendsto.sub_const (L w)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const Real.pi_pos
  filter_upwards [hsmall, hwn] with z hz hzm
  have h : exp (L z - L w) = g z / g w := by rw [exp_sub, hLe z hzm, hLe w hw]
  have hi := (abs_im_le_norm (L z - L w)).trans_lt hz
  rw [abs_lt] at hi
  rw [← h, log_exp hi.1 hi.2.le]; ring

theorem neBot_left {m : ℝ} (hm : 0 < m) (y : ℝ) : (𝓝[strip m] ((y : ℂ) * I)).NeBot := by
  have h : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[strip m] ((y : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + y * I)) :=
        (continuous_ofReal.add (continuous_const (y := (y : ℂ) * I))).tendsto 0
      rw [ofReal_zero, zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      simpa [strip] using hx
  exact h.neBot

/-- A continuous function on the strip whose values differ from an integer multiple of `2π` by
nothing is constant. -/
theorem const_of_two_pi {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℝ} (hc : ContinuousOn h S)
    (hv : ∀ w ∈ S, ∃ k : ℤ, h w = k * (2 * π)) :
    ∀ w ∈ S, ∀ w' ∈ S, h w = h w' := by
  have key : ∀ w ∈ S, ∀ w' ∈ S, ¬ h w < h w' := by
    intro w hw w' hw' hlt
    obtain ⟨k, hk⟩ := hv w hw
    obtain ⟨k', hk'⟩ := hv w' hw'
    have hkk : k < k' := by
      rw [hk, hk'] at hlt
      exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
    have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk
    have hmid : h w + π ∈ Icc (h w) (h w') := by
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      rw [hk, hk']
      nlinarith [Real.pi_pos]
    obtain ⟨z, hz, hzv⟩ := hS.intermediate_value hw hw' hc hmid
    obtain ⟨j, hj⟩ := hv z hz
    rw [hj, hk] at hzv
    have h2 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
      push_cast
      have h3 : (2 * (j : ℝ) - (2 * k + 1)) * π = 0 := by linear_combination hzv
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 Real.pi_pos.ne'
    have h5 : (2 * j : ℤ) = 2 * k + 1 := by exact_mod_cast h2
    omega
  intro w hw w' hw'
  exact le_antisymm (not_lt.1 (key w' hw' w hw)) (not_lt.1 (key w hw w' hw'))

theorem cis_add_int (x : ℝ) (k : ℤ) : cis (x + k * (2 * π)) = cis x := by
  rw [cis, cis, show (((x + k * (2 * π) : ℝ)) : ℂ) * I = x * I + k * (2 * π * I) by
    push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem cis_eq_cis {x x' : ℝ} (h : cis x = cis x') : ∃ k : ℤ, x = x' + k * (2 * π) := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simpa using this

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := norm_exp_ofReal_mul_I x

theorem argOf_of_exp {z ζ : ℂ} {x : ℝ} {k : ℤ} (h : exp ζ = z) (hx : x = ζ.im + k * (2 * π)) :
    ArgOf x z := by
  subst h
  refine ⟨exp_ne_zero _, ?_⟩
  rw [norm_exp, hx, cis_add_int, cis, ofReal_exp, ← exp_add, re_add_im]

/-- Two arguments of one nonzero number differ by a multiple of `2π`. -/
theorem argOf_sub {x x' : ℝ} {z : ℂ} (h : ArgOf x z) (h' : ArgOf x' z) :
    ∃ k : ℤ, x - x' = k * (2 * π) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h.1).ne'
  obtain ⟨k, hk⟩ := cis_eq_cis (mul_left_cancel₀ hn (h.2.symm.trans h'.2))
  exact ⟨k, by linarith⟩

/-- **The argument of the map and of its derivative on the left edge.** -/
theorem arg_data {m : ℝ} (hm : 0 < m) {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F (strip m))
    (h0 : ∀ w ∈ strip m, F w ≠ 0) (hlt : ∀ w ∈ strip m, ‖F w‖ < 1)
    (hper : ∀ w ∈ strip m, F (w + (2 * π : ℝ) * I) = F w)
    (hinj : ∀ w ∈ strip m, ∀ w' ∈ strip m, F w = F w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖F w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1))
    {driver wt : ℝ} (htip : Tendsto F (𝓝[strip m] ((driver : ℂ) * I)) (𝓝 (cis wt))) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α driver = wt ∧
      (∀ y : ℝ, Tendsto F (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (cis (α y)))) ∧
      (∃ a : ℂ → ℝ, ContinuousOn a (strip m) ∧ (∀ w ∈ strip m, ArgOf (a w) (F w)) ∧
        Tendsto a (𝓝[strip m] ((driver : ℂ) * I)) (𝓝 wt)) ∧
      ∀ a : ℂ → ℝ, ContinuousOn a (strip m) → (∀ w ∈ strip m, ArgOf (a w) (F w)) →
        Tendsto a (𝓝[strip m] ((driver : ℂ) * I)) (𝓝 wt) →
        InnerProductSpace.HarmonicOnNhd a (strip m) ∧
        (∀ w ∈ strip m, a (w + (2 * π : ℝ) * I) = a w - 2 * π) ∧
        (∀ y : ℝ, Tendsto a (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (α y))) ∧
        ∀ mid : ℝ,
          (∃ b : ℂ → ℝ, Lift (strip m) F b ∧
            Tendsto (fun w => b w - a w) (𝓝[strip m] ((mid : ℂ) * I)) (𝓝 π)) ∧
          ∀ b : ℂ → ℝ, Lift (strip m) F b →
            Tendsto (fun w => b w - a w) (𝓝[strip m] ((mid : ℂ) * I)) (𝓝 π) →
            InnerProductSpace.HarmonicOnNhd b (strip m) ∧
            (∀ w ∈ strip m, b (w + (2 * π : ℝ) * I) = b w - 2 * π) ∧
            ∀ y : ℝ, Tendsto (fun w => b w - a w) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 π) := by
  have hne := neBot_left hm
  have hsh (w : ℂ) (hw : w ∈ strip m) : w + (2 * π : ℝ) * I ∈ strip m := by
    simpa [strip] using hw
  have hshift (y : ℝ) : Tendsto (fun w : ℂ => w + (2 * π : ℝ) * I) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝[strip m] (((y + 2 * π : ℝ) : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_add_const (((2 * π : ℝ) : ℂ) * I)).tendsto ((y : ℂ) * I)
      rw [show (y : ℂ) * I + ((2 * π : ℝ) : ℂ) * I = ((y + 2 * π : ℝ) : ℂ) * I by
        push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hsh w hw
  have h0strip : ((m / 2 : ℝ) : ℂ) ∈ strip m := by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
  obtain ⟨L, hLd, hLe⟩ := exists_strip_log hm hFd h0
  obtain ⟨θ, θ', hθc, hθ'c, hθa, -, hθ'neg, hθper, hLlim, hL'lim⟩ :=
    left_edge hm hLd hLe hlt hper hinj hmod
  have hFlim (y : ℝ) : Tendsto F (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (cis (θ y))) := by
    refine ((continuous_exp.tendsto _).comp (hLlim y)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hLe w hw
  have := hne driver
  obtain ⟨k, hk⟩ := cis_eq_cis (tendsto_nhds_unique htip (hFlim driver))
  -- the logarithm moves by `-2πi` under the period
  have hLper : ∀ w ∈ strip m, L (w + (2 * π : ℝ) * I) = L w - 2 * π * I := by
    have hcont : ContinuousOn (fun w => L (w + (2 * π : ℝ) * I) - L w) (strip m) := by
      refine ContinuousOn.sub ?_ hLd.continuousOn
      exact hLd.continuousOn.comp (continuous_add_const _).continuousOn fun w hw => hsh w hw
    have he1 (w : ℂ) (hw : w ∈ strip m) : exp (L (w + (2 * π : ℝ) * I) - L w) = 1 := by
      rw [exp_sub, hLe _ (hsh w hw), hLe w hw, hper w hw, div_self (h0 w hw)]
    have hval (w : ℂ) (hw : w ∈ strip m) :
        ∃ j : ℤ, L (w + (2 * π : ℝ) * I) - L w = j * (2 * π * I) := exp_eq_one_iff.1 (he1 w hw)
    have him := const_of_two_pi (convex_strip m).isPreconnected (h := fun w => (L (w + (2 * π : ℝ) * I) - L w).im)
      (continuous_im.comp_continuousOn hcont) (fun w hw => by
        obtain ⟨j, hj⟩ := hval w hw
        exact ⟨j, by simpa using congrArg Complex.im hj⟩)
    have hconst (w : ℂ) (hw : w ∈ strip m) :
        L (w + (2 * π : ℝ) * I) - L w =
          L (((m / 2 : ℝ) : ℂ) + (2 * π : ℝ) * I) - L ((m / 2 : ℝ) : ℂ) := by
      obtain ⟨j, hj⟩ := hval w hw
      obtain ⟨j', hj'⟩ := hval _ h0strip
      have h := him w hw _ h0strip
      simp only [hj, hj'] at h
      have h' : (j : ℝ) = j' := by
        simp at h
        exact_mod_cast h
      rw [hj, hj']
      have : j = j' := by exact_mod_cast h'
      rw [this]
    have hlimc : L (((m / 2 : ℝ) : ℂ) + (2 * π : ℝ) * I) - L ((m / 2 : ℝ) : ℂ) = -(2 * π * I) := by
      have h1 := ((hLlim (driver + 2 * π)).comp (hshift driver)).sub (hLlim driver)
      have h2 : Tendsto (fun w => L (w + (2 * π : ℝ) * I) - L w)
          (𝓝[strip m] ((driver : ℂ) * I))
          (𝓝 (L (((m / 2 : ℝ) : ℂ) + (2 * π : ℝ) * I) - L ((m / 2 : ℝ) : ℂ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (hconst w hw).symm
      rw [tendsto_nhds_unique h2 h1, hθper]
      push_cast; ring
    intro w hw
    have h := hconst w hw
    rw [hlimc] at h
    linear_combination h
  set α : ℝ → ℝ := fun y => θ y + k * (2 * π) with hα
  have hαd : α driver = wt := hk.symm
  refine ⟨α, hθc.add continuous_const, fun y y' h => by simpa [hα] using hθa h, fun y => ?_, hαd,
    fun y => ?_, ?_, fun a hac haa hat => ?_⟩
  · simp only [hα, hθper]; ring
  · rw [show α y = θ y + k * (2 * π) from rfl, cis_add_int]; exact hFlim y
  -- existence of the argument
  have ha0c : ContinuousOn (fun w => (L w).im + k * (2 * π)) (strip m) :=
    (continuous_im.comp_continuousOn hLd.continuousOn).add continuousOn_const
  have ha0a : ∀ w ∈ strip m, ArgOf ((L w).im + k * (2 * π)) (F w) := fun w hw =>
    argOf_of_exp (hLe w hw) rfl
  have ha0lim (y : ℝ) : Tendsto (fun w => (L w).im + k * (2 * π)) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝 (α y)) := by
    have h := ((continuous_im.tendsto _).comp (hLlim y)).add_const (k * (2 * π) : ℝ)
    simpa [hα, Function.comp_def] using h
  · exact ⟨_, ha0c, ha0a, hαd ▸ ha0lim driver⟩
  -- uniqueness
  have ha0c : ContinuousOn (fun w => (L w).im + k * (2 * π)) (strip m) :=
    (continuous_im.comp_continuousOn hLd.continuousOn).add continuousOn_const
  have ha0lim (y : ℝ) : Tendsto (fun w => (L w).im + k * (2 * π)) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝 (α y)) := by
    have h := ((continuous_im.tendsto _).comp (hLlim y)).add_const (k * (2 * π) : ℝ)
    simpa [hα, Function.comp_def] using h
  have haeq : ∀ w ∈ strip m, a w = (L w).im + k * (2 * π) := by
    have hconst := const_of_two_pi (convex_strip m).isPreconnected (h := fun w => a w - ((L w).im + k * (2 * π)))
      (hac.sub ha0c) (fun w hw => argOf_sub (haa w hw) (argOf_of_exp (hLe w hw) rfl))
    intro w hw
    have h1 := hat.sub (ha0lim driver)
    rw [hαd, sub_self] at h1
    have h2 : Tendsto (fun w => a w - ((L w).im + k * (2 * π))) (𝓝[strip m] ((driver : ℂ) * I))
        (𝓝 (a w - ((L w).im + k * (2 * π)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using hconst w hw v hv
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have hharm (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (strip m)) (c : ℝ) (f : ℂ → ℝ)
      (hf : ∀ w ∈ strip m, f w = (G w).im + c) :
      InnerProductSpace.HarmonicOnNhd f (strip m) := fun w hw => by
    have h := (hG.analyticAt ((isOpen_strip m).mem_nhds hw)).harmonicAt_im.add
      (InnerProductSpace.harmonicAt_const c)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    filter_upwards [(isOpen_strip m).mem_nhds hw] with v hv
    exact (hf v hv).symm
  have haper : ∀ w ∈ strip m, a (w + (2 * π : ℝ) * I) = a w - 2 * π := fun w hw => by
    rw [haeq _ (hsh w hw), haeq w hw, hLper w hw]
    simp; ring
  have halim (y : ℝ) : Tendsto a (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (α y)) := by
    refine (ha0lim y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (haeq w hw).symm
  refine ⟨hharm L hLd _ a haeq, haper, halim, fun mid => ?_⟩
  -- the derivative
  have hLinj : InjOn L (strip m) := by
    intro w hw w' hw' h
    obtain ⟨j, hj⟩ := hinj w hw w' hw' (by rw [← hLe w hw, ← hLe w' hw', h])
    have hiter : (a w' : ℂ) + (w'.im : ℂ) = (a w : ℂ) + (w.im : ℂ) := by
      have h := periodic_int (m := m) (g := fun v => (a v : ℂ) + (v.im : ℂ))
        (fun v hv => by
          rw [haper v hv]
          simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
          push_cast; ring) j w hw
      simp only [← hj] at h
      exact h
    have h1 : a w' = a w := by
      rw [haeq w hw, haeq w' hw', h]
    rw [h1] at hiter
    have h2 : w'.im = w.im := by
      have := add_left_cancel hiter
      exact_mod_cast this
    have h3 : (j : ℝ) * (2 * π) = 0 := by
      have h4 := congrArg Complex.im hj
      rw [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, h2] at h4
      linarith
    rw [hj, h3]; simp
  have hdL : DifferentiableOn ℂ (deriv L) (strip m) := hLd.deriv (isOpen_strip m)
  have hdL0 : ∀ w ∈ strip m, -deriv L w ≠ 0 := fun w hw =>
    neg_ne_zero.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_strip m) hLd hLinj hw)
  obtain ⟨M, hMd, hMe⟩ := exists_strip_log hm (g := fun w => -deriv L w) hdL.neg hdL0
  -- near each edge point `M` is the principal logarithm up to a multiple of `2πi`
  have hMlim (y : ℝ) : ∃ n : ℤ, Tendsto (fun w => (M w).im) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝 (n * (2 * π))) := by
    have hpos : (-(θ' y : ℂ)) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      simpa using hθ'neg y
    have hneg : Tendsto (fun w => -deriv L w) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (-(θ' y : ℂ))) :=
      (hL'lim y).neg
    have hev : ∀ᶠ w in 𝓝[strip m] ((y : ℂ) * I), -deriv L w ∈ slitPlane :=
      hneg.eventually (isOpen_slitPlane.mem_nhds hpos)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set S := ball ((y : ℂ) * I) r ∩ strip m with hS
    have hSc : IsPreconnected S := ((convex_ball _ _).inter (convex_strip m)).isPreconnected
    have hSo : IsOpen S := isOpen_ball.inter (isOpen_strip m)
    have hSn : S ∈ 𝓝[strip m] ((y : ℂ) * I) :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
    have hd : DifferentiableOn ℂ (fun w => M w - log (-deriv L w)) S :=
      (hMd.mono inter_subset_right).sub
        (((hdL.neg).mono inter_subset_right).clog fun w hw => hsub hw)
    have hz : EqOn (deriv fun w => M w - log (-deriv L w)) 0 S := fun w hw => by
      have hws := (isOpen_strip m).mem_nhds hw.2
      have h1 : HasDerivAt (fun v => exp (M v - log (-deriv L v)))
          (exp (M w - log (-deriv L w)) * deriv (fun v => M v - log (-deriv L v)) w) w :=
        ((hd.differentiableAt (hSo.mem_nhds hw)).hasDerivAt).cexp
      have h2 : HasDerivAt (fun v => exp (M v - log (-deriv L v))) 0 w := by
        refine (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [hSo.mem_nhds hw] with v hv
        rw [exp_sub, hMe v hv.2, exp_log (hdL0 v hv.2), div_self (hdL0 v hv.2)]
      rw [Pi.zero_apply]
      exact (mul_eq_zero.1 (h1.unique h2)).resolve_left (exp_ne_zero _)
    obtain ⟨c, hc⟩ := hSo.exists_is_const_of_deriv_eq_zero hSc hd hz
    have := hne y
    obtain ⟨v, hv⟩ := Filter.nonempty_of_mem hSn
    have hec : exp c = 1 := by
      rw [← hc v hv, exp_sub, hMe v hv.2, exp_log (hdL0 v hv.2), div_self (hdL0 v hv.2)]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hec
    refine ⟨n, ?_⟩
    have hlog := (hneg.clog hpos).add_const c
    have hM : Tendsto M (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (log (-(θ' y : ℂ)) + c)) := by
      refine hlog.congr' ?_
      filter_upwards [hSn] with w hw
      rw [← hc w hw]; ring
    have h := (continuous_im.tendsto _).comp hM
    have hv0 : (log (-(θ' y : ℂ)) + c).im = n * (2 * π) := by
      have h0 : (-(θ' y : ℂ)) = ((-θ' y : ℝ) : ℂ) := by push_cast; ring
      rw [hn, h0, ← ofReal_log (neg_nonneg.2 (hθ'neg y).le)]
      simp
    rwa [hv0] at h
  choose n hn using hMlim
  -- the multiple does not depend on the height
  have hnc (y : ℝ) : n y = n mid := by
    set e : ℝ → ℂ := fun t => (t : ℂ) * I with he
    set B : Set ℂ := range e with hB
    have hBcl : B ⊆ closure (strip m) := by
      rintro _ ⟨t, rfl⟩
      have := hne t
      exact mem_closure_iff_nhdsWithin_neBot.2 this
    have hlimB : ∀ x ∈ B, ∃ v, Tendsto (fun w => (M w).im) (𝓝[strip m] x) (𝓝 v) := by
      rintro _ ⟨t, rfl⟩; exact ⟨_, hn t⟩
    have hec := continuousOn_extendFrom hBcl hlimB
    have hβ : Continuous fun t => extendFrom (strip m) (fun w => (M w).im) (e t) :=
      hec.comp_continuous (continuous_ofReal.mul continuous_const) fun t => ⟨t, rfl⟩
    have hβv (t : ℝ) : extendFrom (strip m) (fun w => (M w).im) (e t) = n t * (2 * π) :=
      extendFrom_eq (hBcl ⟨t, rfl⟩) (hn t)
    have hncont : Continuous fun t => (n t : ℝ) := by
      have h := hβ.div_const (2 * π)
      refine h.congr fun t => ?_
      rw [hβv, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    have hncont' : Continuous n := by
      have : Continuous ((fun k : ℤ => (k : ℝ)) ∘ n) := hncont
      exact Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 this
    exact PreconnectedSpace.constant inferInstance hncont'
  set M0 : ℂ → ℂ := fun w => M w - n mid * (2 * π * I) with hM0
  have hM0d : DifferentiableOn ℂ M0 (strip m) := hMd.sub_const _
  have hM0e : ∀ w ∈ strip m, exp (M0 w) = -deriv L w := fun w hw => by
    simp only [hM0]
    rw [exp_sub, hMe w hw, exp_int_mul_two_pi_mul_I, div_one]
  have hM0lim (y : ℝ) : Tendsto (fun w => (M0 w).im) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 0) := by
    have h := (hn y).sub_const (n mid * (2 * π) : ℝ)
    rw [hnc y, sub_self] at h
    refine h.congr fun w => ?_
    simp [hM0]
  set b0 : ℂ → ℝ := fun w => a w + (M0 w).im + π with hb0
  have hb0c : ContinuousOn b0 (strip m) :=
    (hac.add (continuous_im.comp_continuousOn hM0d.continuousOn)).add continuousOn_const
  have hdF : ∀ w ∈ strip m, deriv F w = F w * deriv L w := fun w hw => by
    have h := ((hLd.differentiableAt ((isOpen_strip m).mem_nhds hw)).hasDerivAt).cexp
    have h2 : HasDerivAt F (exp (L w) * deriv L w) w := by
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_strip m).mem_nhds hw] with v hv using (hLe v hv).symm
    rw [h2.deriv, hLe w hw]
  have hb0a : ∀ w ∈ strip m, ArgOf (b0 w) (deriv F w) := by
    intro w hw
    have hexp : exp (L w + M0 w + π * I) = deriv F w := by
      rw [exp_add, exp_add, hLe w hw, hM0e w hw, exp_pi_mul_I, hdF w hw]; ring
    refine argOf_of_exp (k := k) hexp ?_
    simp only [hb0, haeq w hw, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero]
    ring
  have hb0lim (y : ℝ) : Tendsto (fun w => b0 w - a w) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 π) := by
    have h := (hM0lim y).add_const π
    rw [zero_add] at h
    refine h.congr fun w => ?_
    simp only [hb0]; ring
  refine ⟨⟨b0, ⟨hb0c, hb0a⟩, hb0lim mid⟩, fun b hbL hbm => ?_⟩
  have hbeq : ∀ w ∈ strip m, b w = b0 w := by
    have hconst := const_of_two_pi (convex_strip m).isPreconnected (h := fun w => b w - b0 w) (hbL.1.sub hb0c)
      (fun w hw => argOf_sub (hbL.2 w hw) (hb0a w hw))
    intro w hw
    have h1 : Tendsto (fun w => b w - b0 w) (𝓝[strip m] ((mid : ℂ) * I)) (𝓝 (π - π)) := by
      refine (hbm.sub (hb0lim mid)).congr fun v => ?_
      ring
    rw [sub_self] at h1
    have h2 : Tendsto (fun w => b w - b0 w) (𝓝[strip m] ((mid : ℂ) * I)) (𝓝 (b w - b0 w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using hconst w hw v hv
    have := hne mid
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have hM0per : ∀ w ∈ strip m, (M0 (w + (2 * π : ℝ) * I)).im = (M0 w).im := by
    have hdper : ∀ w ∈ strip m, deriv L (w + (2 * π : ℝ) * I) = deriv L w := fun w hw => by
      have h1 : deriv (fun v => L (v + (2 * π : ℝ) * I)) w = deriv L (w + (2 * π : ℝ) * I) :=
        deriv_comp_add_const L _ w
      have h2 : (fun v => L (v + (2 * π : ℝ) * I)) =ᶠ[𝓝 w] fun v => L v - 2 * π * I := by
        filter_upwards [(isOpen_strip m).mem_nhds hw] with v hv using hLper v hv
      rw [← h1, h2.deriv_eq, deriv_sub_const]
    have hconst := const_of_two_pi (convex_strip m).isPreconnected
      (h := fun w => (M0 (w + (2 * π : ℝ) * I)).im - (M0 w).im)
      (((continuous_im.comp_continuousOn hM0d.continuousOn).comp
        (continuous_add_const _).continuousOn fun w hw => hsh w hw).sub
        (continuous_im.comp_continuousOn hM0d.continuousOn))
      (fun w hw => by
        have he : exp (M0 (w + (2 * π : ℝ) * I) - M0 w) = 1 := by
          rw [exp_sub, hM0e _ (hsh w hw), hM0e w hw, hdper w hw, div_self (hdL0 w hw)]
        obtain ⟨j, hj⟩ := exp_eq_one_iff.1 he
        refine ⟨j, ?_⟩
        have := congrArg Complex.im hj
        simpa using this)
    intro w hw
    have h1 := ((hM0lim (mid + 2 * π)).comp (hshift mid)).sub (hM0lim mid)
    rw [sub_self] at h1
    have h2 : Tendsto (fun w => (M0 (w + (2 * π : ℝ) * I)).im - (M0 w).im)
        (𝓝[strip m] ((mid : ℂ) * I)) (𝓝 ((M0 (w + (2 * π : ℝ) * I)).im - (M0 w).im)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using hconst w hw v hv
    have := hne mid
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  refine ⟨?_, fun w hw => ?_, fun y => ?_⟩
  · refine hharm (fun w => L w + M0 w) (hLd.add hM0d) (k * (2 * π) + π) b fun w hw => ?_
    rw [hbeq w hw, hb0]
    simp only [haeq w hw, add_im]
    ring
  · rw [hbeq _ (hsh w hw), hbeq w hw]
    simp only [hb0, haper w hw, hM0per w hw]
    ring
  · refine (hb0lim y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hbeq w hw]

#print axioms exists_strip_log
#print axioms arg_data

end IGBlueprint.Lib.N79_2
