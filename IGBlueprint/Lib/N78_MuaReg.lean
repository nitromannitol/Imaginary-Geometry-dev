import IGBlueprint.Lib.N78_MuaOrd
import IGBlueprint.Lib.N27_4_DiskAtlas

/-!
# Node 78.1, turns of chambers: regular real points

`reg_of`: a univalent `ψ : H → H` whose imaginary part tends to 0 at the real points near `x` is regular at `x` (`Reg`), by reflection. `arc_const`: on a
connected set of regular real points the argument of `ψ'` tends to one multiple of `2π`. `arc_mono`: the real values increase there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint
open IGBlueprint.Lib.N78_Mue (argOf_int argOf_arg)

variable {ψ : ℂ → ℂ} {x : ℝ} {θ : ℂ → ℝ}

theorem real_cl (x : ℝ) : (x : ℂ) ∈ closure H := by
  rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp

theorem reg_of (hd : DifferentiableOn ℂ ψ H) (hm : MapsTo ψ H H)
    (h : ∀ᶠ t : ℝ in 𝓝 x, Tendsto (fun z => (ψ z).im) (𝓝[H] (t : ℂ)) (𝓝 0)) : ∃ p : ℝ, Reg ψ x p := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h
  have hB : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → Tendsto (fun z => (ψ z).im) (𝓝[H] (y : ℂ)) (𝓝 0) := fun y hy => hδ' (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hy
    rwa [dist_eq_norm])
  obtain ⟨G, g1, g2, g3, g4⟩ := N62_4.exists_window_reflection isOpen_ball (fun z hz => QuantumZipper.CA.conj_mem_ball_ofReal hz)
    (hd.mono inter_subset_right) hB
  have hx : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have e1 : (G x).im = 0 := g3 _ hx (by simp)
  have e2 : (deriv G x).im = 0 := QuantumZipper.FieldLawler.fl3Refl_deriv_real hδ g1 g4
  have e3 : deriv G x ≠ 0 := QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hδ g1 e1 fun z hz => by
    rw [g2 ⟨hz.2, hz.1⟩]; exact hm hz.1
  have hda : DifferentiableAt ℂ G x := g1.differentiableAt (isOpen_ball.mem_nhds hx)
  have e4 : 0 ≤ (deriv G x).re := by
    have s1 := hda.hasDerivAt.tendsto_slope
    have s2 : Tendsto (fun t : ℝ => (x : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝[≠] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht h' => ?_⟩
      · have : Continuous fun t : ℝ => (x : ℂ) + t * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · have := congrArg Complex.im h'
        simp at this
        exact (ne_of_gt ht) this
    have s3 : Tendsto (fun t : ℝ => (x : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := s2.mono_right nhdsWithin_le_nhds
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (s1.comp s2)) ?_
    filter_upwards [s3.eventually (isOpen_ball.mem_nhds hx), self_mem_nhdsWithin] with t h1 h2
    have h2 : 0 < t := h2
    have hzH : (x : ℂ) + t * Complex.I ∈ H := by show 0 < ((x : ℂ) + t * Complex.I).im; simpa using h2
    have h3 : 0 < (G ((x : ℂ) + t * Complex.I)).im := by rw [g2 ⟨h1, hzH⟩]; exact hm hzH
    show 0 ≤ (slope G x ((x : ℂ) + t * Complex.I)).re
    have h4 : slope G x ((x : ℂ) + t * Complex.I) = (G ((x : ℂ) + t * Complex.I) - G x) / (t * Complex.I) := by
      rw [slope_def_field, add_sub_cancel_left]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    have h5 : (G ((x : ℂ) + t * Complex.I) - G x) / (t * Complex.I) = ((1 / t : ℝ) : ℂ) * (-Complex.I * (G ((x : ℂ) + t * Complex.I) - G x)) := by
      have hI := Complex.I_ne_zero
      push_cast
      rw [div_eq_iff (mul_ne_zero ht0 hI)]
      have : (1 / (t : ℂ)) * (-Complex.I * (G ((x : ℂ) + t * Complex.I) - G x)) * (t * Complex.I) =
        ((t : ℂ) / t) * -(Complex.I * Complex.I) * (G ((x : ℂ) + t * Complex.I) - G x) := by ring
      rw [this, div_self ht0, Complex.I_mul_I]; ring
    rw [h4, h5, Complex.re_ofReal_mul]
    refine mul_nonneg (by positivity) ?_
    simp [e1, h3.le]
  refine ⟨(G x).re, G, g1.analyticAt (isOpen_ball.mem_nhds hx), Complex.ext (by simp) (by simpa using e1), e2,
    lt_of_le_of_ne e4 fun h' => e3 (Complex.ext h'.symm e2), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx), self_mem_nhdsWithin] with z h1 h2 using (g2 ⟨h1, h2⟩).symm

theorem real_bot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)

/-- At a regular point the argument tends to a multiple of `2π`. -/
theorem Reg.turn {p : ℝ} (h : Reg ψ x p) (hθ : ContinuousOn θ H ∧ ∀ z ∈ H, ArgOf (θ z) (deriv ψ z)) :
    ∃ k : ℤ, Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)) := by
  obtain ⟨G, g1, -, g3, g4, g5⟩ := h
  -- near `x` the derivative of `G` is in the slit plane
  have hsl : deriv G x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl g4)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((g1.deriv.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hsl)).and
    ((g1.eventually_analyticAt).and (eventually_nhdsWithin_iff.1 g5)))
  set B := ball (x : ℂ) δ ∩ H with hB
  have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hBn : B.Nonempty := by
    obtain ⟨z, hz⟩ := (real_bot x).nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin)
    exact ⟨z, hz⟩
  have hdψ : ∀ z ∈ B, deriv ψ z = deriv G z := fun z hz => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_ball.inter H_open').mem_nhds hz] with u hu using (hb u hu.1).2.2 hu.2
  have hc : ContinuousOn (fun z => (deriv G z).arg) (ball (x : ℂ) δ) := fun z hz =>
    ((Complex.continuousAt_arg (hb z hz).1).comp (hb z hz).2.1.deriv.continuousAt).continuousWithinAt
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const hBc.isPreconnected hBn (hθ.1.mono inter_subset_right) (hc.mono inter_subset_left) (fun z hz => hθ.2 z hz.2)
    fun z hz => by rw [hdψ z hz]; exact argOf_arg (Complex.slitPlane_ne_zero (hb z hz.1).1)
  have h0 : (deriv G x).arg = 0 := by
    have : deriv G x = ((deriv G x).re : ℂ) := Complex.ext rfl (by simpa using g3)
    rw [this]; exact Complex.arg_ofReal_of_nonneg g4.le
  have h1 : Tendsto (fun z => (deriv G z).arg + fullTurn * n) (𝓝[H] (x : ℂ)) (𝓝 (0 + fullTurn * n)) := by
    rw [← h0]
    exact (((hc x (mem_ball_self hδ)).continuousAt (ball_mem_nhds _ hδ)).tendsto.mono_left nhdsWithin_le_nhds).add_const _
  refine ⟨n, ?_⟩
  have e : 2 * π * (n : ℝ) = 0 + fullTurn * n := by unfold fullTurn; ring
  rw [e]
  refine h1.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), self_mem_nhdsWithin] with z h2 h3 using (hn z ⟨h2, h3⟩).symm

/-- **One multiple along a connected set of regular points.** -/
theorem arc_const {T : Set ℝ} (hT : IsPreconnected T) (hθ : ContinuousOn θ H ∧ ∀ z ∈ H, ArgOf (θ z) (deriv ψ z)) (h : ∀ t ∈ T, ∃ p : ℝ, Reg ψ t p) :
    ∃ k : ℤ, ∀ t ∈ T, Tendsto θ (𝓝[H] (t : ℂ)) (𝓝 (2 * π * k)) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  have hk : ∀ t, ∃ k : ℤ, t ∈ T → Tendsto θ (𝓝[H] (t : ℂ)) (𝓝 (2 * π * k)) := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := h t ht
      obtain ⟨k, hk⟩ := hp.turn hθ
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose k hk using hk
  have hc : ContinuousOn k T := fun t ht => by
    refine (continuousWithinAt_const (b := k t)).congr_of_eventuallyEq ?_ rfl
    have h1 : ∀ᶠ z in 𝓝[H] (t : ℂ), |θ z - 2 * π * k t| < 1 := by
      have := (hk t ht).eventually (Metric.ball_mem_nhds _ one_pos)
      simpa [Real.dist_eq] using this
    have h2 := (eventually_nhdsWithin_iff.1 h1).eventually_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_ofReal.continuousAt.eventually h2), self_mem_nhdsWithin] with s h3 h4
    have hb := real_bot s
    have h5 : |2 * π * (k s : ℝ) - 2 * π * k t| ≤ 1 :=
      le_of_tendsto ((hk s h4).sub_const _).abs ((eventually_nhdsWithin_iff.2 h3).mono fun z hz => hz.le)
    have hp := Real.pi_gt_three
    have h6 := abs_le.1 h5
    have h7 : (k s : ℝ) - k t < 1 := by nlinarith [h6.2]
    have h8 : -1 < (k s : ℝ) - k t := by nlinarith [h6.1]
    have h9 : k s - k t < 1 := by exact_mod_cast h7
    have h10 : -1 < k s - k t := by exact_mod_cast h8
    omega
  refine ⟨k t₀, fun t ht => ?_⟩
  rw [← hT.constant hc ht ht₀]; exact hk t ht

/-- **The real values increase along a connected set of regular points.** -/
theorem arc_mono {T : Set ℝ} (hT : IsPreconnected T) (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) (hm : MapsTo ψ H H)
    (hθ : ContinuousOn θ H ∧ ∀ z ∈ H, ArgOf (θ z) (deriv ψ z)) {P : ℝ → ℝ} (h : ∀ t ∈ T, Reg ψ t (P t)) (hP : InjOn P T) : StrictMonoOn P T := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := arc_const hT hθ fun t ht => ⟨_, h t ht⟩
  have hne : P s ≠ P t := fun e => hst.ne (hP hs ht e)
  by_contra hn
  obtain ⟨j, h1, h2⟩ := order_turn hd hi hm hst (h s hs) (h t ht) hne hθ
  rw [ite_eq_right hn] at h2
  have b1 := real_bot s
  have b2 := real_bot t
  have e1 := tendsto_nhds_unique h1 (hk s hs)
  have e2 := tendsto_nhds_unique h2 (hk t ht)
  nlinarith [Real.pi_pos]

end IGBlueprint.Lib.N78_Mua
