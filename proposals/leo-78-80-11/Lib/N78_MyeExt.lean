import IGBlueprint.Lib.N78_MyeExo

/-!
# Node 78.1, the means: the turn of the disk coordinate tends to 0 on the outer edge

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1EdgeExt.lean`), text and names unchanged, in the name space of this prefix. (l. 1014 to 1278)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

namespace Turn

theorem isOpen_strip (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem convex_openStrip (I : AnnularCut) : Convex ℝ I.openStrip :=
  (convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reCLM.toLinearMap

/-- The disk lift is locally injective, so its derivative does not vanish. -/
theorem deriv_lift_ne (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) :
    deriv I.diskLift w ≠ 0 := by
  obtain ⟨hd, he, -⟩ := Piece.lift_spec I hI
  obtain ⟨ρ, ρp, hρ⟩ := Metric.isOpen_iff.1 (isOpen_strip I) w hw
  have hsub : Metric.ball w (min ρ 1) ⊆ I.openStrip := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ
  refine IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn Metric.isOpen_ball (hd.mono hsub) ?_
    (Metric.mem_ball_self (lt_min ρp one_pos))
  intro a ha b hb hab
  have h1 : I.diskLog a = I.diskLog b := by rw [← he a (hsub ha), ← he b (hsub hb), hab]
  have h2 := (AnnularCut.diskLog_facts I hI).2.2 a (hsub ha) b (hsub hb) h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : a - b = (n : ℂ) * (2 * π * Complex.I) := by linear_combination hn
  have h4 : ‖a - b‖ < 2 := by
    rw [← dist_eq_norm]
    have h5 := dist_triangle_right a b w
    have h6 : dist a w < 1 := lt_of_lt_of_le ha (min_le_right _ _)
    have h7 : dist b w < 1 := lt_of_lt_of_le hb (min_le_right _ _)
    linarith
  rw [h3, norm_mul, Complex.norm_intCast] at h4
  have h8 : ‖(2 : ℂ) * π * Complex.I‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h8] at h4
  have h9 : n = 0 := by
    by_contra h0
    have h10 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h11 := Real.pi_gt_three
    nlinarith
  rw [h9, Int.cast_zero, zero_mul, sub_eq_zero] at h3
  exact h3

/-- At every height of the outer edge the derivative of the disk lift tends to a positive number. -/
theorem deriv_edge (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (deriv I.diskLift) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (c : ℂ)) := by
  obtain ⟨hmono, -, g, hg, hgi, hgz, hgr, -⟩ := AnnularCut.edge_local I hI y
  have hm : 0 < I.modulus := hI.2.2.2.1
  set r := min I.modulus 1 with hr
  have rp : 0 < r := lt_min hm one_pos
  have yb : (y : ℂ) ∈ Metric.ball (y : ℂ) r := Metric.mem_ball_self rp
  have yI : y ∈ Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have hgd : HasDerivAt g (deriv g y) (y : ℂ) := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds yb)).hasDerivAt
  have hne : deriv g y ≠ 0 := IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn Metric.isOpen_ball hg hgi yb
  have hR : HasDerivAt (fun t : ℝ => g t) (deriv g y) y := hgd.comp_ofReal
  have hev : ∀ᶠ t : ℝ in 𝓝 y, g t = (I.edgeAngle t : ℂ) :=
    (show ∀ᶠ t in 𝓝 y, t ∈ Ioo (y - r) (y + r) from isOpen_Ioo.mem_nhds yI).mono fun t ht => hgr t ht
  have him : (deriv g y).im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (g t).im) (deriv g y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hR
    have h2 : HasDerivAt (fun t : ℝ => (g t).im) 0 y :=
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => by
        show (g t).im = 0
        rw [ht, Complex.ofReal_im])
    exact h1.unique h2
  have hre : 0 ≤ (deriv g y).re := by
    have h1 : HasDerivAt (fun t : ℝ => (g t).re) (deriv g y).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hR
    have h2 : HasDerivAt I.edgeAngle (deriv g y).re y :=
      h1.congr_of_eventuallyEq (hev.mono fun t ht => by
        show I.edgeAngle t = (g t).re
        rw [ht, Complex.ofReal_re])
    have h3 := hmono.monotoneOn.derivWithin_nonneg (x := y)
    rwa [h2.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt yI)] at h3
  have hc : deriv g y = ((deriv g y).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨(deriv g y).re, lt_of_le_of_ne hre fun h => hne (by rw [hc, ← h, Complex.ofReal_zero]), ?_⟩
  rw [← hc]
  have φp : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
    rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
  have φc : Continuous fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)) := by fun_prop
  have hball : ∀ w ∈ Metric.ball ((I.modulus : ℂ) + y * Complex.I) r,
      -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r := by
    intro w hb
    rw [Metric.mem_ball, dist_eq_norm]
    have e : -Complex.I * (w - (I.modulus : ℂ)) - (y : ℂ) =
        -Complex.I * (w - ((I.modulus : ℂ) + y * Complex.I)) := by
      linear_combination (-(y : ℂ)) * Complex.I_sq
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]
    exact hb
  have hrep : ∀ w ∈ I.openStrip, -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r →
      I.diskLift w = Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))) := by
    intro w hw hb
    have him' : 0 < (-Complex.I * (w - (I.modulus : ℂ))).im := by
      have h' : w.re < I.modulus := hw.2
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
      linarith
    have hw' : (I.modulus : ℂ) + Complex.I * (-Complex.I * (w - (I.modulus : ℂ))) = w := by
      linear_combination (-(w - (I.modulus : ℂ))) * Complex.I_sq
    have := (hgz _ hb him').1
    rwa [hw'] at this
  have key : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      deriv I.diskLift w = deriv g (-Complex.I * (w - (I.modulus : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ rp)] with w hw hb
    have hz := hball w hb
    have h1 : HasDerivAt (fun u : ℂ => -Complex.I * (u - (I.modulus : ℂ))) (-Complex.I * 1) w :=
      ((hasDerivAt_id w).sub_const _).const_mul _
    have h2 : HasDerivAt g (deriv g (-Complex.I * (w - (I.modulus : ℂ)))) (-Complex.I * (w - (I.modulus : ℂ))) :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have h3 := (h2.comp w h1).const_mul Complex.I
    have h4 : I.diskLift =ᶠ[𝓝 w] fun u => Complex.I * g (-Complex.I * (u - (I.modulus : ℂ))) := by
      filter_upwards [(isOpen_strip I).mem_nhds hw,
        φc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz)] with u hu hub
      exact hrep u hu hub
    rw [(h3.congr_of_eventuallyEq h4).deriv]
    linear_combination (-(deriv g (-Complex.I * (w - (I.modulus : ℂ))))) * Complex.I_sq
  have gc : ContinuousAt (deriv g) (y : ℂ) :=
    (hg.deriv Metric.isOpen_ball).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds yb)
  have hφt : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (y : ℂ)) := by
    have := (φc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left (nhdsWithin_le_nhds (s := I.openStrip))
    rwa [φp] at this
  exact (gc.tendsto.comp hφt).congr' (key.mono fun w h => h.symm)

/-- The choice of `diskTurn` is made: a continuous argument of the derivative which tends to 0 at `modulus` exists. -/
theorem turn_spec (I : AnnularCut) (hI : I.marked) :
    Lift I.openStrip I.diskLift I.diskTurn ∧ Tendsto I.diskTurn (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  refine Classical.epsilon_spec (p := fun a : ℂ → ℝ => Lift I.openStrip I.diskLift a ∧
    Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) ?_
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hS : IGBlueprint.Lib.N79_1Edge.strip I.modulus = I.openStrip := rfl
  obtain ⟨c, cp, hc⟩ := deriv_edge I hI 0
  have h0 : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
  rw [h0] at hc
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 cp.ne'
  set F : ℂ → ℂ := fun w => deriv I.diskLift w / c with hF
  have hd : DifferentiableOn ℂ F I.openStrip :=
    ((Piece.lift_spec I hI).1.deriv (isOpen_strip I)).div_const _
  have hne : ∀ w ∈ I.openStrip, F w ≠ 0 := fun w hw => div_ne_zero (deriv_lift_ne I hI hw) c0
  have h1 : Tendsto F (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) := by
    have := hc.div_const (c : ℂ)
    rwa [div_self c0] at this
  obtain ⟨Λd, Λe, Λ0⟩ := IGBlueprint.Lib.N79_1Edge.lift_spec (F := F) hm (hS ▸ hd) (hS ▸ hne) (hS ▸ h1)
  rw [hS] at Λd Λe Λ0
  set Λ := IGBlueprint.Lib.N79_1Edge.lift F I.modulus with hΛ
  refine ⟨fun w => (Λ w).im, ⟨Complex.continuous_im.comp_continuousOn Λd.continuousOn, fun w hw => ?_⟩, ?_⟩
  · refine ⟨deriv_lift_ne I hI hw, ?_⟩
    have e : deriv I.diskLift w = ((c * Real.exp (Λ w).re : ℝ) : ℂ) * cis (Λ w).im := by
      have h2 : deriv I.diskLift w = (c : ℂ) * Complex.exp (Λ w) := by
        rw [Λe w hw]
        exact (mul_div_cancel₀ _ c0).symm
      rw [h2, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      push_cast
      ring
    have en : ‖deriv I.diskLift w‖ = c * Real.exp (Λ w).re := by
      rw [e, norm_mul, Complex.norm_real, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (mul_pos cp (Real.exp_pos _))]
    rw [en]
    exact e
  · have := (Complex.continuous_im.tendsto _).comp Λ0
    simpa [Function.comp_def] using this

/-- Near every point of the outer edge the turning has one limit, a multiple of a full turn. -/
theorem turn_local (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ δ > 0, ∃ k : ℤ, ∀ y' ∈ Metric.ball y δ,
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) (𝓝 (2 * π * k)) := by
  have hL := (turn_spec I hI).1
  obtain ⟨c, cp, hc⟩ := deriv_edge I hI y
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (c : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using cp)
  obtain ⟨ρ, ρp, hρ⟩ := Metric.mem_nhdsWithin_iff.1 (hc hmem)
  set U := Metric.ball ((I.modulus : ℂ) + y * Complex.I) ρ ∩ I.openStrip with hU
  have hUs : U ⊆ I.openStrip := inter_subset_right
  have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_openStrip I)).isPreconnected
  have hre : ∀ w ∈ U, 0 < (deriv I.diskLift w).re := fun w hw => hρ hw
  set f : ℂ → ℝ := fun w => (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) with hf
  have p0 : (2 : ℝ) * π ≠ 0 := by positivity
  have hfc : ContinuousOn f U := by
    refine ((hL.1.mono hUs).sub ?_).div_const _
    have hd : ContinuousOn (deriv I.diskLift) U :=
      (((Piece.lift_spec I hI).1.deriv (isOpen_strip I)).continuousOn).mono hUs
    exact fun w hw => (Complex.continuousAt_arg (Or.inl (hre w hw))).comp_continuousWithinAt (hd w hw)
  have hfi : ∀ w ∈ U, ∃ n : ℤ, f w = n := by
    intro w hw
    obtain ⟨h0, h1⟩ := hL.2 w (hUs hw)
    have h2 := Complex.norm_mul_exp_arg_mul_I (deriv I.diskLift w)
    have h3 : Complex.exp ((I.diskTurn w : ℂ) * Complex.I) =
        Complex.exp (((deriv I.diskLift w).arg : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) (h1.symm.trans h2.symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 := congrArg Complex.im hn
    simp at h4
    refine ⟨n, ?_⟩
    show (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) = n
    rw [div_eq_iff p0]
    linarith
  have hconst : ∀ a ∈ U, ∀ b ∈ U, f a ≤ f b → f a = f b := by
    intro a ha b hb hab
    obtain ⟨n, hn⟩ := hfi a ha
    obtain ⟨m, hm⟩ := hfi b hb
    refine le_antisymm hab (not_lt.1 fun hlt => ?_)
    have hnm : n < m := by rw [hn, hm] at hlt; exact_mod_cast hlt
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    obtain ⟨w, hw, hwv⟩ := hUc.intermediate_value ha hb hfc
      (show (n : ℝ) + 1 / 2 ∈ Icc (f a) (f b) by rw [hn, hm]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨k, hk⟩ := hfi w hw
    rw [hk] at hwv
    have h1 : n < k := by exact_mod_cast (show (n : ℝ) < k by linarith)
    have h2 : k < n + 1 := by exact_mod_cast (show (k : ℝ) < n + 1 by linarith)
    omega
  have near : ∀ y' ∈ Metric.ball y ρ, ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I), w ∈ U := by
    intro y' hy'
    have h1 : (I.modulus : ℂ) + y' * Complex.I ∈ Metric.ball ((I.modulus : ℂ) + y * Complex.I) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show (I.modulus : ℂ) + y' * Complex.I -
        ((I.modulus : ℂ) + y * Complex.I) = ((y' - y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact hy'
    exact inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h1)) self_mem_nhdsWithin
  have := Piece.strip_neBot I hI y
  obtain ⟨w0, hw0⟩ := (near y (Metric.mem_ball_self ρp)).exists
  obtain ⟨k, hk⟩ := hfi w0 hw0
  refine ⟨ρ, ρp, k, fun y' hy' => ?_⟩
  obtain ⟨c', cp', hc'⟩ := deriv_edge I hI y'
  have harg : Tendsto (fun w => (deriv I.diskLift w).arg)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (x := (c' : ℂ)) (Or.inl (by simpa using cp'))).tendsto.comp hc'
    rwa [Complex.arg_ofReal_of_nonneg cp'.le] at h
  have h1 := harg.add_const (2 * π * k)
  rw [zero_add] at h1
  refine h1.congr' ((near y' hy').mono fun w hw => ?_)
  have h2 : f w = f w0 := by
    rcases le_total (f w) (f w0) with h | h
    · exact hconst w hw w0 hw0 h
    · exact (hconst w0 hw0 w hw h).symm
  rw [hk] at h2
  have h3 : (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) = k := h2
  rw [div_eq_iff p0] at h3
  linarith

end Turn

theorem diskTurn_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
  set s : Set ℝ := {t | Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 0)} with hs
  have h0 : (0 : ℝ) ∈ s := by
    show Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 0)
    have h : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
    rw [h]
    exact (Turn.turn_spec I hI).2
  have key : ∀ t, ∃ δ > 0, ∀ t' ∈ Metric.ball t δ, (t' ∈ s ↔ t ∈ s) := by
    intro t
    obtain ⟨δ, δp, k, hk⟩ := Turn.turn_local I hI t
    have iff0 : ∀ t' ∈ Metric.ball t δ, (t' ∈ s ↔ (2 : ℝ) * π * k = 0) := by
      intro t' ht'
      have := Piece.strip_neBot I hI t'
      refine ⟨fun h => tendsto_nhds_unique (hk t' ht') h, fun h => ?_⟩
      show Tendsto _ _ (𝓝 0)
      rw [← h]
      exact hk t' ht'
    exact ⟨δ, δp, fun t' ht' => (iff0 t' ht').trans (iff0 t (Metric.mem_ball_self δp)).symm⟩
  have ho : IsOpen s := Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, δp, h⟩ := key t
    exact ⟨δ, δp, fun t' ht' => (h t' ht').2 ht⟩
  have hc : IsOpen sᶜ := Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, δp, h⟩ := key t
    exact ⟨δ, δp, fun t' ht' hc => ht ((h t' ht').1 hc)⟩
  have hu : s = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hc, ho⟩ ⟨0, h0⟩
  show y ∈ s
  rw [hu]
  exact mem_univ y

end IGBlueprint.Lib.N78_Mye
