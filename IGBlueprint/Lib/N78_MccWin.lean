import IGBlueprint.Lib.N78_MccCrd

/-!
# Node 78.1, `CatchContStep`: the field in the coordinate

`exists_crd`: for a compact set `K` of the closed half-plane which misses the closed ray of the other side there is a window `V` with a flat side which contains `g '' K`, and
on which each field `h` is the field `h` pulled by `g`, in the coordinate `g⁻¹`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv)
open IGBlueprint.Lib.N72_4Fin IGBlueprint.Lib.N72_4Fin.Mg
open IGBlueprint.Lib.N79_1Fed.Cha (Good real_mem bk bk_left exists_ext exists_turn)

variable {σ : Side} {g : ℂ → ℂ} {a : ℂ → ℝ}

/-- The argument of the derivative of the square. -/
def sa (σ : Side) (ζ : ℂ) : ℝ := (2 * ((σ.sign : ℂ) * ζ)).arg

theorem sa_re {ζ : ℂ} (h : 0 < σ.sign * ζ.re) : 0 < (2 * ((σ.sign : ℂ) * ζ)).re := by
  have : (2 * ((σ.sign : ℂ) * ζ)).re = 2 * (σ.sign * ζ.re) := by simp
  rw [this]; linarith

theorem sa_arg {ζ : ℂ} (h : 0 < σ.sign * ζ.re) : ArgOf (sa σ ζ) (deriv (sq σ) ζ) := by
  rw [(sq_deriv σ ζ).deriv]
  exact N79_1Pos.Ftm.argOf_arg fun e => by have := sa_re h; rw [e] at this; simp at this

theorem sa_cont {ζ : ℂ} (h : 0 < σ.sign * ζ.re) : ContinuousAt (sa σ) ζ :=
  ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl (sa_re h)))) (by fun_prop)

theorem sa_real {t : ℝ} (h : 0 < σ.sign * t) : sa σ (t : ℂ) = 0 := by
  unfold sa
  rw [show (2 : ℂ) * ((σ.sign : ℂ) * (t : ℂ)) = ((2 * (σ.sign * t) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.arg_ofReal_of_nonneg (by linarith)

theorem sq_H {ζ : ℂ} (h : 0 < σ.sign * ζ.re) (h0 : ζ ∈ H) : sq σ ζ ∈ H := by
  show 0 < (sq σ ζ).im
  rw [sq_im]; have : 0 < ζ.im := h0; positivity

theorem crd_of (S : Slt σ g a) {Υ : ℂ → ℂ} {M R₁ : ℝ} (h : Good Υ (σ.sign * M) M) (h1 : 0 < R₁) (h2 : R₁ < M)
    (he : ∀ ζ ∈ ball ((σ.sign * M : ℝ) : ℂ) M, 0 ≤ ζ.im → Υ ζ = g (sq σ ζ)) :
    ∃ Θ : ℂ → ℂ, ∃ θ : ℂ → ℝ, (∀ (k : ℝ) (f : HField), Crd k (jw Υ (σ.sign * M) R₁) (restrictField (vw Υ (σ.sign * M) R₁) f) Θ θ (coordField hWin g a (chi k) f)) ∧
      ∀ ζ ∈ ball ((σ.sign * M : ℝ) : ℂ) M, Θ (Υ ζ) = sq σ ζ := by
  set x := σ.sign * M with hx
  have hM : 0 < M := h.cht.pos
  have hsd : ∀ ζ ∈ ball (x : ℂ) M, 0 < σ.sign * ζ.re := fun ζ hζ => side_ball hζ
  obtain ⟨A, a1, a2, a3⟩ := exists_turn h
  have hsub := sub_ball (x := x) h2
  -- the argument of `g'` over the half disc
  have harg : ∀ ζ ∈ H ∩ ball (x : ℂ) M, a (sq σ ζ) + sa σ ζ = A ζ := fun ζ hζ => by
    have hpre : IsPreconnected (H ∩ ball (x : ℂ) M) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have m1 : MapsTo (sq σ) (H ∩ ball (x : ℂ) M) H := fun ζ hζ => sq_H (hsd ζ hζ.2) hζ.1
    have hc : ContinuousOn (fun ζ => a (sq σ ζ) + sa σ ζ - A ζ) (H ∩ ball (x : ℂ) M) :=
      ((S.lift.1.comp (sq_diff σ).continuous.continuousOn m1).add fun ζ hζ => (sa_cont (hsd ζ hζ.2)).continuousWithinAt).sub (a1.mono inter_subset_right)
    have hd : ∀ ζ ∈ H ∩ ball (x : ℂ) M, ∃ j : ℤ, a (sq σ ζ) + sa σ ζ - A ζ = j * fullTurn := fun ζ hζ => by
      have e1 : Υ =ᶠ[𝓝 ζ] g ∘ sq σ := by
        filter_upwards [(N1_1.isOpen_H.inter isOpen_ball).mem_nhds hζ] with u hu using he u hu.2 (le_of_lt hu.1)
      have e2 : deriv Υ ζ = deriv g (sq σ ζ) * deriv (sq σ) ζ := by
        rw [e1.deriv_eq]
        exact deriv_comp ζ (S.diff.differentiableAt (N1_1.isOpen_H.mem_nhds (m1 hζ))) (sq_diff σ ζ)
      have e3 := argMul (S.lift.2 _ (m1 hζ)) (sa_arg (hsd ζ hζ.2))
      rw [← e2] at e3
      exact N27_1Fin.argOf_diff e3 (a2 ζ hζ.2)
    have hxB : (x : ℂ) ∈ ball (x : ℂ) M := mem_ball_self hM
    have hxs := hsd _ hxB
    rw [Complex.ofReal_re] at hxs
    have hne : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (by simp)
    have hball : ∀ᶠ u in 𝓝[H] (x : ℂ), u ∈ ball (x : ℂ) M := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)
    have t1 : Tendsto (fun u => a (sq σ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      have b1 := S.van (σ.sign * x ^ 2) (by rw [← mul_assoc, sgn_sq', one_mul]; have : x ≠ 0 := fun e => by rw [e, mul_zero] at hxs; exact lt_irrefl _ hxs
                                            positivity)
      refine b1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have b2 := (sq_diff σ).continuous.tendsto (x : ℂ)
        rw [sq_real] at b2
        exact b2.mono_left nhdsWithin_le_nhds
      · filter_upwards [hball, self_mem_nhdsWithin] with u hu hu' using m1 ⟨hu', hu⟩
    have t2 : Tendsto (sa σ) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      have b1 := (sa_cont (σ := σ) (ζ := (x : ℂ)) (by simpa using hxs)).tendsto
      rw [sa_real hxs] at b1
      exact b1.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto A (𝓝[H] (x : ℂ)) (𝓝 0) := by
      have b1 := (a1.continuousAt (isOpen_ball.mem_nhds hxB)).tendsto
      rw [a3 x (by simpa using hM)] at b1
      exact b1.mono_left nhdsWithin_le_nhds
    have t4 := (t1.add t2).sub t3
    simp only [add_zero, sub_zero] at t4
    have t5 : Tendsto (fun u => a (sq σ u) + sa σ u - A u) (𝓝[H] (x : ℂ)) (𝓝 (a (sq σ ζ) + sa σ ζ - A ζ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hball] with u hu hu'
      exact N29_1.connected_turn_constant hpre hc hd hζ ⟨hu, hu'⟩
    linarith [tendsto_nhds_unique t4 t5]
  set b := bk Υ x M with hb
  have bl : ∀ ζ ∈ ball (x : ℂ) M, b (Υ ζ) = ζ := fun ζ hζ => bk_left h hζ
  have bd : ∀ ζ ∈ ball (x : ℂ) M, HasDerivAt b (deriv Υ ζ)⁻¹ (Υ ζ) := fun ζ hζ => by
    have h3 := SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_ball h.cht.diff h.cht.inj bl ⟨ζ, hζ, rfl⟩
    rwa [bl ζ hζ] at h3
  have hdj := fun w => mem_dj (w := w) h h2
  have hp := vw_pts h h2
  have sqd : ∀ ζ ∈ ball (x : ℂ) M, HasDerivAt (fun w => sq σ (b w)) (deriv (sq σ) ζ * (deriv Υ ζ)⁻¹) (Υ ζ) := fun ζ hζ => by
    have b1 : HasDerivAt (sq σ) (deriv (sq σ) ζ) (b (Υ ζ)) := by rw [bl ζ hζ]; exact (sq_diff σ ζ).hasDerivAt
    exact b1.comp (Υ ζ) (bd ζ hζ)
  have hA : ∀ ζ ∈ ball (x : ℂ) M, ContinuousAt (fun w => sa σ (b w) - A (b w)) (Υ ζ) := fun ζ hζ => by
    have b1 := (bd ζ hζ).continuousAt
    refine ContinuousAt.sub ?_ ?_
    · exact ContinuousAt.comp (g := sa σ) (by rw [bl ζ hζ]; exact sa_cont (hsd ζ hζ)) b1
    · exact ContinuousAt.comp (g := A) (by rw [bl ζ hζ]; exact a1.continuousAt (isOpen_ball.mem_nhds hζ)) b1
  have hcrdD : DifferentiableOn ℂ (fun w => sq σ (b w)) (points (vw Υ x R₁)) := by
    rw [hp]; rintro _ ⟨ζ, hζ, rfl⟩
    exact (sqd ζ (hsub hζ.2)).differentiableAt.differentiableWithinAt
  have hcrdI : InjOn (fun w => sq σ (b w)) (dJ (vw Υ x R₁) (jw Υ x R₁)) := by
    intro u hu v hv e
    obtain ⟨ζ, c1, -, rfl⟩ := (hdj u).1 hu
    obtain ⟨ξ, c2, -, rfl⟩ := (hdj v).1 hv
    have e : sq σ (b (Υ ζ)) = sq σ (b (Υ ξ)) := e
    rw [bl ζ (hsub c1), bl ξ (hsub c2)] at e
    rw [sq_inj σ (hsd ζ (hsub c1)) (hsd ξ (hsub c2)) e]
  have hcrdM : MapsTo (fun w => sq σ (b w)) (points (vw Υ x R₁)) H := by
    rw [hp]; rintro _ ⟨ζ, hζ, rfl⟩
    show sq σ (b (Υ ζ)) ∈ H
    rw [bl ζ (hsub hζ.2)]; exact sq_H (hsd ζ (hsub hζ.2)) hζ.1
  have hcrdL : Lift (points (vw Υ x R₁)) (fun w => sq σ (b w)) (fun w => sa σ (b w) - A (b w)) := by
    rw [hp]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ζ, hζ, rfl⟩; exact (hA ζ (hsub hζ.2)).continuousWithinAt
    · rintro _ ⟨ζ, hζ, rfl⟩
      have c1 := hsub hζ.2
      rw [(sqd ζ c1).deriv]
      show ArgOf (sa σ (b (Υ ζ)) - A (b (Υ ζ))) _
      rw [bl ζ c1, sub_eq_add_neg]
      exact argMul (sa_arg (hsd ζ c1)) (argInv (a2 ζ c1))
  refine ⟨fun w => sq σ (b w), fun w => sa σ (b w) - A (b w), fun k f => ⟨flt_vw h h1 h2, ?_, hcrdI, hcrdD, hcrdM, ?_, ?_, hcrdL, ?_, ?_⟩, fun ζ hζ => by
    show sq σ (b (Υ ζ)) = _; rw [bl ζ hζ]⟩
  · intro w hw
    obtain ⟨ζ, c1, -, rfl⟩ := (hdj w).1 hw
    exact (sqd ζ (hsub c1)).continuousAt.continuousWithinAt
  · rintro y ⟨ζ, c1, c2⟩
    show (sq σ (b y)).im = 0
    rw [← c2, bl ζ (hsub c1), sq_im, real_back h (hsub c1) (by rw [c2]; simp), mul_zero]
  · rw [jw_eq h h2]
    have hm : ∀ t ∈ Ioo (x - R₁) (x + R₁), ((t : ℝ) : ℂ) ∈ ball (x : ℂ) M := fun t ht =>
      hsub (real_mem.2 (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    have c1 := ((g_mono h h2).lt_iff_lt hs ht).1 hst
    have c2 : ∀ t ∈ Ioo (x - R₁) (x + R₁), b (((Υ t).re : ℝ) : ℂ) = t := fun t ht => by
      rw [← of_im (h.cht.real t (real_mem.1 (hm t ht)))]; exact bl _ (hm t ht)
    show (sq σ (b (((Υ s).re : ℝ) : ℂ))).re < (sq σ (b (((Υ t).re : ℝ) : ℂ))).re
    rw [c2 s hs, c2 t ht, sq_real, sq_real, Complex.ofReal_re, Complex.ofReal_re]
    have d1 := hsd _ (hm s hs)
    have d2 := hsd _ (hm t ht)
    rw [Complex.ofReal_re] at d1 d2
    rcases sgn_cases σ with e | e <;> rw [e] at d1 d2 ⊢ <;> nlinarith
  · rintro y ⟨ζ, c1, c2⟩
    have c3 := of_im (real_back h (hsub c1) (by rw [c2]; simp))
    have c4 := (hA ζ (hsub c1)).tendsto
    have c5 : sa σ (b (Υ ζ)) - A (b (Υ ζ)) = 0 := by
      have d1 := hsd ζ (hsub c1)
      rw [bl ζ (hsub c1), c3, sa_real d1, a3 _ (real_mem.1 (c3 ▸ hsub c1)), sub_zero]
    simp only [c5] at c4
    rw [c2] at c4
    exact c4.mono_left nhdsWithin_le_nhds
  · have c1 : coordField (vw Υ x R₁) (fun w => sq σ (b w)) (fun w => sa σ (b w) - A (b w)) (chi k) (coordField hWin g a (chi k) f) =
        coordField (vw Υ x R₁) (fun w => w) (fun _ => 0) (chi k) f := by
      refine N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) S.diff S.inj S.maps S.lift.1 hcrdD
        (hcrdI.mono subset_union_left) hcrdM hcrdL.1 ?_ ?_ f
      · rw [hp]; rintro _ ⟨ζ, hζ, rfl⟩
        show g (sq σ (b (Υ ζ))) = Υ ζ
        rw [bl ζ (hsub hζ.2), he ζ (hsub hζ.2) (le_of_lt hζ.1)]
      · rw [hp]; rintro _ ⟨ζ, hζ, rfl⟩
        show a (sq σ (b (Υ ζ))) + (sa σ (b (Υ ζ)) - A (b (Υ ζ))) = 0
        rw [bl ζ (hsub hζ.2)]
        linarith [harg ζ ⟨hζ.1, hsub hζ.2⟩]
    rw [c1, ← N79_1PosSta.pull_restrict (U := hWin) (flt_vw h h1 h2).up]
    unfold coordField
    exact N21_2Fin.pullAdd_congr_window f (fun _ _ => rfl) fun _ _ => by simp

/-- **The window of a compact set.** -/
theorem exists_crd (S : Slt σ g a) {K : Set ℂ} (hK : IsCompact K) (hc : ∀ w ∈ K, 0 ≤ w.im ∧ (w.im = 0 → 0 < σ.sign * w.re)) :
    ∃ (R : ℝ) (V : Window) (J : Set ℝ) (Θ : ℂ → ℂ) (θ : ℂ → ℝ), points V ⊆ points (hb 0 R) ∧
      (∀ (k : ℝ) (f : HField), Crd k J (restrictField V (restrictField (hb 0 R) f)) Θ θ (coordField hWin g a (chi k) f)) ∧
      ∀ w ∈ K, g w ∈ dJ V J ∧ Θ (g w) = w := by
  obtain ⟨M, R₁, h1, h2, hfit⟩ := fit hK hc
  have hM := h1.trans h2
  have hsd : ∀ ζ ∈ ball ((σ.sign * M : ℝ) : ℂ) M, 0 < σ.sign * ζ.re := fun ζ hζ => side_ball hζ
  have m1 : MapsTo (sq σ) (H ∩ ball ((σ.sign * M : ℝ) : ℂ) M) H := fun ζ hζ => sq_H (hsd ζ hζ.2) hζ.1
  obtain ⟨Υ, hG, he⟩ := exists_ext (ψ := fun ζ => g (sq σ ζ)) (x := σ.sign * M) hM (S.diff.comp (sq_diff σ).differentiableOn m1)
    (fun u hu v hv e => sq_inj σ (hsd u hu.2) (hsd v hv.2) (S.inj (m1 hu) (m1 hv) e))
    (S.cont.comp (sq_diff σ).continuous.continuousOn fun ζ hζ => by
      show 0 ≤ (sq σ ζ).im
      have b1 := hsd ζ hζ.2
      have b2 : 0 ≤ ζ.im := hζ.1
      rw [sq_im]; positivity)
    (fun ζ hζ h0 => by
      have b1 := hsd ζ hζ
      show (g (sq σ ζ)).im = 0
      rw [of_im h0, sq_real]
      refine S.real _ ?_
      have : ζ.re ≠ 0 := fun e => by rw [e, mul_zero] at b1; exact lt_irrefl _ b1
      rw [← mul_assoc, sgn_sq', one_mul]; positivity)
    fun ζ hζ => S.maps (m1 hζ)
  obtain ⟨Θ, θ, c1, c2⟩ := crd_of S hG h1 h2 he
  obtain ⟨B, hB⟩ := ((isCompact_closedBall ((σ.sign * M : ℝ) : ℂ) R₁).image_of_continuousOn
    (hG.cht.diff.continuousOn.mono (closedBall_subset_ball h2))).isBounded.exists_norm_le
  have hV : points (vw Υ (σ.sign * M) R₁) ⊆ points (hb 0 (B + 1)) := by
    intro w hw
    have b1 := (flt_vw hG h1 h2).up hw
    rw [vw_pts hG h2] at hw
    obtain ⟨ζ, hζ, rfl⟩ := hw
    have b2 := hB _ (mem_image_of_mem Υ (ball_subset_closedBall hζ.2))
    exact mem_hb.2 ⟨b1, by simpa using b2.trans_lt (lt_add_one B)⟩
  refine ⟨B + 1, vw Υ (σ.sign * M) R₁, jw Υ (σ.sign * M) R₁, Θ, θ, hV, fun k f => ?_, fun w hw => ?_⟩
  · rw [N79_1FedRwl.restrict_twice hV (fun w hw => (mem_hb.1 hw).1) f]; exact c1 k f
  · obtain ⟨ζ, b1, b2, rfl⟩ := hfit w hw
    have b3 := sub_ball h2 b1
    rw [← he ζ b3 b2]
    exact ⟨(mem_dj hG h2).2 ⟨ζ, b1, b2, rfl⟩, c2 ζ b3⟩

end IGBlueprint.Lib.N78_Mcc
