import IGBlueprint.Lib.N29_7WallsChart
import IGBlueprint.Lib.N29_7Ends
import IGBlueprint.Lib.N27_5BankBoundary
import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N27_1ChartIdent
import IGBlueprint.Lib.N62_4ImReflection

/-! The corrected terminal mean is determined at every point of a wall by its values on a dense
set of wall points: after reflecting the disk chart across the wall, the winding terms of the
exterior field and of the lens cancel, and only the two marked points of the circle remain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6

/-- The principal angle of `1 - z e^{-iθ}` is continuous on the closed disc away from
`e^{iθ}`. -/
theorem continuousAt_pointAngle {θ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hne : ζ ≠ cis θ) :
    ContinuousAt (fun z : ℂ => (1 - z * cis (-θ)).arg) ζ := by
  have hu : ‖ζ * cis (-θ)‖ ≤ 1 := by
    rw [norm_mul, cis, norm_exp_ofReal_mul_I, mul_one]
    exact hζ
  have hmem : (1 - ζ * cis (-θ)) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_contra hc
    rw [not_or, not_lt, not_not, sub_re, one_re, sub_im, one_im] at hc
    have hre : (ζ * cis (-θ)).re = 1 :=
      le_antisymm ((re_le_norm _).trans hu) (by linarith [hc.1])
    have him : (ζ * cis (-θ)).im = 0 := by linarith [hc.2]
    have h1 : ζ * cis (-θ) = 1 := Complex.ext (by simpa using hre) (by simpa using him)
    refine hne ?_
    have h2 : cis (-θ) * cis θ = 1 := by
      rw [cis, cis, ← Complex.exp_add, ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc ζ = ζ * (cis (-θ) * cis θ) := by rw [h2, mul_one]
      _ = cis θ := by rw [← mul_assoc, h1, one_mul]
  exact (continuousAt_arg hmem).comp (f := fun z : ℂ => 1 - z * cis (-θ))
    (by fun_prop)

/-- The angle of `1 - e^{iη}` on the two sides of `η = 0`. -/
theorem arg_one_sub_cis {η s : ℝ} (hs : s = 1 ∧ 0 < η ∧ η < π ∨ s = -1 ∧ η < 0 ∧ -π < η) :
    (1 - cis η).arg = η / 2 - s * (π / 2) := by
  have key : 1 - cis η = ((2 * s * Real.sin (η / 2) : ℝ) : ℂ) *
      (Complex.cos ((η / 2 - s * (π / 2) : ℝ)) + Complex.sin ((η / 2 - s * (π / 2) : ℝ)) * I) := by
    have hs2 : s = 1 ∨ s = -1 := by
      rcases hs with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have h1 : cis η = cis (η / 2) * cis (η / 2) := by
      rw [cis, cis, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.cos ((η / 2 : ℝ) : ℂ) ^ 2 + Complex.sin ((η / 2 : ℝ) : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    have h3 : cis (η / 2) = Complex.cos ((η / 2 : ℝ) : ℂ) + Complex.sin ((η / 2 : ℝ) : ℂ) * I := by
      rw [cis, Complex.exp_mul_I]
    rw [h1, h3]
    rcases hs2 with rfl | rfl
    · rw [one_mul]
      push_cast at h2 ⊢
      rw [Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two]
      linear_combination -h2 - Complex.sin ((η : ℂ) / 2) ^ 2 * I_sq
    · rw [neg_one_mul, sub_neg_eq_add]
      push_cast at h2 ⊢
      rw [Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two]
      linear_combination -h2 - Complex.sin ((η : ℂ) / 2) ^ 2 * I_sq
  have hpos : 0 < 2 * s * Real.sin (η / 2) := by
    rcases hs with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
    · have := Real.sin_pos_of_pos_of_lt_pi (x := η / 2) (by linarith) (by linarith [Real.pi_pos])
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := η / 2) (by linarith)
        (by linarith [Real.pi_pos])
      linarith
  have hrange : η / 2 - s * (π / 2) ∈ Ioc (-π) π := by
    rcases hs with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [key]
  exact Complex.arg_mul_cos_add_sin_mul_I hpos hrange

/-- **The wall values propagate from a dense set.** -/
theorem wall_reflect_limit {p : Seed} (hp : p.good) {u v : ℝ} {a : Ray} {l : Lens} {t : ℚ}
    (hu : reciprocalDisk ((Ray.atClock ⊤ a (t:ℝ)).trace t) t ((Ray.atClock ⊤ a (t:ℝ)).inv t))
    (hturn : PairLift (closure H \ {0}) l.liftMap l.turn)
    (hd : DifferentiableOn ℂ l.liftMap H) (h0 : ∀ z ∈ H, deriv l.liftMap z ≠ 0)
    (hinj : InjOn l.project H)
    (hm : ∀ z ∈ H, l.project z ∈ (Ray.atClock ⊤ a (t:ℝ)).exterior t)
    {α β c : ℝ}
    (hlim : ∀ y ∈ Ioo α β, Tendsto l.project (𝓝[H] (y:ℂ)) (𝓝 (l.project y)) ∧
      l.project y ∉ (Ray.atClock ⊤ a (t:ℝ)).exterior t)
    (hS : Ioo α β ⊆ closure {y : ℝ | y ∈ Ioo α β ∧
      Tendsto (chartMean p u v a t l) (𝓝[H] (y:ℂ)) (𝓝 c)}) :
    ∀ x ∈ Ioo α β, Tendsto (chartMean p u v a t l) (𝓝[H] (x:ℂ)) (𝓝 c) := by
  intro x hx
  set e := Ray.atClock ⊤ a (t:ℝ) with he
  have hH : IsOpen (H : Set ℂ) := isOpen_lt continuous_const continuous_im
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) δ → y ∈ Ioo α β := by
    refine ⟨min (x - α) (β - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]),
      fun y hy => ?_⟩
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at hy
    exact ⟨by linarith [hy.1, min_le_left (x - α) (β - x)],
      by linarith [hy.2, min_le_right (x - α) (β - x)]⟩
  set S := ball (x:ℂ) δ ∩ H with hSdef
  have hSo : IsOpen S := isOpen_ball.inter hH
  set F : ℂ → ℂ := fun z => e.jCoord t (l.project z) with hFdef
  have hprojd : ∀ z ∈ (H : Set ℂ), HasDerivAt l.project
      (Complex.exp (l.liftMap z) * deriv l.liftMap z) z := fun z hz =>
    ((hd.differentiableAt (hH.mem_nhds hz)).hasDerivAt).cexp
  have hFder : ∀ z ∈ S, HasDerivAt F ((deriv (N21_3.chart (e.inv t)) (F z))⁻¹ *
      (Complex.exp (l.liftMap z) * deriv l.liftMap z)) z := fun z hz =>
    (hasDerivAt_jCoord hu (hm z hz.2)).comp z (hprojd z hz.2)
  have hFd : DifferentiableOn ℂ F S := fun z hz =>
    (hFder z hz).differentiableAt.differentiableWithinAt
  have hF0 : ∀ z ∈ S, F z ≠ 0 := fun z hz => (jCoord_mem hu (hm z hz.2)).2
  have hF1 : ∀ z ∈ S, F z ∈ ball (0:ℂ) 1 := fun z hz => (jCoord_mem hu (hm z hz.2)).1
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hmid : (x : ℂ) + (δ / 2 : ℝ) * I ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < ((x : ℂ) + (δ / 2 : ℝ) * I).im
      simpa using hδ
  -- a logarithm of the disk chart, reflected across the wall
  haveI : ContractibleSpace S := hSc.contractibleSpace ⟨_, hmid⟩
  haveI : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨lg, hlc, hle⟩ := N27_5.exists_continuous_log (fun w : S => F w)
    hFd.continuousOn.restrict (fun w => hF0 w w.2)
  set h : ℂ → ℂ := fun w => if hw : w ∈ S then lg ⟨w, hw⟩ else 0 with hh
  have hhe : ∀ w ∈ S, Complex.exp (h w) = F w := fun w hw => by
    rw [hh]; simp only [dif_pos hw]; exact hle ⟨w, hw⟩
  have hhc : ContinuousOn h S := by
    rw [continuousOn_iff_continuous_restrict]
    refine hlc.congr fun w => ?_
    simp only [restrict_apply, hh, dif_pos w.2, Subtype.coe_eta]
  have hhd : DifferentiableOn ℂ h S := by
    intro w hw
    have hN := hSo.mem_nhds hw
    have hcont : ContinuousAt h w := hhc.continuousAt hN
    have hFat : DifferentiableAt ℂ F w := hFd.differentiableAt hN
    have hw0 : F w ≠ 0 := hF0 w hw
    set k : ℂ → ℂ := fun v => h w + log (F v / F w) with hk
    have hkd : DifferentiableAt ℂ k w := by
      refine ((hFat.div_const _).clog ?_).const_add _
      rw [div_self hw0]; exact one_mem_slitPlane
    have heq : h =ᶠ[𝓝 w] k := by
      have him : ∀ᶠ v in 𝓝 w, (h v - h w).im ∈ Ioo (-π) π := by
        have h1 : Tendsto (fun v => (h v - h w).im) (𝓝 w) (𝓝 0) := by
          have h2 := continuous_im.continuousAt.tendsto.comp
            (hcont.tendsto.sub (tendsto_const_nhds (x := h w)))
          rw [sub_self, zero_im] at h2
          exact h2
        exact h1.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
      filter_upwards [hN, him] with v hv hvi
      have h3 : F v / F w = Complex.exp (h v - h w) := by
        rw [Complex.exp_sub, hhe v hv, hhe w hw]
      rw [hk]; dsimp only
      rw [h3, Complex.log_exp hvi.1 hvi.2.le, add_sub_cancel]
    exact (hkd.congr_of_eventuallyEq heq).differentiableWithinAt
  set P : ℂ → ℂ := fun w => -I * h w with hP
  have hPd : DifferentiableOn ℂ P S := hhd.const_mul _
  have hPim : ∀ w ∈ S, (P w).im = -Real.log ‖F w‖ := fun w hw => by
    have h2 : Real.log ‖F w‖ = (h w).re := by
      rw [← hhe w hw, norm_exp, Real.log_exp]
    rw [h2, hP]; simp
  obtain ⟨G, hGd, hGP, hGr⟩ := N62_4.reflection_of_im_limit hδ hPd (fun y hy => by
    have hyI := hδI y hy
    obtain ⟨hpl, hpne⟩ := hlim y hyI
    have hev : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ S := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),
        self_mem_nhdsWithin] with w h1 h2 using ⟨h1, h2⟩
    haveI : (𝓝[H] (y : ℂ)).NeBot := N27_5.neBot_upper y
    have hn : Tendsto (fun w => ‖F w‖) (𝓝[H] (y : ℂ)) (𝓝 1) := by
      rw [tendsto_iff_ultrafilter]
      intro v hv
      have h1 : ∀ᶠ w in (v : Filter ℂ), F w ∈ closedBall (0 : ℂ) 1 := by
        filter_upwards [hev.filter_mono hv] with w hw
        exact ball_subset_closedBall (hF1 w hw)
      obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
        (v.map F) (le_principal_iff.2 (mem_map.2 h1))
      have h2 := N27_5.coord_cluster hu (l := (v : Filter ℂ)) (F := F) (z := l.project)
        ((hev.filter_mono hv).mono fun w hw => hm w hw.2) (Eventually.of_forall fun _ => rfl)
        hζ (hpl.mono_left hv) hpne
      have h3 := (continuous_norm.tendsto ζ).comp (show Tendsto F v (𝓝 ζ) from hζ)
      rwa [h2.1] at h3
    have h1 : Tendsto (fun w => -Real.log ‖F w‖) (𝓝[H] (y : ℂ)) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hn).neg
      simpa [Function.comp_def] using this
    refine h1.congr' ?_
    filter_upwards [hev] with w hw using (hPim w hw).symm)
  have hFG : ∀ w ∈ S, F w = Complex.exp (I * G w) := fun w hw => by
    have h1 : G w = P w := hGP hw
    rw [h1, hP]
    dsimp only
    rw [← hhe w hw]
    congr 1
    linear_combination (h w) * I_sq
  have hxB : (x : ℂ) ∈ ball (x:ℂ) δ := mem_ball_self hδ
  -- the reflected chart has nonzero derivative on the wall
  have hGder : ContinuousOn (deriv G) (ball (x:ℂ) δ) :=
    (hGd.deriv isOpen_ball).continuousOn
  have hd0 : deriv G x ≠ 0 := by
    have h1 : deriv (fun z : ℂ => -G (x + z)) 0 ≠ 0 := by
      have hmem : ∀ z ∈ ball (0:ℂ) δ, (x:ℂ) + z ∈ ball (x:ℂ) δ := fun z hz => by
        rw [mem_ball, dist_self_add_left]
        rwa [mem_ball, dist_zero_right] at hz
      refine N27_5.deriv_ne_zero_of_im_neg hδ ?_ ?_ ?_
      · exact (hGd.comp (differentiableOn_id.const_add _) hmem).neg
      · intro z hz hz0
        rw [neg_im, hGr _ (hmem z hz) (by simp [hz0]), neg_zero]
      · intro z hz hz0
        have hzS : (x:ℂ) + z ∈ S := ⟨hmem z hz, show 0 < ((x:ℂ) + z).im by simpa using hz0⟩
        have h2 : G (x + z) = P (x + z) := hGP hzS
        have h3 : Real.log ‖F (x + z)‖ < 0 := by
          refine Real.log_neg (norm_pos_iff.2 (hF0 _ hzS)) ?_
          have := hF1 _ hzS
          rwa [mem_ball, dist_zero_right] at this
        rw [neg_im, h2, hPim _ hzS, neg_neg]
        exact h3
    intro h2
    refine h1 ?_
    have h3 : DifferentiableAt ℂ G (x + 0) := by
      rw [add_zero]
      exact hGd.differentiableAt (isOpen_ball.mem_nhds hxB)
    have h4 : HasDerivAt (fun z : ℂ => -G (x + z)) (-deriv G (x + 0)) 0 :=
      (h3.hasDerivAt.comp_const_add (x:ℂ) 0).neg
    rw [h4.deriv, add_zero, h2, neg_zero]
  obtain ⟨ρ, hρ, hρδ, hslit⟩ : ∃ ρ > 0, ρ ≤ δ ∧
      ∀ z ∈ ball (x:ℂ) ρ, deriv G z / deriv G x ∈ slitPlane := by
    have h1 : ContinuousAt (fun z => deriv G z / deriv G x) x :=
      (hGder.continuousAt (isOpen_ball.mem_nhds hxB)).div_const _
    have h2 : ∀ᶠ z in 𝓝 (x:ℂ), deriv G z / deriv G x ∈ slitPlane := by
      refine h1.eventually (isOpen_slitPlane.mem_nhds ?_)
      simp only [div_self hd0]
      exact one_mem_slitPlane
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    exact ⟨min ρ δ, lt_min hρ hδ, min_le_right _ _,
      fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  set S' := ball (x:ℂ) ρ ∩ H with hS'def
  have hS'S : S' ⊆ S := inter_subset_inter_left _ (ball_subset_ball hρδ)
  have hS'c : IsPreconnected S' :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  set β' : ℂ → ℝ := fun z => (deriv G z / deriv G x).arg + (deriv G x).arg with hβ'
  have hβc : ContinuousOn β' (ball (x:ℂ) ρ) := by
    refine ContinuousOn.add ?_ continuousOn_const
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_arg (hslit z hz)).comp (f := fun z => deriv G z / deriv G x) ?_
    exact (hGder.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball hρδ hz))).div_const _
  have hβcis : ∀ z ∈ ball (x:ℂ) ρ, deriv G z = (‖deriv G z‖ : ℂ) * cis (β' z) := by
    intro z hz
    have h1 := Complex.norm_mul_exp_arg_mul_I (deriv G z / deriv G x)
    have h2 := Complex.norm_mul_exp_arg_mul_I (deriv G x)
    have h3 : deriv G z = deriv G z / deriv G x * deriv G x := (div_mul_cancel₀ _ hd0).symm
    have h4 : ‖deriv G z‖ = ‖deriv G z / deriv G x‖ * ‖deriv G x‖ := by
      rw [← norm_mul, ← h3]
    calc deriv G z = deriv G z / deriv G x * deriv G x := h3
      _ = ((‖deriv G z / deriv G x‖ : ℂ) * Complex.exp ((deriv G z / deriv G x).arg * I))
          * ((‖deriv G x‖ : ℂ) * Complex.exp ((deriv G x).arg * I)) := by rw [h1, h2]
      _ = (‖deriv G z‖ : ℂ) * cis (β' z) := by
          rw [h4]
          simp only [hβ', cis]
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
  -- the two phases
  set Q : ℂ → ℂ := e.extLog t (fun x => x * e.jCoord t x / Real.exp t) with hQ
  set L : ℂ → ℂ := e.extLog t (fun x => -x ^ 2 * deriv (e.jCoord t) x / Real.exp t) with hL
  have hQd : DifferentiableOn ℂ Q (e.exterior t) := (extLog_Q_spec hu).1
  have hLd : DifferentiableOn ℂ L (e.exterior t) := (extLog_L_spec hu).1
  have hprojc : ContinuousOn l.project S' := fun z hz =>
    (hprojd z hz.2).continuousAt.continuousWithinAt
  have hmaps : MapsTo l.project S' (e.exterior t) := fun z hz => hm z hz.2
  have hlmc : ContinuousOn (fun z => (l.liftMap z).im) S' :=
    continuous_im.comp_continuousOn (hd.continuousOn.mono fun z hz => hz.2)
  have hGc' : ContinuousOn (fun z => (G z).re) S' :=
    continuous_re.comp_continuousOn (hGd.continuousOn.mono fun z hz =>
      ball_subset_ball hρδ hz.1)
  have hA := lens_argLift l hturn hd h0
  have hargc : ContinuousOn l.argument S' := hA.1.mono fun z hz => hz.2
  set dQ : ℂ → ℝ := fun z => (Q (l.project z)).im - (l.liftMap z).im - (G z).re with hdQ
  set dL : ℂ → ℝ := fun z => (L (l.project z)).im + l.argument z - (l.liftMap z).im
    - (G z).re - β' z + π / 2 with hdL
  have hphase : ∀ z ∈ S', (∃ n : ℤ, dQ z = n * fullTurn) ∧ (∃ n : ℤ, dL z = n * fullTurn) ∧
      (Q (l.project z)).re = (l.liftMap z).re - (G z).im - t := by
    intro z hz
    have hzS := hS'S hz
    have hwp : F z ∈ (N21_3.puncDisc : Set ℂ) := jCoord_mem hu (hm z hz.2)
    have hch : N21_3.chart (e.inv t) (F z) = l.project z := chart_jCoord hu (hm z hz.2)
    obtain ⟨hQa, hQr, hLa⟩ := chartTerm_phase hu hwp
    rw [hch] at hQa hQr hLa
    rw [← hQ] at hQa hQr
    rw [← hL] at hLa
    have hproj : l.project z = (Real.exp (l.liftMap z).re : ℂ) * cis (l.liftMap z).im := by
      change Complex.exp (l.liftMap z) = _
      rw [cis, ofReal_exp, ← Complex.exp_add, re_add_im]
    have hFz : F z = (Real.exp (-(G z).im) : ℂ) * cis (G z).re := by
      rw [hFG z hzS, cis, ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← re_add_im (G z)]
      push_cast
      linear_combination ((G z).im : ℂ) * I_sq
    have hFn : ‖F z‖ = Real.exp (-(G z).im) := by
      rw [hFz, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), cis,
        norm_exp_ofReal_mul_I, mul_one]
    have hpn : ‖l.project z‖ = Real.exp (l.liftMap z).re := by
      change ‖Complex.exp (l.liftMap z)‖ = _
      rw [norm_exp]
    have turn : ∀ x y : ℝ, cis x = cis y → ∃ n : ℤ, x - y = n * fullTurn := by
      intro x y hxy
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
      refine ⟨n, ?_⟩
      have h1 := congrArg Complex.im hn
      simp at h1
      rw [h1, fullTurn]
      ring
    have unit : ∀ (w : ℂ) (x y r : ℝ), 0 < r → ArgOf x w → w = (r : ℂ) * cis y →
        ∃ n : ℤ, x - y = n * fullTurn := by
      intro w x y r hr hw hwy
      refine turn x y ?_
      have h1 : ‖w‖ = r := by
        rw [hwy, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr, cis,
          norm_exp_ofReal_mul_I, mul_one]
      have h2 := hw.2
      rw [h1] at h2
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') (h2.symm.trans hwy)
    refine ⟨?_, ?_, ?_⟩
    · have h1 : l.project z * F z = (Real.exp (l.liftMap z).re * Real.exp (-(G z).im) : ℝ)
          * cis ((l.liftMap z).im + (G z).re) := by
        rw [hproj, hFz, cis, cis, cis]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      obtain ⟨n, hn⟩ := unit _ _ _ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hQa h1
      exact ⟨n, by rw [hdQ]; dsimp only; linarith⟩
    · have hFd1 := hFder z hzS
      have hFd2 : HasDerivAt F (F z * (I * deriv G z)) z := by
        have h1 : HasDerivAt (fun w => Complex.exp (I * G w))
            (Complex.exp (I * G z) * (I * deriv G z)) z :=
          ((hGd.differentiableAt (isOpen_ball.mem_nhds hzS.1)).hasDerivAt.const_mul I).cexp
        rw [← hFG z hzS] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hSo.mem_nhds hzS] with w hw using hFG w hw
      have hder := hFd1.unique hFd2
      have hch0 : (deriv (N21_3.chart (e.inv t)) (F z))⁻¹ ≠ 0 := fun h1 =>
        hLa.1 (by rw [h1, mul_zero])
      have hG0 : deriv G z ≠ 0 := by
        intro h1
        rw [h1, mul_zero, mul_zero] at hder
        rcases mul_eq_zero.1 hder with h2 | h2
        · exact hch0 h2
        · exact mul_ne_zero (Complex.exp_ne_zero _) (h0 z hz.2) h2
      have hlm0 := h0 z hz.2
      have harg := hA.2 z hz.2
      have hlmd : deriv l.liftMap z = (‖deriv l.liftMap z‖ : ℂ) * cis (l.argument z) := by
        have h1 : cis (l.argument z) = deriv l.liftMap z / ‖deriv l.liftMap z‖ := harg
        rw [h1, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hlm0))]
      have hGd' := hβcis z hz.1
      have hW : -(l.project z) ^ 2 * (deriv (N21_3.chart (e.inv t)) (F z))⁻¹ =
          ((Real.exp (l.liftMap z).re * Real.exp (-(G z).im) * ‖deriv G z‖
              / ‖deriv l.liftMap z‖ : ℝ) : ℂ)
            * cis ((l.liftMap z).im + (G z).re + β' z - π / 2 - l.argument z) := by
        have h1 : (deriv (N21_3.chart (e.inv t)) (F z))⁻¹ =
            F z * (I * deriv G z) / (Complex.exp (l.liftMap z) * deriv l.liftMap z) := by
          rw [eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) hlm0)]
          exact hder
        have h2 : -(l.project z) ^ 2 * (F z * (I * deriv G z) /
              (Complex.exp (l.liftMap z) * deriv l.liftMap z)) =
            -(l.project z) * (F z * (I * deriv G z) / deriv l.liftMap z) := by
          change -(Complex.exp (l.liftMap z)) ^ 2 * _ = -(Complex.exp (l.liftMap z)) * _
          field_simp
        have h3 : -I = cis (-(π / 2)) := by
          rw [cis]
          push_cast
          rw [neg_mul, Complex.exp_neg]
          rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        have h4 : cis ((l.liftMap z).im + (G z).re + β' z - π / 2 - l.argument z) =
            cis (l.liftMap z).im * cis (G z).re * cis (β' z) * cis (-(π / 2))
              / cis (l.argument z) := by
          rw [eq_div_iff (show cis (l.argument z) ≠ 0 from Complex.exp_ne_zero _)]
          simp only [cis, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hGn : (‖deriv l.liftMap z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hlm0)
        have h5 : cis (l.argument z) ≠ 0 := Complex.exp_ne_zero _
        rw [h1, h2, h4, ← h3, hproj, hFz]
        conv_lhs => rw [hGd', hlmd]
        simp only [norm_mul, norm_real, norm_norm, Real.norm_eq_abs, cis, norm_exp_ofReal_mul_I,
          mul_one, abs_norm]
        rw [← cis, ← cis, ← cis, ← cis]
        push_cast
        field_simp
      obtain ⟨n, hn⟩ := unit _ _ _ _ (div_pos (mul_pos (mul_pos (Real.exp_pos _)
        (Real.exp_pos _)) (norm_pos_iff.2 hG0)) (norm_pos_iff.2 hlm0)) hLa hW
      exact ⟨n, by rw [hdL]; dsimp only; linarith⟩
    · rw [hQr, hpn, hFn, Real.log_exp, Real.log_exp]
      ring
  have hz₀ : (x:ℂ) + (ρ / 2 : ℝ) * I ∈ S' := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < ((x : ℂ) + (ρ / 2 : ℝ) * I).im
      simpa using hρ
  set z₀ : ℂ := (x:ℂ) + (ρ / 2 : ℝ) * I with hz₀def
  have hQconst : ∀ z ∈ S', dQ z = dQ z₀ := fun z hz => by
    refine turn_const hS'c ?_ (fun w hw => (hphase w hw).1) hz hz₀
    exact ((continuous_im.comp_continuousOn (hQd.continuousOn.comp hprojc hmaps)).sub hlmc).sub
      hGc'
  have hLconst : ∀ z ∈ S', dL z = dL z₀ := fun z hz => by
    refine turn_const hS'c ?_ (fun w hw => (hphase w hw).2.1) hz hz₀
    exact ((((((continuous_im.comp_continuousOn (hLd.continuousOn.comp hprojc hmaps)).add
      hargc).sub hlmc).sub hGc').sub (hβc.mono inter_subset_left)).add continuousOn_const)
  -- the regular part and the two marked points
  set w₁ : ℝ := -e.U t with hw₁
  set w₂ : ℝ := -e.V t with hw₂
  set k₁ : ℝ := 2 / Real.sqrt p.q with hk₁
  set k₂ : ℝ := p.ρ / Real.sqrt p.q with hk₂
  set C₀ : ℝ := p.C - (w₁ + p.ρ * w₂ / 2) / Real.sqrt p.q + p.a * dQ z₀
    - p.σ * (dL z₀ - π / 2) - π * p.σ + (v - u) * p.σ with hC₀
  set g : ℂ → ℝ := fun z => C₀ + (p.a - p.σ) * (G z).re - p.σ * β' z - p.b * (G z).im with hg
  have hgc : ∀ z ∈ ball (x:ℂ) ρ, ContinuousAt g z := by
    intro z hz
    have h1 : ContinuousAt G z := hGd.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (ball_subset_ball hρδ hz))
    have h2 : ContinuousAt β' z := hβc.continuousAt (isOpen_ball.mem_nhds hz)
    have h3 : ContinuousAt (fun z => (G z).re) z := continuous_re.continuousAt.comp h1
    have h4 : ContinuousAt (fun z => (G z).im) z := continuous_im.continuousAt.comp h1
    exact ((continuousAt_const.add (h3.const_mul _)).sub (h2.const_mul _)).sub (h4.const_mul _)
  set M : ℂ → ℂ → ℝ := fun z ζ => g z - k₁ * (1 - ζ * cis (-w₁)).arg
    - k₂ * (1 - ζ * cis (-w₂)).arg with hM
  have hsplit : ∀ z ∈ S', chartMean p u v a t l z = M z (F z) := by
    intro z hz
    have hharm : (e.lifted p.ρ t).harmonic p.q p.C (F z) =
        p.C - (w₁ + p.ρ * w₂ / 2) / Real.sqrt p.q - k₁ * (1 - F z * cis (-w₁)).arg
          - k₂ * (1 - F z * cis (-w₂)).arg := by
      change CircleWord.harmonic ⟨w₁, [(w₂, p.ρ, 1)]⟩ p.q p.C (F z) = _
      simp [CircleWord.harmonic, CircleWord.v, CircleWord.ρ, CircleWord.Idx, hk₁, hk₂]
    have hQv : (Q (l.project z)).im = (l.liftMap z).im + (G z).re + dQ z₀ := by
      rw [← hQconst z hz, hdQ]; ring
    have hLv : (L (l.project z)).im = (l.liftMap z).im + (G z).re + β' z - π / 2 + dL z₀
        - l.argument z := by
      rw [← hLconst z hz, hdL]; ring
    have hQr := (hphase z hz).2.2
    have hmean : e.extMean p t (l.project z) =
        (e.lifted p.ρ t).harmonic p.q p.C (F z) + (p.a * (Q (l.project z)).im
          - p.σ * (L (l.project z)).im + p.b * (Q (l.project z)).re + p.b * t - π * p.σ) := rfl
    have ha : p.a = 2 * p.σ + p.A := rfl
    change e.extMean p t (l.project z) + (v - u) * p.σ - (p.A + p.σ) * (l.liftMap z).im
      - p.b * (l.liftMap z).re - p.σ * l.argument z = _
    rw [hmean, hharm, hQv, hLv, hQr, hM]
    dsimp only
    rw [hg]
    dsimp only
    rw [hC₀, ha]
    ring
  -- boundary values on the wall
  set ξ : ℝ → ℂ := fun y => Complex.exp (I * G y) with hξ
  have hreal : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → G y = ((G y).re : ℂ) := fun y hy =>
    Complex.ext (by simp) (by simp [hGr _ (ball_subset_ball hρδ hy) (ofReal_im y)])
  have hξn : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → ‖ξ y‖ ≤ 1 := fun y hy => by
    refine le_of_eq ?_
    rw [hξ]
    dsimp only
    rw [hreal y hy, mul_comm, norm_exp_ofReal_mul_I]
  have hev' : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → ∀ᶠ z in 𝓝[H] (y:ℂ), z ∈ S' := fun y hy => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),
      self_mem_nhdsWithin] with w h1 h2 using ⟨h1, h2⟩
  have hFlim : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → Tendsto F (𝓝[H] (y:ℂ)) (𝓝 (ξ y)) := by
    intro y hy
    have h1 : ContinuousAt (fun z => Complex.exp (I * G z)) (y:ℂ) :=
      ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (ball_subset_ball hρδ hy))).const_mul I).cexp
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev' y hy] with z hz using (hFG z (hS'S hz)).symm
  -- at an unmarked point the limit is the value of the continuous part
  have hplain : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → ξ y ≠ cis w₁ → ξ y ≠ cis w₂ →
      Tendsto (chartMean p u v a t l) (𝓝[H] (y:ℂ)) (𝓝 (M y (ξ y))) := by
    intro y hy h1 h2
    have hg' := (hgc y hy).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    have h3 := (continuousAt_pointAngle (hξn y hy) h1).tendsto.comp (hFlim y hy)
    have h4 := (continuousAt_pointAngle (hξn y hy) h2).tendsto.comp (hFlim y hy)
    refine ((hg'.sub (h3.const_mul k₁)).sub (h4.const_mul k₂)).congr' ?_
    filter_upwards [hev' y hy] with z hz using (hsplit z hz).symm
  have hρI : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → y ∈ Ioo α β := fun y hy =>
    hδI y (ball_subset_ball hρδ hy)
  have hxρ : (x:ℂ) ∈ ball (x:ℂ) ρ := mem_ball_self hρ
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ ball (x:ℂ) ρ :=
    continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds hxρ)
  set r : ℝ → ℝ := fun y => (G y).re with hr
  have hrd : HasDerivAt r (deriv G x).re x :=
    (hGd.differentiableAt (isOpen_ball.mem_nhds hxB)).hasDerivAt.real_of_complex
  have hd' : (deriv G x).re ≠ 0 := by
    intro h1
    refine hd0 (Complex.ext (by simpa using h1) ?_)
    have h2 : HasDerivAt (fun y : ℝ => (G y).im) (deriv G x).im x := by
      have h3 := (hGd.differentiableAt (isOpen_ball.mem_nhds hxB)).hasDerivAt.comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h3
    have h4 : HasDerivAt (fun y : ℝ => (G y).im) 0 x := by
      refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with y hy using
        hGr _ (ball_subset_ball hρδ hy) (ofReal_im y)
    simpa using h2.unique h4
  have hrc : Tendsto (fun y => r y - r x) (𝓝[≠] x) (𝓝 0) := by
    have h1 := (hrd.continuousAt.tendsto.sub_const (r x)).mono_left
      (nhdsWithin_le_nhds (a := x) (s := {x}ᶜ))
    simpa using h1
  have hrne : ∀ᶠ y in 𝓝[≠] x, r y - r x ≠ 0 := by
    filter_upwards [hrd.eventually_ne hd' (c := r x)] with y hy using sub_ne_zero.2 hy
  have hξr : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → ξ y = cis (r y) := fun y hy => by
    rw [hξ, cis, hr]
    dsimp only
    conv_lhs => rw [hreal y hy]
    rw [mul_comm]
  have hdiff : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ → ξ y = ξ x * cis (r y - r x) := fun y hy => by
    rw [hξr y hy, hξr x hxρ, cis, cis, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hξc : Tendsto ξ (𝓝[≠] x) (𝓝 (ξ x)) := by
    have h1 : ContinuousAt ξ x := by
      have h2 : ContinuousAt (fun z => Complex.exp (I * G z)) (x:ℂ) :=
        ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxB)).const_mul I).cexp
      exact h2.comp (continuous_ofReal.continuousAt)
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have havoid : ∀ θ : ℝ, ∀ᶠ y in 𝓝[≠] x, ξ y ≠ cis θ := by
    intro θ
    by_cases hθ : ξ x = cis θ
    · have h1 : ∀ᶠ y in 𝓝[≠] x, |r y - r x| < π := by
        have h2 := hrc.abs
        rw [abs_zero] at h2
        exact h2.eventually (gt_mem_nhds Real.pi_pos)
      filter_upwards [h1, hrne, mem_nhdsWithin_of_mem_nhds hnear] with y h2 h3 h4 h5
      rw [hdiff y h4, ← hθ] at h5
      have h6 : cis (r y - r x) = 1 := by
        have h7 : ξ x ≠ 0 := Complex.exp_ne_zero _
        exact mul_left_cancel₀ h7 (h5.trans (mul_one _).symm)
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
      have h8 := congrArg Complex.im hn
      simp at h8
      rw [abs_lt] at h2
      rw [h8] at h2 h3
      have h9 : n = 0 := by
        by_contra h10
        rcases lt_or_gt_of_ne h10 with h11 | h11
        · have h12 : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h11
          have := mul_le_mul_of_nonneg_right h12 (by positivity : (0:ℝ) ≤ 2 * π)
          linarith [h2.1, Real.pi_pos]
        · have h12 : (1:ℝ) ≤ n := by exact_mod_cast h11
          have := mul_le_mul_of_nonneg_right h12 (by positivity : (0:ℝ) ≤ 2 * π)
          linarith [h2.2, Real.pi_pos]
      apply h3
      rw [h9]
      simp
    · exact hξc.eventually_ne hθ
  -- density identifies the values near `x`
  set W : ℝ → ℝ := fun y => M y (ξ y) with hW
  have hWc : ∀ᶠ y in 𝓝[≠] x, W y = c := by
    have hgood : ∀ᶠ y : ℝ in 𝓝[≠] x,
        (y:ℂ) ∈ ball (x:ℂ) ρ ∧ ξ y ≠ cis w₁ ∧ ξ y ≠ cis w₂ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, havoid w₁, havoid w₂] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hgood
    have hOo : IsOpen (O ∩ {x}ᶜ) := hO.inter isOpen_compl_singleton
    refine mem_nhdsWithin.2 ⟨O, hO, hxO, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hOsub hy
    have hWat : ContinuousAt W y := by
      have h4 : ContinuousAt ξ y := by
        have h5 : ContinuousAt (fun z => Complex.exp (I * G z)) (y:ℂ) :=
          ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds
            (ball_subset_ball hρδ h1))).const_mul I).cexp
        exact h5.comp (continuous_ofReal.continuousAt)
      have h6 : ContinuousAt (fun y : ℝ => g y) y :=
        (hgc y h1).comp (continuous_ofReal.continuousAt)
      have h7 := (continuousAt_pointAngle (hξn y h1) h2).comp (f := ξ) h4
      have h8 := (continuousAt_pointAngle (hξn y h1) h3).comp (f := ξ) h4
      exact (h6.sub (h7.const_mul k₁)).sub (h8.const_mul k₂)
    set T := {y : ℝ | y ∈ Ioo α β ∧ Tendsto (chartMean p u v a t l) (𝓝[H] (y:ℂ)) (𝓝 c)}
      with hT
    have hcl : y ∈ closure ((O ∩ {x}ᶜ) ∩ T) := hOo.inter_closure ⟨hy, hS (hρI y h1)⟩
    have hEq : EqOn W (fun _ => c) ((O ∩ {x}ᶜ) ∩ T) := by
      intro y' hy'
      obtain ⟨h4, h5, h6⟩ := hOsub hy'.1
      haveI : (𝓝[H] (y' : ℂ)).NeBot := N27_5.neBot_upper y'
      exact tendsto_nhds_unique (hplain y' h4 h5 h6) hy'.2.2
    haveI : (𝓝[(O ∩ {x}ᶜ) ∩ T] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h9 : Tendsto W (𝓝[(O ∩ {x}ᶜ) ∩ T] y) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y' hy' => (hEq hy').symm)
    exact tendsto_nhds_unique (hWat.tendsto.mono_left nhdsWithin_le_nhds) h9
  have hxI : ContinuousAt (fun y : ℝ => g y) x :=
    (hgc x hxρ).comp (continuous_ofReal.continuousAt)
  have hξat : ContinuousAt ξ x := by
    have h2 : ContinuousAt (fun z => Complex.exp (I * G z)) (x:ℂ) :=
      ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxB)).const_mul I).cexp
    exact h2.comp (continuous_ofReal.continuousAt)
  by_cases hmark : ξ x ≠ cis w₁ ∧ ξ x ≠ cis w₂
  · have h1 := hplain x hxρ hmark.1 hmark.2
    have h2 : ContinuousAt W x := by
      have h7 := (continuousAt_pointAngle (hξn x hxρ) hmark.1).comp (f := ξ) hξat
      have h8 := (continuousAt_pointAngle (hξn x hxρ) hmark.2).comp (f := ξ) hξat
      exact (hxI.sub (h7.const_mul k₁)).sub (h8.const_mul k₂)
    have h3 : W x = c := tendsto_nhds_unique (h2.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hWc.mono fun _ h => h.symm))
    change M x (ξ x) = c at h3
    rwa [h3] at h1
  · -- a marked point: the jump of the angle forces its coefficient to vanish
    have hmk : ξ x = cis w₁ ∨ ξ x = cis w₂ := by
      by_contra h
      rw [not_or] at h
      exact hmark h
    set K : ℝ := (if ξ x = cis w₁ then k₁ else 0) + (if ξ x = cis w₂ then k₂ else 0) with hK
    set R : ℝ → ℝ := fun y => g y
      - (if ξ x = cis w₁ then 0 else k₁ * (1 - ξ y * cis (-w₁)).arg)
      - (if ξ x = cis w₂ then 0 else k₂ * (1 - ξ y * cis (-w₂)).arg) with hR
    have hRc : ContinuousAt R x := by
      have h1 : ∀ (θ k : ℝ), ContinuousAt
          (fun y => if ξ x = cis θ then 0 else k * (1 - ξ y * cis (-θ)).arg) x := by
        intro θ k
        by_cases hθ : ξ x = cis θ
        · simp only [if_pos hθ]
          exact continuousAt_const
        · simp only [if_neg hθ]
          exact ((continuousAt_pointAngle (hξn x hxρ) hθ).comp (f := ξ) hξat).const_mul k
      exact (hxI.sub (h1 w₁ k₁)).sub (h1 w₂ k₂)
    have hWR : ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) ρ →
        W y = R y - K * (1 - cis (r y - r x)).arg := by
      intro y hy
      have h1 : ∀ θ : ℝ, ξ x = cis θ → (1 - ξ y * cis (-θ)).arg = (1 - cis (r y - r x)).arg := by
        intro θ hθ
        have h2 : cis θ * cis (-θ) = 1 := by
          rw [cis, cis, ← Complex.exp_add, ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
        rw [hdiff y hy, hθ, mul_right_comm, h2, one_mul]
      have h3 : ∀ (θ k : ℝ), k * (1 - ξ y * cis (-θ)).arg =
          (if ξ x = cis θ then 0 else k * (1 - ξ y * cis (-θ)).arg)
            + (if ξ x = cis θ then k else 0) * (1 - cis (r y - r x)).arg := by
        intro θ k
        by_cases hθ : ξ x = cis θ
        · rw [if_pos hθ, if_pos hθ, zero_add, h1 θ hθ]
        · rw [if_neg hθ, if_neg hθ, zero_mul, add_zero]
      change g y - k₁ * (1 - ξ y * cis (-w₁)).arg - k₂ * (1 - ξ y * cis (-w₂)).arg = _
      rw [h3 w₁ k₁, h3 w₂ k₂, hR, hK]
      ring
    have hside : ∀ (f : Filter ℝ) [NeBot f], f ≤ 𝓝[≠] x → ∀ s : ℝ,
        (∀ᶠ y in f, 0 < s * (r y - r x)) → s = 1 ∨ s = -1 → c = R x + K * (s * (π / 2)) := by
      intro f _ hf s hsgn hs
      have h1 : ∀ᶠ y in f, c = R y - K * ((r y - r x) / 2 - s * (π / 2)) := by
        have h2 : ∀ᶠ y in f, |r y - r x| < π := by
          have h3 := hrc.abs
          rw [abs_zero] at h3
          exact (h3.eventually (gt_mem_nhds Real.pi_pos)).filter_mono hf
        filter_upwards [h2, hsgn, hWc.filter_mono hf,
          hnear.filter_mono (hf.trans nhdsWithin_le_nhds)] with y h3 h4 h5 h6
        rw [abs_lt] at h3
        have h7 : (1 - cis (r y - r x)).arg = (r y - r x) / 2 - s * (π / 2) := by
          refine arg_one_sub_cis ?_
          rcases hs with rfl | rfl
          · exact Or.inl ⟨rfl, by linarith, h3.2⟩
          · exact Or.inr ⟨rfl, by linarith, h3.1⟩
        rw [← h5, hWR y h6, h7]
      have h8 : Tendsto (fun y => R y - K * ((r y - r x) / 2 - s * (π / 2))) f
          (𝓝 (R x - K * (0 / 2 - s * (π / 2)))) :=
        (hRc.tendsto.mono_left (hf.trans nhdsWithin_le_nhds)).sub
          ((((hrc.mono_left hf).div_const 2).sub_const _).const_mul K)
      have h9 := tendsto_nhds_unique (tendsto_const_nhds.congr' h1) h8
      rw [h9]
      ring
    have hK0 : K = 0 := by
      set d := (deriv G x).re with hdd
      have hslope : ∀ᶠ y in 𝓝[≠] x, 0 < slope r x y * d := by
        have h1 := (hasDerivAt_iff_tendsto_slope.1 hrd).mul_const d
        exact h1.eventually (lt_mem_nhds (mul_self_pos.2 hd'))
      have hR1 : ∀ᶠ y in 𝓝[>] x, 0 < d * (r y - r x) := by
        filter_upwards [hslope.filter_mono (nhdsGT_le_nhdsNE x), self_mem_nhdsWithin]
          with y h1 (h2 : x < y)
        rw [slope_def_field] at h1
        have h3 : 0 < (r y - r x) / (y - x) * d * (y - x) := mul_pos h1 (sub_pos.2 h2)
        have h4 : (r y - r x) / (y - x) * d * (y - x) = d * (r y - r x) := by
          field_simp [(sub_pos.2 h2).ne']
        rwa [h4] at h3
      have hL1 : ∀ᶠ y in 𝓝[<] x, 0 < (-d) * (r y - r x) := by
        filter_upwards [hslope.filter_mono (nhdsLT_le_nhdsNE x), self_mem_nhdsWithin]
          with y h1 (h2 : y < x)
        rw [slope_def_field] at h1
        have h3 : 0 < (r y - r x) / (y - x) * d * (x - y) := mul_pos h1 (sub_pos.2 h2)
        have h4 : (r y - r x) / (y - x) * d * (x - y) = (-d) * (r y - r x) := by
          field_simp [(sub_neg.2 h2).ne]
          ring
        rwa [h4] at h3
      obtain ⟨s, hs, hsR, hsL⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          (∀ᶠ y in 𝓝[>] x, 0 < s * (r y - r x)) ∧
          (∀ᶠ y in 𝓝[<] x, 0 < (-s) * (r y - r x)) := by
        rcases lt_or_gt_of_ne hd' with h1 | h1
        · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
          · filter_upwards [hR1] with y h2
            have h3 : r y - r x < 0 := by
              by_contra h4
              exact absurd h2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h1.le (not_lt.1 h4)))
            linarith
          · filter_upwards [hL1] with y h2
            have h3 : 0 < r y - r x := pos_of_mul_pos_right h2 (neg_nonneg.2 h1.le)
            linarith
        · refine ⟨1, Or.inl rfl, ?_, ?_⟩
          · filter_upwards [hR1] with y h2
            have h3 : 0 < r y - r x := pos_of_mul_pos_right h2 h1.le
            linarith
          · filter_upwards [hL1] with y h2
            have h3 : r y - r x < 0 := by
              by_contra h4
              exact absurd h2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.2 h1.le) (not_lt.1 h4)))
            linarith
      have h1 := hside (𝓝[>] x) (nhdsGT_le_nhdsNE x) s hsR hs
      have h2 := hside (𝓝[<] x) (nhdsLT_le_nhdsNE x) (-s) hsL
        (by rcases hs with rfl | rfl <;> norm_num)
      have h3 : K * (s * π) = 0 := by
        have h4 : K * (s * (π / 2)) = K * (-s * (π / 2)) := by linarith
        linear_combination h4
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · rcases hs with rfl | rfl <;> simp [Real.pi_ne_zero] at h4
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
    have hk₁0 : 0 < k₁ := div_pos two_pos hq
    have h1 : ξ x ≠ cis w₁ := by
      intro h1
      by_cases h2 : ξ x = cis w₂
      · have h3 : K = (2 + p.ρ) / Real.sqrt p.q := by
          rw [hK, if_pos h1, if_pos h2, hk₁, hk₂, add_div]
        have h4 : 0 < K := h3 ▸ div_pos (by linarith [hp.2]) hq
        linarith
      · have h3 : K = k₁ := by rw [hK, if_pos h1, if_neg h2, add_zero]
        linarith
    have h2 : ξ x = cis w₂ := hmk.resolve_left h1
    have hk₂0 : k₂ = 0 := by
      rwa [hK, if_neg h1, if_pos h2, zero_add] at hK0
    have h3 : ContinuousAt (fun y : ℝ => g y - k₁ * (1 - ξ y * cis (-w₁)).arg) x :=
      hxI.sub (((continuousAt_pointAngle (hξn x hxρ) h1).comp (f := ξ) hξat).const_mul k₁)
    have h4 : g x - k₁ * (1 - ξ x * cis (-w₁)).arg = c := by
      refine tendsto_nhds_unique (h3.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
        (tendsto_const_nhds.congr' (hWc.mono fun y h => ?_))
      rw [← h]
      change g y - k₁ * (1 - ξ y * cis (-w₁)).arg - k₂ * (1 - ξ y * cis (-w₂)).arg = _
      rw [hk₂0, zero_mul, sub_zero]
    have hg' := (hgc x hxρ).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    have h5 := (continuousAt_pointAngle (hξn x hxρ) h1).tendsto.comp (hFlim x hxρ)
    rw [← h4]
    refine (hg'.sub (h5.const_mul k₁)).congr' ?_
    filter_upwards [hev' x hxρ] with z hz
    rw [hsplit z hz, hM]
    dsimp only [Function.comp_apply]
    rw [hk₂0, zero_mul, sub_zero]

end IGBlueprint.Lib.N29_7
