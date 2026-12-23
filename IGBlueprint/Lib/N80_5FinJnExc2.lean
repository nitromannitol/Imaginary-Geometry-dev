import IGBlueprint.Lib.N80_5FinJnExc1
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.Lib.N80_5FinJnStb

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (2 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Fill

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The field of the region `U`, when the field off the point `0`, pulled back by the chart `F`
of the disk, has the law of the field of the disk off the centre. -/
theorem field_core {F : ℂ → ℂ} {U U0 : Set ℂ} (hU0 : U0 = U \ {0}) (hUo : IsOpen U) (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D U) (hF0 : F 0 = 0) {mD : ℂ → ℝ} (hmD : InnerProductSpace.HarmonicOnNhd mD D)
    (c : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Ω → Fld (win U0))
    (hlaw : HasLawOn P (fun ω => pullAdd pWin F (fun _ => 0) (x ω))
      ((gffLaw dWin (fun z => mD z + c * Real.log (‖z‖⁻¹))).map (restrictField pWin))) :
    ∃ (m : ℂ → ℝ) (H : Ω → Fld (win U)),
      ((win U : Set ℂ).Nonempty ∧ ZBAdmissible (win U)) ∧ IsConnected (points (win U)) ∧
      (0 : ℂ) ∈ points (win U) ∧ win U ≠ ⊤ ∧ InnerProductSpace.HarmonicOnNhd m (points (win U)) ∧
      Measurable H ∧ GFF P H m ∧
      ∀ᵐ ω ∂P, restrictField (win U0) (H ω)
        = x ω + regular (win U0) (fun z => c * Real.log ‖z‖) := by
  subst hU0
  have h0D : (0 : ℂ) ∈ D := by rw [D_ball]; exact mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ U := hF0 ▸ hFb.mapsTo h0D
  have hU0o : IsOpen (U \ {0}) := hUo.sdiff isClosed_singleton
  have hpU : points (win U) = U := hUo.interior_eq
  have hpU0 : points (win (U \ {0})) = U \ {0} := hU0o.interior_eq
  have hpU' : ((win U : Opens ℂ) : Set ℂ) = U := hpU
  have hpU0' : ((win (U \ {0}) : Opens ℂ) : Set ℂ) = U \ {0} := hpU0
  have hpd : ((dWin : Opens ℂ) : Set ℂ) = D := points_dWin
  have hpp : ((pWin : Opens ℂ) : Set ℂ) = D \ {0} := points_pWin
  have hle : win (U \ {0}) ≤ win U := interior_mono sdiff_subset
  have hF : IsConformalBijection F dWin (win U) := by
    refine ⟨?_, ?_⟩
    · rw [hpd]; exact hFd
    · rw [hpd, hpU']; exact hFb
  set G : ℂ → ℂ := invFunOn F (dWin : Set ℂ) with hGd
  have hG : IsConformalBijection G (win U) dWin :=
    SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn hF
  have hGd' : DifferentiableOn ℂ G U := by rw [← hpU']; exact hG.1
  have hGb : BijOn G U D := by rw [← hpU', ← hpd]; exact hG.2
  have hGF : ∀ w ∈ D, G (F w) = w := fun w hw =>
    (show InjOn F (dWin : Set ℂ) by rw [hpd]; exact hFb.injOn).leftInvOn_invFunOn
      (by rw [hpd]; exact hw)
  have hFG : ∀ z ∈ U, F (G z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hFb.surjOn hz
    rw [hGF w hw]
  have hG0 : G 0 = 0 := by
    have := hGF 0 h0D
    rwa [hF0] at this
  have hG0' : ∀ z ∈ U, z ≠ 0 → G z ≠ 0 := fun z hz hz0 h =>
    hz0 (hGb.injOn hz h0U (h.trans hG0.symm))
  -- the window `U` is proper
  have hadmD : ZBAdmissible dWin :=
    zbAdmissible_of_isBounded (by rw [show (dWin : Set ℂ) = D from points_dWin, D_ball]
                                  exact isBounded_ball)
  have hadmU : ZBAdmissible (win U) := zbAdmissible_of_conf hG hadmD
  have hconn : IsConnected U := by
    rw [← hFb.image_eq]
    refine IsConnected.image ?_ F hFd.continuousOn
    rw [D_ball]
    exact (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)
  have hne : win U ≠ ⊤ := by
    intro htop
    have hU : U = univ := by
      rw [← hpU', htop]
      rfl
    have hGa : Differentiable ℂ G := by
      rw [← differentiableOn_univ, ← hU]; exact hGd'
    have hGbd : Bornology.IsBounded (range G) := by
      refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rintro w ⟨z, rfl⟩
      rw [← D_ball]
      exact hGb.mapsTo (hU ▸ mem_univ z)
    obtain ⟨a, ha⟩ := Differentiable.exists_const_forall_eq_of_bounded hGa hGbd
    have h1 : (1 : ℂ) ∈ U := hU ▸ mem_univ 1
    exact one_ne_zero (hGb.injOn h1 h0U ((ha 1).trans (ha 0).symm))
  -- the mean
  have hGan : ∀ z ∈ U, AnalyticAt ℂ G z := fun z hz => hGd'.analyticAt (hUo.mem_nhds hz)
  have hdG : DifferentiableOn ℂ (dslope G 0) U :=
    (Complex.differentiableOn_dslope (hUo.mem_nhds h0U)).2 hGd'
  have hdan : ∀ z ∈ U, AnalyticAt ℂ (dslope G 0) z := fun z hz => hdG.analyticAt (hUo.mem_nhds hz)
  have hdne : ∀ z ∈ U, dslope G 0 z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      intro h
      have h1 : HasDerivAt G (deriv G 0) 0 := (hGan 0 h0U).differentiableAt.hasDerivAt
      have h2 : HasDerivAt F (deriv F (G 0)) (G 0) := by
        rw [hG0]
        exact (hFd.differentiableAt (isOpen_D.mem_nhds h0D)).hasDerivAt
      have h3 := h2.comp 0 h1
      have h4 : HasDerivAt (F ∘ G) 1 0 := by
        refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds h0U] with w hw using hFG w hw
      have h5 := h4.unique h3
      rw [h, mul_zero] at h5
      exact one_ne_zero h5
    · rw [dslope_of_ne _ hz0, slope_def_field, hG0, sub_zero, sub_zero]
      exact div_ne_zero (hG0' z hz hz0) hz0
  set k : ℂ → ℝ := fun z => -(c * Real.log ‖dslope G 0 z‖) with hk
  have hkh : ∀ z ∈ U, InnerProductSpace.HarmonicAt k z := fun z hz => by
    have h := ((hdan z hz).harmonicAt_log_norm (hdne z hz)).const_smul (c := -c)
    have e : k = (-c) • fun w => Real.log ‖dslope G 0 w‖ := by
      funext w
      simp only [hk, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact h
  have hmh : ∀ z ∈ U, InnerProductSpace.HarmonicAt (mD ∘ G) z := fun z hz => by
    have hGz : G z ∈ D := hGb.mapsTo hz
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 isOpen_D (G z) hGz
    obtain ⟨Φ, hΦ, hΦe⟩ := (hmD.mono hrD).exists_analyticOnNhd_ball_re_eq
    have h1 : AnalyticAt ℂ (Φ ∘ G) z := (hΦ (G z) (mem_ball_self hr)).comp (hGan z hz)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
    have h2 : ∀ᶠ w in 𝓝 z, G w ∈ ball (G z) r :=
      (hGan z hz).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    filter_upwards [h2] with w hw
    exact hΦe hw
  set m : ℂ → ℝ := fun z => (mD ∘ G) z + k z with hm
  have hmH : InnerProductSpace.HarmonicOnNhd m (points (win U)) := by
    rw [hpU]
    exact fun z hz => (hmh z hz).add (hkh z hz)
  -- the disk field
  set g : ℂ → ℝ := fun z => c * Real.log ‖z‖ with hg
  set m1 : ℂ → ℝ := fun z => mD z + c * Real.log (‖z‖⁻¹) with hm1d
  have hgl : LocallyIntegrable g volume := by
    have := QuantumZipper.K3.locallyIntegrable_log_norm.smul c
    exact this
  have hsum : (fun z => m1 z + g z) = mD := by
    funext z
    simp only [hm1d, hg, Real.log_inv]
    ring
  have hm1l : LocallyIntegrableOn m1 D := by
    have e : m1 = fun z => mD z - g z := by
      funext z
      have := congrFun hsum z
      linarith
    rw [e]
    exact ((hmD.contDiffOn.continuousOn).locallyIntegrableOn isOpen_D.measurableSet).sub
      (hgl.locallyIntegrableOn _)
  have hmDc : ContinuousOn mD D := fun z hz => (hmD z hz).1.continuousAt.continuousWithinAt
  obtain ⟨HD, hHDm, hHDG, hHDr⟩ := disk_field hmDc hm1l (hgl.locallyIntegrableOn _) hsum
    (fun ω => pullAdd pWin F (fun _ => 0) (x ω)) hlaw
  -- pull the disk field to `U`
  have hmD' : LocallyIntegrableOn mD (points dWin) := by
    rw [points_dWin]
    exact hmDc.locallyIntegrableOn isOpen_D.measurableSet
  have hmGl : LocallyIntegrableOn (mD ∘ G) (points (win U)) := by
    rw [hpU]
    exact ContinuousOn.locallyIntegrableOn
      (fun z hz => (hmh z hz).1.continuousAt.continuousWithinAt) hUo.measurableSet
  have hkl : LocallyIntegrableOn k (points (win U)) := by
    rw [hpU]
    exact ContinuousOn.locallyIntegrableOn
      (fun z hz => (hkh z hz).1.continuousAt.continuousWithinAt) hUo.measurableSet
  have hml : LocallyIntegrableOn m (points (win U)) := hmGl.add hkl
  set H : Ω → Fld (win U) := fun ω => distPullback hG (HD ω) + regular (win U) k with hH
  have hHm : Measurable H := by
    refine measurable_distOn_iff.2 fun ψ => ?_
    exact ((measurable_distOn_apply (confPushTest hG ψ)).comp hHDm).add_const
      (regular (win U) k ψ)
  obtain ⟨-, -, hZ⟩ := (N25_2.gff_iff hmD').1 hHDG
  have hHG : GFF P H m := by
    refine (N25_2.gff_iff hml).2 ⟨inferInstance, hHm, ?_⟩
    have e : (fun ω => H ω - regular (win U) m)
        = fun ω => distPullback hG (HD ω - regular dWin mD) := by
      funext ω
      ext ψ
      have e1 : regular (win U) m = regular (win U) (mD ∘ G) + regular (win U) k :=
        regular_add hmGl hkl
      have e2 : regular dWin mD (confPushTest hG ψ) = regular (win U) (mD ∘ G) ψ := by
        rw [N25_2.regular_apply hmD', N25_2.regular_apply hmGl,
          integral_mul_confPushTest hG ψ mD]
        rfl
      change HD ω (confPushTest hG ψ) + regular (win U) k ψ - regular (win U) m ψ
        = HD ω (confPushTest hG ψ) - regular dWin mD (confPushTest hG ψ)
      rw [e1, e2]
      change HD ω (confPushTest hG ψ) + regular (win U) k ψ
        - (regular (win U) (mD ∘ G) ψ + regular (win U) k ψ) = _
      ring
    rw [e]
    exact isZeroBoundaryGFF_distPullback hG hZ
  refine ⟨m, H, ⟨?_, hadmU⟩, ?_, ?_, hne, hmH, hHm, hHG, ?_⟩
  · rw [hpU']; exact ⟨0, h0U⟩
  · rw [hpU]; exact hconn
  · rw [hpU]; exact h0U
  -- the restriction off the centre
  have hF' : IsConformalBijection F pWin (win (U \ {0})) := by
    refine ⟨?_, ?_⟩
    · rw [hpp]; exact hFd.mono sdiff_subset
    · rw [hpp, hpU0']
      refine ⟨fun w hw => ⟨hFb.mapsTo hw.1, fun h => hw.2 ?_⟩, hFb.injOn.mono sdiff_subset,
        fun z hz => ?_⟩
      · exact hFb.injOn hw.1 h0D (h.trans hF0.symm)
      · refine ⟨G z, ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩, hFG z hz.1⟩
  have hG' : IsConformalBijection G (win (U \ {0})) pWin := by
    refine ⟨?_, ?_⟩
    · rw [hpU0']; exact hGd'.mono sdiff_subset
    · rw [hpp, hpU0']
      refine ⟨fun z hz => ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩, hGb.injOn.mono sdiff_subset,
        fun w hw => ?_⟩
      refine ⟨F w, ⟨hFb.mapsTo hw.1, fun h => hw.2 ?_⟩, hGF w hw.1⟩
      exact hFb.injOn hw.1 h0D (h.trans hF0.symm)
  have hFF : ∀ w ∈ D \ {0}, invFunOn G ((win (U \ {0}) : Opens ℂ) : Set ℂ) w = F w := by
    intro w hw
    have hmem : F w ∈ ((win (U \ {0}) : Opens ℂ) : Set ℂ) :=
      hF'.2.mapsTo (by rw [hpp]; exact hw)
    have h := hG'.2.injOn.leftInvOn_invFunOn hmem
    rwa [hGF w hw.1] at h
  have hsame : ∀ χ : Test (win (U \ {0})),
      confPushTest hG (asTest (win U) χ) = asTest dWin (confPushTest hG' χ) := by
    intro χ
    refine test_eq_of_integral _ _ fun u _ => ?_
    have e : (fun y => u y * asTest dWin (confPushTest hG' χ) y)
        = fun y => u y * confPushTest hG' χ y := by
      funext y
      rw [asTest_le pWin_le]
    rw [e, integral_mul_confPushTest hG (asTest (win U) χ) u, integral_mul_confPushTest hG' χ u]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_le hle]
  have hpull : ∀ ω, ∀ χ : Test (win (U \ {0})),
      pullAdd pWin F (fun _ => 0) (x ω) (confPushTest hG' χ) = x ω χ := by
    intro ω
    have hex : ∃ kk : Fld pWin, PullAdd F (fun _ => 0) (x ω) kk := by
      refine ⟨distPullback hF' (x ω), fun φ => ⟨confPushTest hF' φ, ?_, fun w hw => ?_, ?_⟩⟩
      · refine (confPushTest hF' φ).tsupport_subset.trans ?_
        intro z hz
        rw [hpU0'] at hz
        refine ⟨G z, ?_, hFG z hz.1⟩
        rw [points_pWin]
        exact ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩
      · have hw' : w ∈ D \ {0} := by rwa [points_pWin] at hw
        have hFw : F w ∈ ((win (U \ {0}) : Opens ℂ) : Set ℂ) :=
          hF'.2.mapsTo (by rw [hpp]; exact hw')
        have hinv : invFunOn F (pWin : Set ℂ) (F w) = w :=
          hF'.2.injOn.leftInvOn_invFunOn (by rw [hpp]; exact hw')
        rw [push_apply hF' φ hFw, hinv]
        have hI := SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn hF'
        have h1 : HasDerivAt (invFunOn F (pWin : Set ℂ))
            (deriv (invFunOn F (pWin : Set ℂ)) (F w)) (F w) :=
          (hI.1.differentiableAt ((win (U \ {0})).isOpen.mem_nhds hFw)).hasDerivAt
        have h2 : HasDerivAt F (deriv F w) w :=
          (hF'.1.differentiableAt (pWin.isOpen.mem_nhds (by rw [hpp]; exact hw'))).hasDerivAt
        have h3 := h1.comp w h2
        have h4 : HasDerivAt (invFunOn F (pWin : Set ℂ) ∘ F) 1 w := by
          refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
          filter_upwards [pWin.isOpen.mem_nhds (show w ∈ (pWin : Set ℂ) by rw [hpp]; exact hw')]
            with v hv using hF'.2.injOn.leftInvOn_invFunOn hv
        have h5 := h4.unique h3
        have h6 : ‖deriv (invFunOn F (pWin : Set ℂ)) (F w)‖ * ‖deriv F w‖ = 1 := by
          rw [← norm_mul, ← h5, norm_one]
        linear_combination (φ w * (‖deriv (invFunOn F (pWin : Set ℂ)) (F w)‖
          * ‖deriv F w‖ + 1)) * h6
      · simp only [zero_mul, integral_zero, add_zero]
        rfl
    intro χ
    have hspec : PullAdd F (fun _ => 0) (x ω) (pullAdd pWin F (fun _ => 0) (x ω)) :=
      Classical.epsilon_spec hex
    obtain ⟨ψ, -, hψ, hval⟩ := hspec (confPushTest hG' χ)
    have hψχ : ψ = χ := by
      ext z
      by_cases hz : z ∈ U \ {0}
      · have hw : G z ∈ D \ {0} := ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩
        have h := hψ (G z) (by rw [points_pWin]; exact hw)
        rw [hFG z hz.1] at h
        have hwp : G z ∈ (pWin : Set ℂ) := by rw [hpp]; exact hw
        have hd : deriv (invFunOn G ((win (U \ {0}) : Opens ℂ) : Set ℂ)) (G z) = deriv F (G z) := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [pWin.isOpen.mem_nhds hwp] with v hv
          exact hFF v (by rwa [hpp] at hv)
        rw [push_apply hG' χ hwp, hd, hFF (G z) hw, hFG z hz.1] at h
        have hdne' : deriv F (G z) ≠ 0 := by
          have h1 : HasDerivAt G (deriv G z) z := (hGan z hz.1).differentiableAt.hasDerivAt
          have h2 : HasDerivAt F (deriv F (G z)) (G z) :=
            (hFd.differentiableAt (isOpen_D.mem_nhds hw.1)).hasDerivAt
          have h3 := h2.comp z h1
          have h4 : HasDerivAt (F ∘ G) 1 z := by
            refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
            filter_upwards [hUo.mem_nhds hz.1] with v hv using hFG v hv
          have h5 := h4.unique h3
          intro h0
          rw [h0, zero_mul] at h5
          exact one_ne_zero h5
        have hpos : ‖deriv F (G z)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hdne')
        exact mul_right_cancel₀ hpos (h.trans (mul_comm _ _))
      · have h1 : ψ z = 0 := ψ.zero_on_compl (by
          change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
          rwa [hpU0'])
        have h2 : χ z = 0 := χ.zero_on_compl (by
          change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
          rwa [hpU0'])
        rw [h1, h2]
    rw [hval, hψχ]
    simp only [zero_mul, integral_zero, add_zero]
  filter_upwards [hHDr] with ω hω
  ext χ
  change restrictField (win (U \ {0})) (H ω) χ
    = x ω χ + regular (win (U \ {0})) g χ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
  change HD ω (confPushTest hG (asTest (win U) χ)) + regular (win U) k (asTest (win U) χ) = _
  have hHD1 : HD ω (confPushTest hG (asTest (win U) χ))
      = x ω χ + regular pWin g (confPushTest hG' χ) := by
    rw [hsame χ, ← IGBlueprint.Lib.N2_3R.restrictField_apply pWin_le, hω]
    change pullAdd pWin F (fun _ => 0) (x ω) (confPushTest hG' χ) + _ = _
    rw [hpull ω χ]
    rfl
  have hgp : LocallyIntegrableOn g (points pWin) := hgl.locallyIntegrableOn _
  have hgU0 : LocallyIntegrableOn g (points (win (U \ {0}))) := hgl.locallyIntegrableOn _
  have hgG : LocallyIntegrableOn (g ∘ G) (points (win (U \ {0}))) := by
    rw [hpU0]
    refine ContinuousOn.locallyIntegrableOn (fun z hz => ?_) hU0o.measurableSet
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      (((hGan z hz.1).continuousAt.norm).log (norm_ne_zero_iff.2 (hG0' z hz.1 hz.2)))
  have hkU0 : LocallyIntegrableOn k (points (win (U \ {0}))) := by
    refine hkl.mono_set ?_
    rw [hpU0, hpU]
    exact sdiff_subset
  have e1 : regular pWin g (confPushTest hG' χ) = ∫ z, (g ∘ G) z * χ z := by
    rw [N25_2.regular_apply hgp, integral_mul_confPushTest hG' χ g]
    rfl
  have e2 : regular (win U) k (asTest (win U) χ) = ∫ z, k z * χ z := by
    rw [N25_2.regular_apply hkl]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_le hle]
  rw [hHD1, e1, e2, N25_2.regular_apply hgU0, add_assoc,
    ← integral_add (integrable_mul_test hgG χ) (integrable_mul_test hkU0 χ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ U \ {0}
  · have hds : dslope G 0 z = G z / z := by
      rw [dslope_of_ne _ (show z ≠ 0 from hz.2), slope_def_field, hG0, sub_zero, sub_zero]
    have hn1 : ‖G z‖ ≠ 0 := norm_ne_zero_iff.2 (hG0' z hz.1 hz.2)
    have hn2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz.2
    simp only [Function.comp_apply, hg, hk, hds, norm_div, Real.log_div hn1 hn2]
    ring
  · have h2 : χ z = 0 := χ.zero_on_compl (by
      change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
      rwa [hpU0'])
    simp only [h2, mul_zero, add_zero]

end IGBlueprint.Fill

end

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem isConnected_trace (c : Curve) : IsConnected c.trace := by
  have e : c.trace = range c.rep := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
  rw [e]
  exact isConnected_range c.rep.continuous

/-- Off a closed connected set through `∞`, a compact part of the component of `0` lies in a compact
part of that component with connected complement. -/
theorem exists_hull {T : Set Sph} (hTc : IsClosed T) (hT : IsPreconnected T) (hpole : pole ∈ T)
    {K₀ : Set ℂ} (hK₀ : IsCompact K₀) (hK₀R : pt '' K₀ ⊆ connectedComponentIn Tᶜ (pt 0)) :
    ∃ K : Set ℂ, IsCompact K ∧ K₀ ⊆ K ∧ pt '' K ⊆ connectedComponentIn Tᶜ (pt 0) ∧
      IsConnected Kᶜ := by
  set R := connectedComponentIn Tᶜ (pt 0) with hR
  have hRo : IsOpen R := hTc.isOpen_compl.connectedComponentIn
  have hRT : R ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hmeet : ∀ x ∉ T, (T ∩ closure (connectedComponentIn Tᶜ x)).Nonempty := by
    intro x hx
    by_contra h
    have hsub : closure (connectedComponentIn Tᶜ x) ⊆ Tᶜ := fun y hy hyT => h ⟨y, hyT, hy⟩
    have hxC : x ∈ connectedComponentIn Tᶜ x := mem_connectedComponentIn hx
    have hcl : IsClosed (connectedComponentIn Tᶜ x) := by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) hsub
    have huniv := IsClopen.eq_univ ⟨hcl, hTc.isOpen_compl.connectedComponentIn⟩ ⟨x, hxC⟩
    exact connectedComponentIn_subset Tᶜ x (huniv.symm ▸ mem_univ pole) hpole
  have hRc : IsPreconnected Rᶜ := by
    have e : Rᶜ = ⋃ x : (Rᶜ : Set Sph), (T ∪ closure (connectedComponentIn Tᶜ x.1)) := by
      apply Subset.antisymm
      · intro x hx
        refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
        by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · exact Or.inr (subset_closure (mem_connectedComponentIn hxT))
      · refine iUnion_subset fun x => union_subset (fun y hy h => hRT h hy) ?_
        refine closure_minimal (fun y hy h => x.2 ?_) hRo.isClosed_compl
        have hxT : x.1 ∈ Tᶜ := by
          by_contra hxT
          rw [connectedComponentIn_eq_empty hxT] at hy
          exact hy
        have h1 : connectedComponentIn Tᶜ x.1 = connectedComponentIn Tᶜ y := connectedComponentIn_eq hy
        have h2 : R = connectedComponentIn Tᶜ y := connectedComponentIn_eq h
        exact Set.mem_of_mem_of_subset (mem_connectedComponentIn hxT) (le_of_eq (h1.trans h2.symm))
    refine Eq.subst (motive := fun A : Set Sph => IsPreconnected A) e.symm ?_
    refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun _ => Or.inl hpole⟩ fun x => ?_
    by_cases hxT : x.1 ∈ T
    · rw [connectedComponentIn_eq_empty (show x.1 ∉ Tᶜ from fun h => h hxT), closure_empty,
        union_empty]
      exact hT
    · obtain ⟨y, hyT, hy⟩ := hmeet x.1 hxT
      exact IsPreconnected.union y hyT hy hT isPreconnected_connectedComponentIn.closure
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hpto : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have hne : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  set S : Set Sph := pt '' K₀ with hS
  have hSc : IsClosed S := (hK₀.image hptc).isClosed
  set O := connectedComponentIn Sᶜ pole with hO
  have hOo : IsOpen O := hSc.isOpen_compl.connectedComponentIn
  have hpS : pole ∈ Sᶜ := fun ⟨z, _, h⟩ => hne z h
  have hpO : pole ∈ O := mem_connectedComponentIn hpS
  have hRO : Rᶜ ⊆ O :=
    hRc.subset_connectedComponentIn (fun h => hRT h hpole) fun x hx h => hx (hK₀R h)
  set K : Set ℂ := pt ⁻¹' Oᶜ with hK
  have himg : pt '' K = Oᶜ := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hpO hx
    | coe z => exact ⟨z, hx, rfl⟩
  have hKc : IsCompact K := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
    change IsCompact (pt '' K)
    rw [himg]
    exact hOo.isClosed_compl.isCompact
  refine ⟨K, hKc, fun z hz h => connectedComponentIn_subset _ _ h ⟨z, hz, rfl⟩, ?_, ?_⟩
  · rw [himg]
    exact compl_subset_comm.1 hRO
  obtain ⟨M, hM0, hM⟩ := hKc.isBounded.exists_pos_norm_le
  set W : Set ℂ := (Metric.closedBall 0 M)ᶜ with hW
  have hWK : W ⊆ Kᶜ := fun z hz h => hz (mem_closedBall_zero_iff.2 (hM z h))
  have hWc : IsConnected W := by
    have e : W = (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) '' (Ioi M ×ˢ Metric.sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · intro hz
        have hz' : M < ‖z‖ := by
          rw [hW, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
          exact hz
        have h0 : (‖z‖ : ℂ) ≠ 0 := by
          exact_mod_cast (hM0.trans hz').ne'
        refine ⟨(‖z‖, z / (‖z‖ : ℂ)), ⟨hz', ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
            div_self (hM0.trans hz').ne']
        · exact mul_div_cancel₀ z h0
      · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
        rw [hW, mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
          mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
          abs_of_pos (hM0.trans hr)]
        exact hr
    rw [e]
    have hs : IsConnected (Metric.sphere (0 : ℂ) 1) :=
      isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
    exact (isConnected_Ioi.prod hs).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn
  refine ⟨hWc.nonempty.mono hWK, ?_⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → Kᶜ ⊆ u ∪ v → (Kᶜ ∩ v).Nonempty →
      ¬ (Kᶜ ∩ (u ∩ v)).Nonempty → W ⊆ u → False := by
    intro u v hu hv hsub hvne hdis hWu
    have hKo : IsOpen (Kᶜ : Set ℂ) := hKc.isClosed.isOpen_compl
    set N : Set Sph := (pt '' Metric.closedBall 0 M)ᶜ with hN
    have hNo : IsOpen N := ((isCompact_closedBall 0 M).image hptc).isClosed.isOpen_compl
    have hpN : pole ∈ N := fun ⟨z, _, h⟩ => hne z h
    have hNW : ∀ z, pt z ∈ N → z ∈ W := fun z hz h => hz ⟨z, h, rfl⟩
    have h := (isPreconnected_connectedComponentIn (F := Sᶜ) (x := pole))
      (N ∪ pt '' (u ∩ Kᶜ)) (pt '' (v ∩ Kᶜ)) (hNo.union (hpto _ (hu.inter hKo)))
      (hpto _ (hv.inter hKo))
    have hcover : O ⊆ (N ∪ pt '' (u ∩ Kᶜ)) ∪ pt '' (v ∩ Kᶜ) := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact Or.inl (Or.inl hpN)
      | coe z =>
        have hz : z ∈ Kᶜ := fun h => h hx
        rcases hsub hz with h | h
        · exact Or.inl (Or.inr ⟨z, ⟨h, hz⟩, rfl⟩)
        · exact Or.inr ⟨z, ⟨h, hz⟩, rfl⟩
    have hv' : (O ∩ pt '' (v ∩ Kᶜ)).Nonempty := by
      obtain ⟨z, hz, hzv⟩ := hvne
      exact ⟨pt z, not_not.1 hz, z, ⟨hzv, hz⟩, rfl⟩
    obtain ⟨x, -, hx1, z, ⟨hzv, hzK⟩, rfl⟩ := h hcover ⟨pole, hpO, Or.inl hpN⟩ hv'
    rcases hx1 with hx1 | ⟨y, ⟨hyu, -⟩, hy⟩
    · exact hdis ⟨z, hzK, hWu (hNW z hx1), hzv⟩
    · have : y = z := OnePoint.coe_injective hy
      exact hdis ⟨z, hzK, this ▸ hyu, hzv⟩
  intro u v hu hv hsub hune hvne
  by_contra hdis
  have hWdis : ¬ (W ∩ (u ∩ v)).Nonempty := fun ⟨z, hz, h⟩ => hdis ⟨z, hWK hz, h⟩
  have hWsub : W ⊆ u ∨ W ⊆ v := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨a, ha, hau⟩, b, hb, hbv⟩ := h
    exact hWdis (hWc.isPreconnected u v hu hv (hWK.trans hsub)
      ⟨b, hb, (hsub (hWK hb)).resolve_right hbv⟩ ⟨a, ha, (hsub (hWK ha)).resolve_left hau⟩)
  rcases hWsub with h | h
  · exact key u v hu hv hsub hvne hdis h
  · exact key v u hv hu (union_comm u v ▸ hsub) hune (inter_comm u v ▸ hdis) h

/-- The window of the outer lines gives the compact set asked for by `ExteriorRayUnique`. -/
theorem exists_hull_region (M : OuterObservation) (hM : M.good) (V : Window)
    (hV : exitWindow V (win (pt ⁻¹' M.region))) :
    ∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧
      K ⊆ points (win (pt ⁻¹' M.region)) ∧ IsConnected Kᶜ := by
  set T : Set Sph := M.paths.1.trace ∪ M.paths.2.trace with hT
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have h2 : pole ∈ M.paths.2.trace := ⟨1, unitInterval.one_mem, hM.2.1⟩
  have hcl : ∀ c : Curve, IsClosed c.trace := fun c => by
    have e : c.trace = range c.rep := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [e]
    exact (isCompact_range c.rep.continuous).isClosed
  have hTc : IsClosed T := (hcl _).union (hcl _)
  have hTp : IsPreconnected T := IsPreconnected.union pole h1 h2
    (isConnected_trace _).isPreconnected (isConnected_trace _).isPreconnected
  have hreg : M.region = connectedComponentIn Tᶜ (pt 0) := rfl
  have hUo : IsOpen (pt ⁻¹' M.region) := by
    rw [hreg]
    exact hTc.isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hpts : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hUo.interior_eq
  have hVU := hV.2.2
  obtain ⟨K, hK, hK0, hKR, hKc⟩ := exists_hull hTc hTp (Or.inl h1) hVU.1
    (image_subset_iff.2 (hpts ▸ hVU.2))
  exact ⟨K, hK, hK0, hpts.symm ▸ image_subset_iff.1 hKR, hKc⟩

theorem exitField_of (p : PairParameters) (hp : p.good) (hExt : ExteriorExit p)
    (hUniq : ExteriorRayUnique) (hLift : RayLift p) : ExitField p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hExt M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h2 := hLift M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [h1, h2] with c hc1 hc2
  intro hlaw V a hV ha haP
  obtain ⟨m, J, hU, hJ, hJa⟩ := hc1 hlaw V a hV ha haP
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J₀, hJ₀, -⟩ := N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hsame := hUniq (p.seed c) hseed _ V m hU hV (exists_hull_region M hM V hV) J J₀ hJ hJ₀
  obtain ⟨G, hG, hGη, hmap⟩ := hc2 hlaw V a hV ha haP m J₀ hU hJ₀ (hsame.symm.trans hJa)
  exact ⟨m, G, hU, hG, hGη, hmap.symm ▸ hJ₀⟩

end IGBlueprint.Root80_5

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- A law on a standard Borel space is realized on a space that carries a variable with the right image
and an independent uniform variable. -/
theorem realize {Y E Ω : Type*} [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace Ω]
    [StandardBorelSpace E] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Y) [IsProbabilityMeasure P] (ξ : Y → E) (u : Y → unitInterval) (hξ : Measurable ξ) (hu : Measurable u)
    (hind : P.map (fun x => (ξ x, u x)) = (P.map ξ).prod volume)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (ζ : Ω → E) (hζ : Measurable ζ) (hlaw : ν.map ζ = P.map ξ) :
    ∃ f : E → unitInterval → Ω, Measurable (Function.uncurry f) ∧ P.map (fun x => f (ξ x) (u x)) = ν ∧
      ∀ᵐ x ∂P, ζ (f (ξ x) (u x)) = ξ x := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  set κ : Kernel E Ω := condDistrib id ζ ν with hκ
  obtain ⟨f, hf, hfm⟩ := κ.exists_measurable_map_eq_unitInterval
  have hf2 : Measurable (fun z : E × unitInterval => (z.1, f z.1 z.2)) := measurable_fst.prodMk hf
  have key : ((P.map ξ).prod volume).map (fun z => (z.1, f z.1 z.2)) = (P.map ξ) ⊗ₘ κ := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hf2 hS, Measure.prod_apply (hf2 hS), Measure.compProd_apply hS]
    refine lintegral_congr fun t => ?_
    rw [← hfm t, Measure.map_apply (show Measurable (f t) from hf.comp measurable_prodMk_left) (measurable_prodMk_left hS)]
    rfl
  have hjoint : P.map (fun x => (ξ x, f (ξ x) (u x))) = ν.map (fun ω => (ζ ω, ω)) := by
    have h1 : P.map (fun x => (ξ x, f (ξ x) (u x))) =
        (P.map (fun x => (ξ x, u x))).map (fun z => (z.1, f z.1 z.2)) := by
      rw [Measure.map_map hf2 (hξ.prodMk hu)]
      rfl
    rw [h1, hind, key, ← hlaw, hκ, compProd_map_condDistrib hζ.aemeasurable aemeasurable_id]
    rfl
  have hg : Measurable (fun x => f (ξ x) (u x)) := hf.comp (hξ.prodMk hu)
  refine ⟨f, hf, ?_, ?_⟩
  · have h2 := congrArg (fun m : Measure (E × Ω) => m.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hξ.prodMk hg), Measure.map_map measurable_snd (show Measurable (fun ω => (ζ ω, ω)) from hζ.prodMk measurable_id)] at h2
    exact h2.trans Measure.map_id
  · have hS : MeasurableSet {z : E × Ω | ζ z.2 = z.1} :=
      measurableSet_eq_fun (hζ.comp measurable_snd) measurable_fst
    have h3 : ∀ᵐ z ∂ν.map (fun ω => (ζ ω, ω)), ζ z.2 = z.1 :=
      (ae_map_iff (hζ.prodMk measurable_id).aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
    rw [← hjoint] at h3
    exact (ae_map_iff (hξ.prodMk hg).aemeasurable hS).1 h3

/-- The distribution function of a law without atoms carries it to the uniform law. -/
theorem map_distribution (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (F : ℝ → unitInterval)
    (hF : ∀ z, (F z : ℝ) = μ.real (Iic z)) : μ.map F = volume := by
  have hcont : Continuous (cdf μ) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2 ?_
    have h1 : (cdf μ).measure {z} = 0 := by rw [measure_cdf]; exact measure_singleton z
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
    rw [(cdf μ).rightLim_eq]
    exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) h1
  have hcdf : ∀ z, (F z : ℝ) = cdf μ z := fun z => by rw [hF, cdf_eq_real]
  have hFc : Continuous F := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ F) = fun z => cdf μ z := funext hcdf
    rw [this]
    exact hcont
  have hFm : Measurable F := hFc.measurable
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hFm measurableSet_Iic, unitInterval.volume_Iic]
  have hset : F ⁻¹' Iic a = {z | cdf μ z ≤ (a : ℝ)} := by
    ext z
    rw [mem_preimage, mem_Iic, mem_setOf_eq, ← hcdf]
    rfl
  rw [hset]
  rcases eq_or_lt_of_le a.2.2 with h1 | h1
  · have : {z | cdf μ z ≤ (a : ℝ)} = univ := eq_univ_of_forall fun z => h1 ▸ cdf_le_one μ z
    rw [this, measure_univ, h1, ENNReal.ofReal_one]
  rcases {z | cdf μ z ≤ (a : ℝ)}.eq_empty_or_nonempty with h0 | h0
  · have h2 : (a : ℝ) ≤ 0 := by
      refine ge_of_tendsto' (tendsto_cdf_atBot μ) fun z => ?_
      refine le_of_lt (not_le.1 fun h => ?_)
      exact eq_empty_iff_forall_notMem.1 h0 z h
    rw [h0, measure_empty, ENNReal.ofReal_of_nonpos h2]
  have hbdd : BddAbove {z | cdf μ z ≤ (a : ℝ)} := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_cdf_atTop μ).eventually_const_lt h1)
    refine ⟨b, fun z hz => ?_⟩
    by_contra h
    exact absurd (hb z (not_le.1 h).le) (not_lt.2 hz)
  set t := sSup {z | cdf μ z ≤ (a : ℝ)} with ht
  have htm : cdf μ t ≤ (a : ℝ) := (isClosed_le hcont continuous_const).csSup_mem h0 hbdd
  have hIic : {z | cdf μ z ≤ (a : ℝ)} = Iic t :=
    Subset.antisymm (fun z hz => le_csSup hbdd hz) fun z hz => (monotone_cdf μ hz).trans htm
  have hta : (a : ℝ) ≤ cdf μ t := by
    have h2 : Tendsto (cdf μ) (𝓝[>] t) (𝓝 (cdf μ t)) := hcont.continuousAt.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun z hz => ?_)
    refine le_of_lt (not_le.1 fun h => ?_)
    exact absurd (le_csSup hbdd h) (not_le.2 hz)
  rw [hIic, ← ofReal_cdf, le_antisymm htm hta]

/-- A uniform variable independent of `ξ`, made from `Z`, when `Z` has no atom given `ξ`. -/
theorem uniform_of_atomless {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Y) [IsProbabilityMeasure P] (ξ : Y → E) (Z : Y → ℝ) (hξ : Measurable ξ) (hZ : Measurable Z)
    (h : ∀ B : Set (E × ℝ), MeasurableSet B → (∀ t, (Prod.mk t ⁻¹' B).Countable) → P {x | (ξ x, Z x) ∈ B} = 0) :
    ∃ u : Y → unitInterval, Measurable u ∧ P.map (fun x => (ξ x, u x)) = (P.map ξ).prod volume := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  set κ : Kernel E ℝ := condDistrib Z ξ P with hκ
  have hjoint : (P.map ξ) ⊗ₘ κ = P.map (fun x => (ξ x, Z x)) :=
    compProd_map_condDistrib hξ.aemeasurable hZ.aemeasurable
  set B : Set (E × ℝ) := {w | κ w.1 {w.2} ≠ 0} with hBdef
  have hB : MeasurableSet B := by
    have hS : MeasurableSet {v : (E × ℝ) × ℝ | v.2 = v.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun w : E × ℝ => (κ.comap Prod.fst measurable_fst) w
        (Prod.mk w ⁻¹' {v : (E × ℝ) × ℝ | v.2 = v.1.2}) :=
      Kernel.measurable_kernel_prodMk_left hS
    have h2 : B = (fun w : E × ℝ => κ w.1 {w.2}) ⁻¹' {0}ᶜ := rfl
    rw [h2]
    exact (show Measurable fun w : E × ℝ => κ w.1 {w.2} from h1) (measurableSet_singleton 0).compl
  have hcount : ∀ t, (Prod.mk t ⁻¹' B).Countable := by
    intro t
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := κ t) (As := fun z : ℝ => ({z} : Set ℝ))
      (fun _ => measurableSet_singleton _) fun a b hab => disjoint_singleton.2 hab).mono fun z hz => ?_
    exact pos_iff_ne_zero.2 hz
  have h0 : ((P.map ξ) ⊗ₘ κ) B = 0 := by
    rw [hjoint, Measure.map_apply (hξ.prodMk hZ) hB]
    exact h B hB hcount
  have hatom : ∀ᵐ t ∂P.map ξ, NullSingletonClass (κ t) := by
    rw [Measure.compProd_apply hB, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)] at h0
    filter_upwards [h0] with t ht
    refine ⟨fun z => ?_⟩
    by_contra hz
    exact hz (measure_mono_null (show ({z} : Set ℝ) ⊆ Prod.mk t ⁻¹' B by
      rintro w rfl; exact hz) ht)
  have hprob : ∀ t, IsProbabilityMeasure (κ t) := fun t => inferInstance
  let F : E → ℝ → unitInterval := fun t z => ⟨(κ t).real (Iic z), measureReal_nonneg, measureReal_le_one⟩
  have hFm : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {v : (E × ℝ) × ℝ | v.2 ≤ v.1.2} :=
      measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun w : E × ℝ => (κ.comap Prod.fst measurable_fst) w
        (Prod.mk w ⁻¹' {v : (E × ℝ) × ℝ | v.2 ≤ v.1.2}) :=
      Kernel.measurable_kernel_prodMk_left hS
    have h2 : Measurable fun w : E × ℝ => κ w.1 (Iic w.2) := h1
    exact Measurable.subtype_mk h2.ennreal_toReal
  have hF2 : Measurable (fun w : E × ℝ => (w.1, F w.1 w.2)) := measurable_fst.prodMk hFm
  refine ⟨fun x => F (ξ x) (Z x), hFm.comp (hξ.prodMk hZ), ?_⟩
  have h1 : P.map (fun x => (ξ x, F (ξ x) (Z x))) =
      (P.map (fun x => (ξ x, Z x))).map (fun w => (w.1, F w.1 w.2)) := by
    rw [Measure.map_map hF2 (hξ.prodMk hZ)]
    rfl
  rw [h1, ← hjoint]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hF2 hS, Measure.compProd_apply (hF2 hS), Measure.prod_apply hS]
  refine lintegral_congr_ae (hatom.mono fun t ht => ?_)
  have := ht
  have h3 := map_distribution (κ t) (F t) fun z => rfl
  show κ t (F t ⁻¹' (Prod.mk t ⁻¹' S)) = volume (Prod.mk t ⁻¹' S)
  rw [← h3, Measure.map_apply (show Measurable (F t) from hFm.comp measurable_prodMk_left) (measurable_prodMk_left hS)]

/-! ## Facts on the fields -/

/-- A nonzero test of an admissible window has positive variance. -/
theorem variance_pos {W : Window} (hW : LQGMetric.ZBAdmissible W) (hne : (points W).Nonempty) {ψ : Test W}
    (hψ : ∃ z, ψ z ≠ 0) : 0 < greenCov (points W) ψ ψ := by
  refine not_le.1 fun hle => ?_
  have h1 := N22_1Fin.sq_int_le (N22_1Fin.anch_of_adm hW hne) hne (InteractingSLE.GFF.testIncl W ⊤ ψ)
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩
  have h2 : ((InteractingSLE.GFF.testIncl W ⊤ ψ : LQGMetric.TestOn (⊤ : TopologicalSpace.Opens ℂ)) : ℂ → ℝ) = ψ :=
    InteractingSLE.GFF.coe_testIncl le_top ψ
  rw [h2] at h1
  have h3 : (∫ z, ψ z * ψ z) ^ 2 ≤ 0 := by
    refine h1.trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg hle (N22_1Fin.en_nonneg _ _)
  have h4 : 0 < ∫ z, ψ z * ψ z := by
    obtain ⟨z, hz⟩ := hψ
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (ψ.continuous.mul ψ.continuous)
      ψ.hasCompactSupport.mul_left (fun z => mul_self_nonneg _) (mul_ne_zero hz hz)
  exact (pow_pos h4 2).not_ge h3

/-- The centre of a rational ball. -/
noncomputable def qc (k : (ℚ × ℚ) × ℚ) : ℂ := ⟨k.1.1, k.1.2⟩

/-- The normalized bump on a rational ball, 0 if the radius is not positive. -/
noncomputable def qbump (k : (ℚ × ℚ) × ℚ) : ℂ → ℝ :=
  if h : (0 : ℝ) < k.2 then
    (⟨(k.2 : ℝ) / 2, k.2, by positivity, by linarith⟩ : ContDiffBump (qc k)).normed volume
  else 0

theorem exists_ball (O : Set ℂ) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ k : (ℚ × ℚ) × ℚ, (0 : ℝ) < k.2 ∧ Metric.closedBall (qc k) k.2 ⊆ O := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  refine ⟨((q1, q2), r), hr, fun w hw => hball ?_⟩
  have h3 : dist (qc ((q1, q2), r)) z < ε / 2 := by
    rw [dist_eq_norm]
    have h4 : |(qc ((q1, q2), r) - z).re| ≤ ε / 8 := by
      show |(q1 : ℝ) - z.re| ≤ ε / 8
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |(qc ((q1, q2), r) - z).im| ≤ ε / 8 := by
      show |(q2 : ℝ) - z.im| ≤ ε / 8
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := Complex.norm_le_abs_re_add_abs_im (qc ((q1, q2), r) - z)
    linarith
  rw [Metric.mem_ball]
  have h7 := dist_triangle w (qc ((q1, q2), r)) z
  have h8 : dist w (qc ((q1, q2), r)) ≤ (r : ℝ) := Metric.mem_closedBall.1 hw
  linarith

/-- The bump of a ball inside an open set is a test of that window. -/
theorem qbump_test (k : (ℚ × ℚ) × ℚ) (hk : (0 : ℝ) < k.2) (W : Window)
    (hW : Metric.closedBall (qc k) k.2 ⊆ points W) :
    ∃ ψ : Test W, (∀ z, ψ z = qbump k z) ∧ ∃ z, ψ z ≠ 0 := by
  set β : ContDiffBump (qc k) := ⟨(k.2 : ℝ) / 2, k.2, by positivity, by linarith⟩ with hβ
  have hq : qbump k = β.normed volume := dif_pos hk
  have hs : tsupport (β.normed volume) ⊆ (W : Set ℂ) := by
    rw [β.tsupport_normed_eq]; exact hW
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hs⟩,
    fun z => by rw [hq]; rfl, ?_⟩
  by_contra h
  push Not at h
  have h1 : ∫ z, β.normed volume z = 0 := by
    have : (fun z => β.normed volume z) = fun _ => (0 : ℝ) := funext h
    rw [this, integral_zero]
  rw [β.integral_normed] at h1
  exact one_ne_zero h1

/-! ## The piece `RayLift` -/

end IGBlueprint.Root80_5

end

end

end
