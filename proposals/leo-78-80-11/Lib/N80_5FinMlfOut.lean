import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N80_5FinJnExc3
import IGBlueprint.Lib.N80_5FinFixTw
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 80.5, `MeanLimitF`: the outer mean `m`, in a formula

`field_formula`: the proof of `Fill.field_core` (`N80_5FinJnExc2`), unchanged, with the formula of its mean added to the conclusion.
`outer_mean`: under the premises of `UnderExitF` every admitted mean `m` is `diskMean u + c log |z| - c log |u|`, `u` the disk coordinate of `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinMlf

section Core

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper IGBlueprint.Fill
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem field_formula {F : ℂ → ℂ} {U U0 : Set ℂ} (hU0 : U0 = U \ {0}) (hUo : IsOpen U) (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D U) (hF0 : F 0 = 0) {mD : ℂ → ℝ} (hmD : InnerProductSpace.HarmonicOnNhd mD D)
    (c : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Ω → Fld (win U0))
    (hlaw : HasLawOn P (fun ω => pullAdd pWin F (fun _ => 0) (x ω))
      ((gffLaw dWin (fun z => mD z + c * Real.log (‖z‖⁻¹))).map (restrictField pWin))) :
    ∃ (m : ℂ → ℝ) (H : Ω → Fld (win U)),
      (∀ z ∈ U, z ≠ 0 → m z = mD (invFunOn F (dWin : Set ℂ) z) + c * (Real.log ‖z‖ - Real.log ‖invFunOn F (dWin : Set ℂ) z‖)) ∧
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
  have hform : ∀ z ∈ U, z ≠ 0 → m z = mD (G z) + c * (Real.log ‖z‖ - Real.log ‖G z‖) := fun z hz hz0 => by
    show mD (G z) + -(c * Real.log ‖dslope G 0 z‖) = _
    rw [dslope_of_ne _ hz0, slope_def_field, hG0, sub_zero, sub_zero, norm_div,
      Real.log_div (norm_ne_zero_iff.2 (hG0' z hz hz0)) (norm_ne_zero_iff.2 hz0)]
    ring
  refine ⟨m, H, hform, ⟨?_, hadmU⟩, ?_, ?_, hne, hmH, hHm, hHG, ?_⟩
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

end Core

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The disk mean at the disk coordinate of `z`, with the change of the logarithm. -/
def outerMean (p : PairParameters) (c : ℝ) (M : OuterObservation) (z : ℂ) : ℝ :=
  let u := localCoord (InverseOn M.diskChart disc) z
  M.diskMean p u + c * (Real.log ‖z‖ - Real.log ‖u‖)

/-- Two harmonic functions with the same tested values off the point 0 are equal. -/
theorem harm_eq {U U0 : Set ℂ} (hU00 : U0 = U \ {0}) (hU : IsOpen U) {f g : ℂ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ φ : Test (win U0), ∫ z, f z * φ z = ∫ z, g z * φ z) : ∀ z ∈ U, z ≠ 0 → f z = g z := by
  subst hU00
  have hU0 : IsOpen (U \ {0}) := hU.sdiff isClosed_singleton
  have hp : points (win (U \ {0})) = U \ {0} := hU0.interior_eq
  have hfl : LocallyIntegrableOn (fun z => f z - g z) (U \ {0}) :=
    ((hf.sub hg).mono sdiff_subset).locallyIntegrableOn hU0.measurableSet
  have hae : ∀ᵐ z, z ∈ U \ {0} → f z - g z = 0 := by
    refine hU0.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfl fun φ h1 h2 h3 => ?_
    let χ : Test (win (U \ {0})) := ⟨φ, h1, h2, h3.trans (subset_of_eq hp.symm)⟩
    have hi : ∀ {k : ℂ → ℝ}, ContinuousOn k U → Integrable fun z => k z * χ z := fun {k} hk => by
      have h5 : ContinuousOn (fun z => k z * χ z) (tsupport χ) :=
        (hk.mono (χ.tsupport_subset.trans ((subset_of_eq hp).trans sdiff_subset))).mul χ.continuous.continuousOn
      have h6 : IntegrableOn (fun z => k z * χ z) (tsupport χ) := h5.integrableOn_compact χ.hasCompactSupport
      refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h6
      exact subset_tsupport _ fun h => hz (by show k z * χ z = 0; rw [h, mul_zero])
    have h4 := h χ
    calc ∫ z, φ z • (f z - g z) = ∫ z, (f z * χ z - g z * χ z) :=
          integral_congr_ae (Eventually.of_forall fun z => by show φ z * (f z - g z) = f z * φ z - g z * φ z; ring)
      _ = 0 := by rw [integral_sub (hi hf) (hi hg), h4, sub_self]
  intro z hz hz0
  have h1 : (fun w => f w - g w) =ᵐ[volume.restrict (U \ {0})] fun _ => 0 := (ae_restrict_iff' hU0.measurableSet).2 hae
  have h2 := Measure.eqOn_open_of_ae_eq h1 hU0 ((hf.sub hg).mono sdiff_subset) continuousOn_const
  linarith [h2 (show z ∈ U \ {0} from ⟨hz, hz0⟩)]

/-- The tested mean of a free field is the mean. -/
theorem gff_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {H : Ω → Fld U} {m : ℂ → ℝ} (h : GFF P H m) (φ : Test U) :
    ∫ ω, H ω φ ∂P = ∫ z, m z * φ z := by
  have hP := h.1
  have h1 := h.2.2.centered φ
  rw [integral_sub (N26_1Fin.gff_integrable h φ) (integrable_const _), integral_const] at h1
  simpa [sub_eq_zero] using h1

/-- **The outer mean.** -/
theorem outer_mean {p : PairParameters} {M : OuterObservation} (hM : M.good) {c : ℝ} {P : Measure (markedHistory M)}
    [IsProbabilityMeasure P]
    (hlaw : HasLawOn P (fun x => M.diskFieldAtZero p x.2) ((M.regularDisk p c).map (restrictField (win (D \ {0})))))
    {m : ℂ → ℝ} {H : markedHistory M → Fld (win (pt ⁻¹' M.region))} (hm : Harmonic (points (win (pt ⁻¹' M.region))) m)
    (hG : GFF P H m)
    (hres : ∀ᵐ x ∂P, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
      x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) :
    ∀ z ∈ points (win (pt ⁻¹' M.region)), z ≠ 0 → m z = outerMean p c M z := by
  obtain ⟨hUo, hFd, hFi, hF0, hinv, -⟩ := N80_5FinFix.chart_facts hM
  set F : ℂ → ℂ := localCoord M.diskChart with hF
  have hpU : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hUo.interior_eq
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have hpt : ∀ y ∈ M.region, pt (value y) = y := by
    intro y hy
    have hne : y ≠ pole := fun e => by
      have h2 : pole ∈ M.region := e ▸ hy
      unfold OuterObservation.region at h2
      exact connectedComponentIn_subset _ _ h2 (Or.inl h1)
    revert hne
    induction y using OnePoint.rec with
    | infty => exact fun hne => (hne rfl).elim
    | coe z => exact fun _ => rfl
  have hFb : BijOn F D (pt ⁻¹' M.region) := by
    obtain ⟨⟨-, -, hbij, -, -⟩, -⟩ := hM.2.2.2.1
    refine ⟨fun z hz => ?_, hFi, fun u hu => ⟨_, (hinv u hu).1, (hinv u hu).2⟩⟩
    have h2 := hbij.mapsTo (mem_image_of_mem pt hz)
    show pt (value (M.diskChart (pt z))) ∈ M.region
    rw [hpt _ h2]; exact h2
  have hU0 : pt ⁻¹' (M.region \ {pt 0}) = (pt ⁻¹' M.region) \ {0} := by
    ext z
    exact and_congr_right fun _ => not_congr OnePoint.coe_eq_coe
  obtain ⟨m0, H0, hform, -, -, -, -, hm0, -, hG0, hr0⟩ :=
    field_formula (P := P) hU0 hUo hFd hFb hF0 (Root80_5.harmonic_diskMean p M) c (fun x : markedHistory M => x.2) hlaw
  have hle : win (pt ⁻¹' (M.region \ {pt 0})) ≤ win (pt ⁻¹' M.region) := interior_mono (preimage_mono sdiff_subset)
  have hc : ∀ {k : ℂ → ℝ}, Harmonic (points (win (pt ⁻¹' M.region))) k → ContinuousOn k (pt ⁻¹' M.region) := fun hk z hz =>
    (hk z (hpU.symm.subset hz)).1.continuousAt.continuousWithinAt
  have key := harm_eq hU0 hUo (hc hm) (hc hm0) fun φ => by
    let χ : Test (win (pt ⁻¹' M.region)) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hle⟩
    have e1 := gff_mean hG χ
    have e2 := gff_mean hG0 χ
    have e3 : ∫ ω, H ω χ ∂P = ∫ ω, H0 ω χ ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hres, hr0] with ω h3 h4
      have h5 := congrArg (fun k : Fld (win (pt ⁻¹' (M.region \ {pt 0}))) => k φ) (h3.trans h4.symm)
      have hχ : asTest (win (pt ⁻¹' M.region)) φ = χ := N26_1Fin.asTest_eq χ fun z => rfl
      have h6 : ∀ k : Fld (win (pt ⁻¹' M.region)), restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) k φ = k χ := fun k => by
        rw [N4_7.restrictField_apply hle]; exact congrArg k hχ
      rw [← h6, ← h6]; exact h5
    exact e1.symm.trans (e3.trans e2)
  intro z hz hz0
  have hzU : z ∈ pt ⁻¹' M.region := hpU.subset hz
  rw [key z hzU hz0, hform z hzU hz0]
  have h7 : invFunOn F (dWin : Set ℂ) z = localCoord (InverseOn M.diskChart disc) z := by
    have hD : (dWin : Set ℂ) = D := IGBlueprint.Fill.points_dWin
    rw [hD]
    have h8 : ∃ w ∈ D, F w = z := ⟨_, (hinv z hzU).1, (hinv z hzU).2⟩
    exact hFi (invFunOn_mem h8) (hinv z hzU).1 ((invFunOn_eq h8).trans (hinv z hzU).2.symm)
  rw [h7]
  rfl

end IGBlueprint.Lib.N80_5FinMlf
