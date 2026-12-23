import IGBlueprint.Lib.N80_5FinJnExc3

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (4 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

open IGBlueprint.Lib.N79_2

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

noncomputable section

section Levels

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib LQGMetric

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-- The Markov property at a level cut: outside it the extended field is a free field with the mean of
the cut and the correction at the origin. -/
theorem level_markov (p : PairParameters) {M : OuterObservation} (P : Measure (markedHistory M))
    [IsProbabilityMeasure P] (c : ℝ) (s : ℕ → ℝ) (i : LevelIndex s)
    (K : markedHistory M → AnnularCut) (hK : IsLevelCut p s P i K)
    (hcond : Conditional P (fun x => x.1 i.1.1) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (hU0 : ∀ᵐ x ∂P, (x.1 i.1.1).window ≤ win (pt ⁻¹' (M.region \ {pt 0})))
    (H : markedHistory M → Fld (win (pt ⁻¹' M.region))) (hH : Measurable H)
    (hres : ∀ᵐ x ∂P, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
      x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖))
    (φ : Test (win (pt ⁻¹' M.region)))
    (Ψ0 : AnnularCut → ℂ) (hΨ0m : Measurable Ψ0) (Z : Set AnnularCut) (hZm : MeasurableSet Z)
    (hZ : ∀ᵐ x ∂P, K x ∉ Z)
    (hΨ0 : ∀ J : AnnularCut, J.marked → J ∉ Z → tsupport φ ⊆ points J.window →
      Ψ0 J = levelChar p c φ J)
    (A : Set AnnularCut) (hA : MeasurableSet A)
    (hAφ : ∀ J ∈ A, J.marked → J ∉ Z → tsupport φ ⊆ points J.window) :
    ∫ x in K ⁻¹' A, cis (H x φ) ∂P = ∫ x in K ⁻¹' A, levelChar p c φ (K x) ∂P := by
  obtain ⟨hKm, hKae, hKeq⟩ := hK
  set n := i.1.1 with hn
  set t : ℝ := (i.1.2 : ℝ) with ht
  let U0 : Window := win (pt ⁻¹' (M.region \ {pt 0}))
  let U : Window := win (pt ⁻¹' M.region)
  have hU0U : U0 ≤ U := interior_mono (preimage_mono diff_subset)
  set cφ : ℝ := ∫ z, c * Real.log ‖z‖ * φ z with hcφ
  -- bounded measurable version of the Gaussian value
  set Ψ : AnnularCut → ℂ := fun J => if ‖Ψ0 J‖ ≤ 1 then Ψ0 J else 0 with hΨ
  have hΨm : Measurable Ψ := Measurable.ite (measurableSet_le hΨ0m.norm measurable_const) hΨ0m
    measurable_const
  have hΨb : ∀ J, ‖Ψ J‖ ≤ 1 := by
    intro J
    simp only [hΨ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one
  have hΨJ : ∀ J : AnnularCut, J.marked → J ∉ Z → J ∈ A → levelChar p c φ J = Ψ J := by
    intro J hJ hJZ hJA
    have h0 : tsupport φ ⊆ points J.window := hAφ J hJA hJ hJZ
    have h1 := hΨ0 J hJ hJZ h0
    have h2 := norm_levelChar_le p c hJ φ h0
    simp only [hΨ, h1, if_pos h2]
  -- the two sides as integrals over all histories
  set fL : markedHistory M → ℂ := (K ⁻¹' A).indicator (fun x => cis (H x φ)) with hfL
  set fR : markedHistory M → ℂ := (K ⁻¹' A).indicator (fun x => Ψ (K x)) with hfR
  have hcis : Measurable fun x => cis (H x φ) := by
    have h1 : Measurable fun x => H x φ := (LQGMetric.measurable_distOn_apply φ).comp hH
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
  have hcis1 : ∀ r : ℝ, ‖cis r‖ = 1 := fun r => Complex.norm_exp_ofReal_mul_I r
  have hfLm : Measurable fL := hcis.indicator (hKm hA)
  have hfRm : Measurable fR := (hΨm.comp hKm).indicator (hKm hA)
  have hfLb : ∀ x, ‖fL x‖ ≤ 1 := fun x =>
    (norm_indicator_le_norm_self _ _).trans (hcis1 _).le
  have hfRb : ∀ x, ‖fR x‖ ≤ 1 := fun x => (norm_indicator_le_norm_self _ _).trans (hΨb _)
  -- disintegration over the listed cut
  have : StandardBorelSpace AnnularCut := cut_standard
  have hev : Measurable (fun x : markedHistory M => x.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  obtain ⟨κ, hGiven, hlaw⟩ := hcond
  obtain ⟨hmix, hfib⟩ := fibre_facts P _ hev κ hGiven
  have hKfib := hKeq κ hGiven hlaw
  obtain ⟨-, -, hκm, hκp, -⟩ := hGiven
  set ν : Measure AnnularCut := P.map (fun x => x.1 n) with hν
  have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hsum : ∀ f : markedHistory M → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      ∫ x, f x ∂P = ∫ I, ∫ x, f x ∂κ I ∂ν := fun f hf hb =>
    integral_of_mixture ν κ hκm P hmix f hf 1 hb
  -- the statement on one fibre
  have key : ∀ᵐ I ∂ν, ∫ x, fL x ∂κ I = ∫ x, fR x ∂κ I := by
    filter_upwards [hfib _ (((hKae.and hU0).and hres).and hZ), hlaw, hκp, hKfib]
      with I hI hlawI hprob heqI
    have : IsProbabilityMeasure (κ I) := hprob
    obtain ⟨x0, ⟨⟨⟨⟨hmk0, hgr0, -⟩, hw0⟩, -⟩, -⟩, hx0⟩ := hI.exists
    have hIm : I.marked := hx0 ▸ hmk0
    have hIg : I.grows p t (I.unselectedGrowth p t) := hx0 ▸ hgr0
    have hIU0 : I.window ≤ U0 := hx0 ▸ hw0
    by_cases hφI : tsupport φ ⊆ points I.window
    swap
    · have h0 : ∀ᵐ x ∂κ I, K x ∉ A := by
        filter_upwards [hI] with x hx hxA
        obtain ⟨⟨⟨⟨⟨-, -, hm4, hle⟩, -⟩, -⟩, hxZ⟩, hxI⟩ := hx
        rw [hxI] at hle
        exact hφI ((hAφ _ hxA hm4 hxZ).trans hle)
      refine integral_congr_ae (h0.mono fun x hx => ?_)
      have h1 : x ∉ K ⁻¹' A := hx
      simp only [hfL, hfR, indicator_of_notMem h1]
    set ψI : Test I.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφI⟩ with hψI
    set F : Fld I.window → AnnularCut := I.unselectedGrowth p t with hF
    obtain ⟨hFm, hFgr, hFc⟩ := hIg
    set F' := hFm.mk F with hF'
    have hF'm : Measurable F' := hFm.measurable_mk
    set hh : markedHistory M → Fld I.window := fun x => restrictField I.window x.2 with hhh
    obtain ⟨hhm, hhlaw⟩ := hlawI
    set γ : Measure (Fld I.window) := I.gaussian p with hγ
    have hγprob : IsProbabilityMeasure γ := by
      rw [← hhlaw]
      exact (Measure.isProbabilityMeasure_map_iff hhm).2 inferInstance
    have hFF' : ∀ᵐ x ∂κ I, F (hh x) = F' (hh x) := by
      have h1 : ∀ᵐ h ∂(κ I).map hh, F h = F' h := by
        rw [hhlaw]
        exact hFm.ae_eq_mk
      exact ae_of_ae_map hhm h1
    have hcisψ : Measurable fun h : Fld I.window => cis (h ψI) := by
      have h1 : Measurable fun h : Fld I.window => h ψI := LQGMetric.measurable_distOn_apply ψI
      unfold cis
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
    set gL : Fld I.window → ℂ := (F' ⁻¹' A).indicator (fun h => cis (h ψI) * cis cφ) with hgL
    set gR : Fld I.window → ℂ := (F' ⁻¹' A).indicator (fun h => Ψ (F' h)) with hgR
    have hgLm : Measurable gL := (hcisψ.mul_const _).indicator (hF'm hA)
    have hgRm : Measurable gR := (hΨm.comp hF'm).indicator (hF'm hA)
    have hL : ∀ᵐ x ∂κ I, fL x = gL (hh x) ∧ fR x = gR (hh x) := by
      filter_upwards [hI, hFF', heqI] with x hx hxF hKx
      obtain ⟨⟨⟨⟨-, -⟩, hHx⟩, -⟩, hxI⟩ := hx
      have hKF : K x = F' (hh x) := hKx.trans hxF
      have hmem : x ∈ K ⁻¹' A ↔ hh x ∈ F' ⁻¹' A := by
        show K x ∈ A ↔ F' (hh x) ∈ A
        rw [hKF]
      have hHφ : H x φ = hh x ψI + cφ := by
        set ψ0 : Test U0 := asTest U0 ψI with hψ0
        have e0 : ∀ z, ψ0 z = φ z := fun z => IGBlueprint.Lib.N4_7.asTest_apply hIU0 ψI z
        have e1 : restrictField U0 (H x) ψ0 = H x φ := by
          rw [IGBlueprint.Lib.N4_7.restrictField_apply hU0U]
          exact congrArg (H x) (DFunLike.ext _ _ fun z =>
            (IGBlueprint.Lib.N4_7.asTest_apply hU0U ψ0 z).trans (e0 z))
        have e2 : hh x ψI = x.2 ψ0 := IGBlueprint.Lib.N4_7.restrictField_apply hIU0 x.2 ψI
        have hlog : LocallyIntegrableOn (fun z : ℂ => c * Real.log ‖z‖) (points U0) := by
          refine ContinuousOn.locallyIntegrableOn (fun z hz => ?_) U0.isOpen.measurableSet
          have hz0 : z ≠ 0 := by
            intro h0
            have h1 : z ∈ pt ⁻¹' (M.region \ {pt 0}) := interior_subset hz
            exact h1.2 (by rw [h0]; rfl)
          exact (continuousAt_const.mul
            (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0))).continuousWithinAt
        have e3 : regular U0 (fun z => c * Real.log ‖z‖) ψ0 = cφ := by
          rw [IGBlueprint.Lib.N25_2.regular_apply hlog]
          exact integral_congr_ae (ae_of_all _ fun z => by simp only [e0])
        have e4 : restrictField U0 (H x) = x.2 + regular U0 (fun z => c * Real.log ‖z‖) := hHx
        rw [← e1, e4, e2, ← e3]
        rfl
      refine ⟨?_, ?_⟩
      · by_cases h : x ∈ K ⁻¹' A
        · simp only [hfL, hgL, indicator_of_mem h, indicator_of_mem (hmem.1 h), hHφ]
          unfold cis
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        · simp only [hfL, hgL, indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]
      · by_cases h : x ∈ K ⁻¹' A
        · simp only [hfR, hgR, indicator_of_mem h, indicator_of_mem (hmem.1 h), hKF]
        · simp only [hfR, hgR, indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]
    have hpush : ∀ g : Fld I.window → ℂ, Measurable g → ∫ x, g (hh x) ∂κ I = ∫ h, g h ∂γ := by
      intro g hg
      rw [← hhlaw]
      exact (integral_map hhm hg.aestronglyMeasurable).symm
    rw [integral_congr_ae (hL.mono fun x h => h.1), integral_congr_ae (hL.mono fun x h => h.2),
      hpush gL hgLm, hpush gR hgRm, hgL, hgR, integral_indicator (hF'm hA),
      integral_indicator (hF'm hA), integral_mul_const]
    -- the law of the field outside the grown cut
    obtain ⟨Kγ, hGiv, hR⟩ := hFc
    obtain ⟨hFm2, -, hKm2, hKp2, hdis2⟩ := hGiv
    set E : Set (Fld I.window) := F' ⁻¹' A with hE
    have hEF : (F ⁻¹' A : Set (Fld I.window)) =ᵐ[γ] E := by
      refine eventuallyEq_set.2 (hFm.ae_eq_mk.mono fun h hh' => ?_)
      show F h ∈ A ↔ F' h ∈ A
      rw [← show F h = F' h from hh']
    have hKF : AEMeasurable (fun h => Kγ (F h)) γ := hKm2.comp_aemeasurable hFm2
    have hmix2 : ∫ h in E, cis (h ψI) ∂γ = ∫ h in E, ∫ g, cis (g ψI) ∂Kγ (F h) ∂γ := by
      refine integral_of_mixture (γ.restrict E) (fun h => Kγ (F h)) hKF.restrict (γ.restrict E)
        (fun S hS => ?_) _ hcisψ 1 (fun h => (hcis1 _).le)
      have h1 := hdis2 A S hA hS
      simp only [id_eq] at h1
      rw [Measure.restrict_apply hS, ← Measure.restrict_congr_set hEF, ← h1]
      refine measure_congr (eventuallyEq_set.2 ?_)
      filter_upwards [eventuallyEq_set.1 hEF] with h hh'
      show (h ∈ S ∧ h ∈ E) ↔ (F h ∈ A ∧ h ∈ S)
      rw [and_comm, show F h ∈ A ↔ h ∈ E from hh']
    have hFZ : ∀ᵐ h ∂γ, F' h ∉ Z := by
      have h1 : ∀ᵐ x ∂κ I, F' (hh x) ∉ Z := by
        filter_upwards [hI, hFF', heqI] with x hx hxF hKx
        obtain ⟨⟨⟨⟨-, -⟩, -⟩, hxZ⟩, hxI⟩ := hx
        have hKF : K x = F' (hh x) := hKx.trans hxF
        rwa [hKF] at hxZ
      rw [← hhlaw]
      exact (ae_map_iff hhm (p := fun h => F' h ∉ Z) (hF'm hZm).compl).2 h1
    have hval : ∀ᵐ h ∂γ, h ∈ E → cis cφ * ∫ g, cis (g ψI) ∂Kγ (F h) = levelChar p c φ (F h) := by
      filter_upwards [hFgr, ae_of_ae_map hFm2 hR, eventuallyEq_set.1 hEF, hFm.ae_eq_mk, hFZ]
        with h hgr hRh hhE hFeq hFZh hmemE
      have hJA : F h ∈ A := hhE.2 hmemE
      set J := F h with hJ
      obtain ⟨Acur, -, hJo, hJm, -, -, hpre, -⟩ := hgr
      have hJI : J.window ≤ I.window := by
        have h1 : J.region ⊆ I.region := by
          have h2 : I.stub.trace ⊆ J.stub.trace := by
            obtain ⟨u, hu, he⟩ := hpre.1
            rw [← he, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl hu.1 hu.2]
            rintro _ ⟨v, hv, rfl⟩
            exact ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, rfl⟩
          have h3 : I.fill ⊆ J.fill :=
            compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h2))
          show J.outer.region \ J.fill ⊆ I.outer.region \ I.fill
          rw [hJo]
          exact diff_subset_diff_right h3
        exact interior_mono (preimage_mono h1)
      have hJZ : J ∉ Z := by
        rw [hJ, show F h = F' h from hFeq]
        exact hFZh
      have hφJ : tsupport φ ⊆ points J.window := hAφ J hJA hJm hJZ
      set ψJ : Test J.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφJ⟩ with hψJ
      obtain ⟨⟨hrm, hrlaw⟩, -⟩ := hRh
      have hψ : ∀ g : Fld I.window, g ψI = restrictField J.window g ψJ := by
        intro g
        rw [IGBlueprint.Lib.N4_7.restrictField_apply hJI]
        exact congrArg g (DFunLike.ext _ _ fun z =>
          (IGBlueprint.Lib.N4_7.asTest_apply hJI ψJ z).symm)
      have hadm := IGBlueprint.QLines.cut_window_admissible hJm
      have hmc : ContinuousOn (J.physicalMean p) (points J.window) := fun z hz =>
        (IGBlueprint.QLines.physicalMean_harmonic p hJm z hz).1.continuousAt.continuousWithinAt
      have hml := hmc.locallyIntegrableOn (μ := volume) J.window.isOpen.measurableSet
      have hchar := (integral_cis_gffLaw_window hadm hml ψJ).2
      have h5 : ∫ g, cis (g ψI) ∂Kγ J = ∫ k, cis (k ψJ) ∂J.gaussian p := by
        have hm2 : Measurable fun k : Fld J.window => cis (k ψJ) := by
          have h6 : Measurable fun k : Fld J.window => k ψJ :=
            LQGMetric.measurable_distOn_apply ψJ
          unfold cis
          exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h6).mul_const _)
        rw [← hrlaw, integral_map hrm hm2.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun g => by simp only [hψ])
      have hsplit : levelMean p c φ J = (∫ z, J.physicalMean p z * φ z) + cφ := by
        have hsupp : ∀ z, z ∉ tsupport φ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
        have hint : ∀ f : ℂ → ℝ, ContinuousOn f (points J.window) →
            Integrable (fun z => f z * φ z) := by
          intro f hf
          have h7 : IntegrableOn (fun z => f z * φ z) (tsupport φ) volume :=
            ((hf.mono hφJ).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
          refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h7
          by_contra h8
          exact hz (by simp [hsupp z h8])
        have hlogJ : ContinuousOn (fun z : ℂ => c * Real.log ‖z‖) (points J.window) := by
          intro z hz
          have hz0 : z ≠ 0 := by
            intro h0
            have h9 : z ∈ pt ⁻¹' (M.region \ {pt 0}) := interior_subset (hIU0 (hJI hz))
            exact h9.2 (by rw [h0]; rfl)
          exact (continuousAt_const.mul
            (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0))).continuousWithinAt
        rw [hcφ]
        unfold levelMean
        rw [← integral_add (hint _ hmc) (hint _ hlogJ)]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [h5]
      show cis cφ * ∫ k, cis (k ψJ) ∂gffLaw J.window (J.physicalMean p) = _
      rw [hchar]
      unfold levelChar levelCov
      rw [hsplit]
      show cis cφ * charGaussian (∫ z, J.physicalMean p z * φ z) (greenCov (points J.window) φ φ)
        = charGaussian ((∫ z, J.physicalMean p z * φ z) + cφ) (greenCov (points J.window) φ φ)
      unfold charGaussian cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hΨF : ∀ᵐ h ∂γ, h ∈ E → levelChar p c φ (F h) = Ψ (F' h) := by
      filter_upwards [hFgr, hFm.ae_eq_mk, eventuallyEq_set.1 hEF, hFZ] with h hgr h1 h2 h3 hmemE
      have hJA : F h ∈ A := h2.2 hmemE
      obtain ⟨Acur, -, hcut⟩ := hgr
      have hJZ : F h ∉ Z := by
        rw [show F h = F' h from h1]
        exact h3
      rw [hΨJ _ hcut.2.1 hJZ hJA, show F h = F' h from h1]
    rw [hmix2, ← integral_mul_const]
    refine setIntegral_congr_ae (hF'm hA) ?_
    filter_upwards [hval, hΨF] with h h1 h2 hmemE
    rw [mul_comm, h1 hmemE, h2 hmemE]
  have h1 : ∫ x in K ⁻¹' A, cis (H x φ) ∂P = ∫ x, fL x ∂P :=
    (integral_indicator (hKm hA)).symm
  have h2 : ∫ x in K ⁻¹' A, levelChar p c φ (K x) ∂P = ∫ x, fR x ∂P := by
    rw [← integral_indicator (hKm hA)]
    refine integral_congr_ae ?_
    filter_upwards [hKae, hZ] with x hxK hxZ
    by_cases h : x ∈ K ⁻¹' A
    · simp only [hfR, indicator_of_mem h]
      exact hΨJ _ hxK.2.2.1 hxZ h
    · simp only [hfR, indicator_of_notMem h]
  rw [h1, h2, hsum fL hfLm hfLb, hsum fR hfRm hfRb]
  exact integral_congr_ae key

end IGBlueprint.Root80_5

namespace IGBlueprint.Root80_5

/-- `ExteriorMarkov` with the premise `T` on the fibres. -/
def ExteriorMarkovWith (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let K := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧
            GreenGivenOn J (readSigma J K) Prod.snd N
              (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
              (fun y => y.1.exterior (τ y.1))

theorem exteriorMarkovWith_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hM0 : CutMeasurable p) (hG : LevelGrowth p) (hR : LevelReading p T) :
    ExteriorMarkovWith p T := by
  intro M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  have h1 := hG M hM hm s μ hs R hRe ζ hζ L hL hRL hfib
  have h2 := hR M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  -- the windows of the listed cuts avoid the origin
  have h3 : ∀ᵐ x ∂ R, ∀ n, (x.1 n).window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
    obtain ⟨-, -, hae, -⟩ := hRe
    filter_upwards [hae] with x hx n
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun k => (x.1 k).region) n).trans (subset_of_eq hx.2.1)
  have h4 := ae_bind_fibre ζ L (hRL ▸ h3)
  have hsinf : Tendsto s atTop atTop := hs.2.1
  have : Nonempty (LevelIndex s) := by
    obtain ⟨n, hn⟩ := (hsinf.eventually_gt_atTop 1).exists
    exact ⟨⟨(n, 1), by simp, by simpa using hn⟩⟩
  filter_upwards [h1, h2, hfib, h4] with c hc1 hc2 hc hU0
  intro hlaw V a hV ha haP m H hU hH hG' hres τ hτ
  have hprob : IsProbabilityMeasure (L c) := hc.1
  choose K hK using hc1
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ := hc2 hlaw V a hV ha haP m H hU hH hG' hres τ hτ K hK
  intro J Kτ
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  refine ⟨N, hN1, hN2, hN3, fun φ => ?_⟩
  set Ψm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := hpair.mk _ with hΨm
  have hΨmm : Measurable Ψm := hpair.measurable_mk
  have hΨae : ∀ᵐ x ∂L c, (a x, H x) = Ψm x := hpair.ae_eq_mk
  have hJ : J = (L c).map Ψm := Measure.map_congr hΨae
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have h𝒦le : readSigma J Kτ
      ≤ (inferInstance : MeasurableSpace (ExitPair (win (pt ⁻¹' M.region)))) :=
    IGBlueprint.Lib.N42_1Fin.readSigma_le Kτ
  have hGsle : MeasurableSpace.comap Ψm (readSigma J Kτ)
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) :=
    (MeasurableSpace.comap_mono h𝒦le).trans hΨmm.comap_le
  set f : markedHistory M → ℂ := fun x => cis (H x φ) with hf
  have hfm : Measurable f := by
    have h5 : Measurable fun x => H x φ := (LQGMetric.measurable_distOn_apply φ).comp hH
    unfold f cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hfC : ∀ x, ‖f x‖ ≤ 1 := fun x => (Complex.norm_exp_ofReal_mul_I (H x φ)).le
  have hfi : Integrable f (L c) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfC)
  have hKmarked : ∀ᵐ x ∂L c, ∀ i, (K i x).marked :=
    ae_all_iff.2 fun i => (hK i).2.1.mono fun x h => h.2.2.1
  have hmeas : ∀ i, ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧
      MeasurableSet Z ∧ Measurable Ψ ∧ (∀ᵐ x ∂L c, K i x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J) := fun i =>
    hM0 c _ φ (markedHistory M) (L c) (K i) (hK i).1 ((hK i).2.1.mono fun x h => h.2.2.1)
  choose C Z Ψ0 hCm hZm hΨ0m hZ hCZ using hmeas
  set W : LevelIndex s → Set (markedHistory M) := fun i => K i ⁻¹' C i with hW
  set Ψ : LevelIndex s → AnnularCut → ℂ := fun i J => if ‖Ψ0 i J‖ ≤ 1 then Ψ0 i J else 0 with hΨ
  have hΨmeas : ∀ i, Measurable (Ψ i) := fun i =>
    Measurable.ite (measurableSet_le (hΨ0m i).norm measurable_const) (hΨ0m i) measurable_const
  have hΨb : ∀ i J, ‖Ψ i J‖ ≤ 1 := by
    intro i J
    simp only [hΨ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one
  have hgood : ∀ᵐ x ∂L c, ∀ i, (x ∈ W i ↔ tsupport φ ⊆ points (K i x).window) ∧
      (tsupport φ ⊆ points (K i x).window → Ψ i (K i x) = levelChar p c φ (K i x)) := by
    filter_upwards [hKmarked, ae_all_iff.2 hZ] with x hx hxZ i
    have h5 := hCZ i _ (hx i) (hxZ i)
    refine ⟨h5.1, fun h6 => ?_⟩
    have h7 := h5.2 h6
    have h8 := norm_levelChar_le p c (hx i) φ h6
    simp only [hΨ, h7, if_pos h8]
  have hcomap : ∀ i, MeasurableSpace.comap (K i) inferInstance
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) := fun i => (hK i).1.comap_le
  have hmarkov : ∀ i (B : Set (markedHistory M)),
      MeasurableSet[MeasurableSpace.comap (K i) inferInstance] B →
      ∫ x in B ∩ W i, f x ∂L c = ∫ x in B ∩ W i, Ψ i (K i x) ∂L c := by
    rintro i B ⟨A, hA, rfl⟩
    have h5 := level_markov p (L c) c s i (K i) (hK i) (hc.2.2.1 i.1.1)
      (hU0.mono fun x h => h i.1.1) H hH hres φ (Ψ0 i) (hΨ0m i) (Z i) (hZm i) (hZ i)
      (fun J h1 h2 h3 => (hCZ i J h1 h2).2 h3) (A ∩ C i) (hA.inter (hCm i))
      (fun J h1 h2 h3 => (hCZ i J h2 h3).1.1 h1.2)
    rw [show K i ⁻¹' A ∩ W i = K i ⁻¹' (A ∩ C i) from rfl]
    rw [h5]
    refine setIntegral_congr_ae ((hK i).1 (hA.inter (hCm i))) ?_
    filter_upwards [hgood] with x hx hxm
    have h6 := (hx i).1.1 hxm.2
    exact ((hx i).2 h6).symm
  obtain ⟨idx, had, hlim⟩ := hN5 φ
  have had' : ∀ n i (S : Set (markedHistory M)), MeasurableSet[(MeasurableSpace.comap Ψm (readSigma J Kτ))] S →
      Known (L c) (MeasurableSpace.comap (K i) inferInstance) (S ∩ {x | idx n x = i}) := by
    rintro n i S ⟨T, hT, rfl⟩
    obtain ⟨B, hB, hBae⟩ := had n i T hT
    refine ⟨B, hB, ?_⟩
    filter_upwards [hBae, hΨae] with x h5 h6
    rw [← h5]
    show (Ψm x ∈ T ∧ idx n x = i) ↔ ((a x, H x) ∈ T ∧ idx n x = i)
    rw [h6]
  have hpass : ∀ n, ∃ Gm : MeasurableSpace (markedHistory M), (MeasurableSpace.comap Ψm (readSigma J Kτ)) ≤ Gm ∧
      Gm ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) ∧
      ∀ᵐ x ∂L c, x ∈ W (idx n x) → (L c)[f | Gm] x = Ψ (idx n x) (K (idx n x) x) := fun n =>
    condExp_random_index (MeasurableSpace.comap Ψm (readSigma J Kτ)) (L c) f hfi (fun i => MeasurableSpace.comap (K i) inferInstance) hcomap
      W (fun i => ⟨C i, hCm i, rfl⟩) (fun i x => Ψ i (K i x))
      (fun i => ((hΨmeas i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun x _ => hΨb _ _) hmarkov (idx n) hGsle (had' n)
  choose Gm hGm1 hGm2 hGm3 using hpass
  -- the limit
  set gJ : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y =>
    charGaussian (N y φ) (greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ)
    with hgJ
  have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hgJm : AEStronglyMeasurable[(readSigma J Kτ)] gJ J := by
    have h5 : AEStronglyMeasurable[(readSigma J Kτ)] (fun y => N y φ) J := by
      have h6 : Measurable[(readSigma J Kτ)] (hN2.mk N) := by
        intro B hB
        refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hN2.measurable_mk hB, ?_⟩
        obtain ⟨B', hB', hae⟩ := hN3 B hB
        obtain ⟨_, E, hE, hEae⟩ : MeasurableSet B' ∧ _ :=
          IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 hB'
        refine ⟨E, hE, ?_⟩
        filter_upwards [hae, hEae, hN2.ae_eq_mk] with y h7 h8 h9
        rw [mem_preimage, ← h9]
        exact (show y ∈ N ⁻¹' B ↔ y ∈ B' from h7).trans h8
      refine ⟨fun y => hN2.mk N y φ,
        ((LQGMetric.measurable_distOn_apply φ).comp h6).stronglyMeasurable, ?_⟩
      filter_upwards [hN2.ae_eq_mk] with y h
      rw [h]
    exact hcg.comp_aestronglyMeasurable₂ h5 (hN4 φ).2
  set gm : ExitPair (win (pt ⁻¹' M.region)) → ℂ := hgJm.mk gJ with hgm
  have hgmm : StronglyMeasurable[(readSigma J Kτ)] gm := hgJm.stronglyMeasurable_mk
  have hgmae : ∀ᵐ x ∂L c, gJ (Ψm x) = gm (Ψm x) := by
    have h5 : gJ =ᵐ[(L c).map Ψm] gm := by
      rw [← hJ]
      exact hgJm.ae_eq_mk
    exact ae_of_ae_map hΨmm.aemeasurable h5
  have hg : AEStronglyMeasurable[(MeasurableSpace.comap Ψm (readSigma J Kτ))] (fun x => gm (Ψm x)) (L c) :=
    (hgmm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
  obtain ⟨E', hE', hEE'⟩ := (hN4 φ).1
  set Eh : Set (markedHistory M) := {x | tsupport φ ⊆ (a x).exterior (τ (a x))} with hEh
  have hEB : ∀ᵐ x ∂L c, x ∈ Eh ↔ x ∈ Ψm ⁻¹' E' := by
    have hEE2 : ∀ᵐ y ∂(L c).map Ψm, y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' := by
      rw [← hJ]
      exact hEE'
    filter_upwards [ae_of_ae_map hΨmm.aemeasurable hEE2, hΨae] with x h5 h6
    rw [mem_preimage, ← h5, ← h6]
    exact Iff.rfl
  have key : ∀ᵐ x ∂L c, x ∈ Eh → (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] x = gm (Ψm x) := by
    refine condExp_eq_of_limit (L c) (MeasurableSpace.comap Ψm (readSigma J Kτ)) Gm hGsle hGm2 hGm1 f (fun x => gm (Ψm x))
      (fun n x => Ψ (idx n x) (K (idx n x) x)) hfi 1 (ae_of_all _ hfC) Eh (Ψm ⁻¹' E') ⟨E', hE', rfl⟩ hEB hg
      (fun n => {x | x ∈ W (idx n x)}) hGm3 ?_ ?_
    · filter_upwards [hlim, hgood] with x h5 h6 h7
      filter_upwards [(h5 h7).1] with n h8
      exact (h6 _).1.2 h8
    · filter_upwards [hlim, hgood, hΨae, hgmae] with x h5 h6 h7 h8 h9
      obtain ⟨h10, h11, h12⟩ := h5 h9
      have h13 : Tendsto (fun n => levelChar p c φ (K (idx n x) x)) atTop (𝓝 (gJ (Ψm x))) := by
        have h14 := (hcg.tendsto (N (a x, H x) φ,
          greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ)).comp
          (h11.prodMk_nhds h12)
        rw [← h7]
        exact h14
      rw [← h8]
      refine h13.congr' ?_
      filter_upwards [h10] with n h15
      exact ((h6 _).2 h15).symm
  -- back to the law of the exit pair
  set f' : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y => cis (y.2 φ) with hf'
  have hf'm : Measurable f' := by
    have h5 : Measurable fun y : ExitPair (win (pt ⁻¹' M.region)) => y.2 φ :=
      (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
    unfold f' cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hf'i : Integrable f' J := Integrable.of_bound hf'm.aestronglyMeasurable 1
    (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I (y.2 φ)).le)
  set hcond : ExitPair (win (pt ⁻¹' M.region)) → ℂ := J[f' | (readSigma J Kτ)] with hhcond
  have hhm : StronglyMeasurable[(readSigma J Kτ)] hcond := stronglyMeasurable_condExp
  have hff' : ∀ᵐ x ∂L c, f x = f' (Ψm x) := by
    filter_upwards [hΨae] with x hx
    show cis (H x φ) = cis ((Ψm x).2 φ)
    rw [← hx]
  have hback : (fun x => hcond (Ψm x)) =ᵐ[L c] (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGsle hfi ?_ ?_
      (hhm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
    · intro S _ _
      have h5 : Integrable hcond ((L c).map Ψm) := hJ ▸ integrable_condExp
      exact (h5.comp_measurable hΨmm).integrableOn
    · rintro S ⟨T, hT, rfl⟩ _
      have hTm : MeasurableSet T := h𝒦le T hT
      have h5 : ∫ y in T, hcond y ∂J = ∫ y in T, f' y ∂J := setIntegral_condExp h𝒦le hf'i hT
      rw [hJ, setIntegral_map hTm (hhm.mono h𝒦le).aestronglyMeasurable hΨmm.aemeasurable,
        setIntegral_map hTm hf'm.aestronglyMeasurable hΨmm.aemeasurable] at h5
      refine h5.trans (setIntegral_congr_ae (hΨmm hTm) ?_)
      exact hff'.mono fun x h _ => h.symm
  have hfinal : ∀ᵐ y ∂J, y ∈ E' → hcond y = gm y := by
    have hm5 : MeasurableSet {y | y ∈ E' → hcond y = gm y} := by
      have h5 : MeasurableSet E' := h𝒦le E' hE'
      have h6 : MeasurableSet {y | hcond y = gm y} :=
        (hhm.mono h𝒦le).measurableSet_eq_fun (hgmm.mono h𝒦le)
      have h7 : {y | y ∈ E' → hcond y = gm y} = E'ᶜ ∪ {y | hcond y = gm y} := by
        ext y
        simp [imp_iff_not_or]
      rw [h7]
      exact h5.compl.union h6
    have hm6 : ∀ᵐ y ∂(L c).map Ψm, y ∈ E' → hcond y = gm y := by
      refine (ae_map_iff hΨmm.aemeasurable hm5).2 ?_
      filter_upwards [hback, key, hEB] with x h5 h6 h7 h8
      have h9 : x ∈ Eh := h7.2 h8
      rw [h5, h6 h9]
    rw [← hJ] at hm6
    exact hm6
  filter_upwards [hfinal, hEE', hgJm.ae_eq_mk] with y h5 h6 h7 h8
  have h9 : y ∈ E' := (show y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' from h6).1 h8
  show hcond y = gJ y
  rw [h5 h9, h7]

end IGBlueprint.Root80_5

end Levels

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem xc_cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem xc_cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp xc_cut_tuple)))

theorem xc_cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp xc_cut_tuple))))

theorem xc_cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp xc_cut_tuple))))

theorem xc_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem xc_slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (xc_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (xc_cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (xc_cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div xc_cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]

instance xc_stdCut : StandardBorelSpace AnnularCut := cut_standard

instance xc_stdFld (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _

/-! ### Laws of fibres -/

theorem xc_ae_map_fibre {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (ζ : Measure ℝ)
    (L : Kernel ℝ Ω) {F : Ω → α} (hF : Measurable F) {P : α → Prop}
    (h : ∀ᵐ a ∂(ζ.bind L).map F, P a) : ∀ᵐ c ∂ζ, ∀ᵐ a ∂(L c).map F, P a := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.map_apply hF hNm, Measure.bind_apply (hF hNm) L.measurable.aemeasurable,
    lintegral_eq_zero_iff (L.measurable_coe (hF hNm))] at hN0
  filter_upwards [hN0] with c hc
  rw [ae_iff]
  refine measure_mono_null hN ?_
  rw [Measure.map_apply hF hNm]
  exact hc

theorem xc_bind_fibre {Ω : Type*} [MeasurableSpace Ω] (ζ : Measure ℝ) (L : Kernel ℝ Ω)
    {c0 : Ω → ℝ} (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc0 : Measurable c0)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ x, (c0 ⁻¹' C).indicator f x ∂ζ.bind L = ∫⁻ c in C, ∫⁻ x, f x ∂L c ∂ζ := by
  rw [Measure.lintegral_bind L.measurable.aemeasurable (hf.indicator (hc0 hC)).aemeasurable,
    ← lintegral_indicator hC]
  refine lintegral_congr_ae ?_
  filter_upwards [hc] with c h
  by_cases hcC : c ∈ C
  · rw [indicator_of_mem hcC]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    exact indicator_of_mem (s := c0 ⁻¹' C)
      (show x ∈ c0 ⁻¹' C by rw [mem_preimage, hx]; exact hcC) f
  · rw [indicator_of_notMem hcC]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with x hx
    have h' : x ∉ c0 ⁻¹' C := fun h'' => hcC (by rw [← hx]; exact h'')
    show (c0 ⁻¹' C).indicator f x = 0
    exact indicator_of_notMem h' f

theorem xc_bind_fibre_set {Ω : Type*} [MeasurableSpace Ω] (ζ : Measure ℝ) (L : Kernel ℝ Ω)
    {c0 : Ω → ℝ} (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc0 : Measurable c0)
    {S : Set Ω} (hS : MeasurableSet S) {C : Set ℝ} (hC : MeasurableSet C) :
    (ζ.bind L) (c0 ⁻¹' C ∩ S) = ∫⁻ c in C, L c S ∂ζ := by
  have h := xc_bind_fibre ζ L hc hc0 (f := S.indicator 1) (measurable_one.indicator hS) hC
  rw [indicator_indicator, lintegral_indicator_one ((hc0 hC).inter hS)] at h
  simp only [lintegral_indicator_one hS] at h
  exact h

theorem xc_countable_pi (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    ∃ C : Set (Set α), C.Countable ∧ IsPiSystem C ∧
      ‹MeasurableSpace α› = MeasurableSpace.generateFrom C ∧ univ ∈ C ∧
      ∀ s ∈ C, MeasurableSet s := by
  set G := MeasurableSpace.countableGeneratingSet α with hG
  set C := sInter '' {t : Set (Set α) | t.Finite ∧ t ⊆ G} with hC
  have hmeas : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨t, ⟨ht, htG⟩, rfl⟩
    exact ht.measurableSet_sInter fun s hs =>
      MeasurableSpace.measurableSet_countableGeneratingSet (htG hs)
  refine ⟨C, ?_, ?_, ?_, ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩, hmeas⟩
  · exact (countable_setOf_finite_subset
      (MeasurableSpace.countable_countableGeneratingSet (α := α))).image _
  · rintro _ ⟨t1, ⟨h1, h1G⟩, rfl⟩ _ ⟨t2, ⟨h2, h2G⟩, rfl⟩ -
    exact ⟨t1 ∪ t2, ⟨h1.union h2, union_subset h1G h2G⟩, sInter_union _ _⟩
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hmeas)
    conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
    refine MeasurableSpace.generateFrom_mono fun s hs => ?_
    exact ⟨{s}, ⟨finite_singleton s, singleton_subset_iff.2 hs⟩, sInter_singleton s⟩

theorem xc_ae_kernel_eq {α : Type*} [MeasurableSpace α] (ζ : Measure ℝ) [SigmaFinite ζ]
    (κ η : Kernel ℝ α) [IsMarkovKernel κ] [IsFiniteKernel η] (C : Set (Set α)) (hCc : C.Countable)
    (hCp : IsPiSystem C) (hCg : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hCu : univ ∈ C) (hCm : ∀ s ∈ C, MeasurableSet s)
    (h : ∀ A ∈ C, ∀ D : Set ℝ, MeasurableSet D → ∫⁻ c in D, κ c A ∂ζ = ∫⁻ c in D, η c A ∂ζ) :
    ∀ᵐ c ∂ζ, κ c = η c := by
  have h1 : ∀ᵐ c ∂ζ, ∀ A ∈ C, κ c A = η c A := by
    refine (ae_ball_iff hCc).2 fun A hA => ?_
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe (hCm A hA))
      (η.measurable_coe (hCm A hA)) fun D hD _ => h A hA D hD
  filter_upwards [h1] with c hc
  exact ext_of_generate_finite C hCg hCp hc (hc univ hCu)

/-! ### Conditional laws in fibres and along a coarser variable -/

theorem xc_given_rect {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    (hF : Measurable F) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ a in A, K a B ∂P.map F := by
  have hK : AEMeasurable (fun a => K a B) ((P.restrict (F ⁻¹' A)).map F) := by
    rw [← Measure.restrict_map hF hA]
    exact ((Measure.measurable_coe hB).comp_aemeasurable h.2.2.1).restrict
  rw [h.2.2.2.2 A B hA hB, Measure.restrict_map hF hA, lintegral_map' hK hF.aemeasurable]

theorem xc_given_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y} (h : Given P F G K)
    (hK : ∀ᵐ a ∂P.map F, K' a = K a) : Given P F G K' := by
  refine ⟨h.1, h.2.1, h.2.2.1.congr (Filter.EventuallyEq.symm hK), ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1, hK] with a h1 h2
    rw [h2]; exact h1
  · rw [h.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h.1 hK] with ω hω
    rw [hω]

theorem xc_given_fibre {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] [Nonempty β]
    (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Ω) [IsMarkovKernel L] {F : Ω → α} {G : Ω → β}
    (hF : Measurable F) (hG : Measurable G) {φ : α → ℝ} (hφ : Measurable φ)
    (hfib : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, φ (F x) = c)
    {K : α → Measure β} (h : Given (ζ.bind L) F G K) :
    ∃ K' : Kernel α β, IsMarkovKernel K' ∧ (∀ᵐ a ∂(ζ.bind L).map F, K' a = K a) ∧
      ∀ᵐ c ∂ζ, Given (L c) F G K' := by
  set b0 : β := Classical.arbitrary β
  set K1 := h.2.2.1.mk K with hK1
  have hK1m : Measurable K1 := h.2.2.1.measurable_mk
  set K2 : α → Measure β := fun a => if K1 a univ = 1 then K1 a else Measure.dirac b0 with hK2
  have hK2m : Measurable K2 := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK1m) measurable_const)
    hK1m measurable_const
  let K' : Kernel α β := ⟨K2, hK2m⟩
  have hM : IsMarkovKernel K' := by
    refine ⟨fun a => ⟨?_⟩⟩
    show K2 a univ = 1
    simp only [hK2]
    split
    · assumption
    · exact measure_univ
  have hae : ∀ᵐ a ∂(ζ.bind L).map F, K' a = K a := by
    filter_upwards [h.2.2.1.ae_eq_mk, h.2.2.2.1] with a h1 h2
    have e : K1 a = K a := h1.symm
    show K2 a = K a
    simp only [hK2, e, h2.measure_univ, if_true]
  have hg : Given (ζ.bind L) F G K' := xc_given_congr h hae
  refine ⟨K', hM, hae, ?_⟩
  obtain ⟨Cα, hac, hap, hag, hau, ham⟩ := xc_countable_pi α
  obtain ⟨Cβ, hbc, hbp, hbg, hbu, hbm⟩ := xc_countable_pi β
  have hFG : Measurable (fun x => (F x, G x)) := hF.prodMk hG
  set κ : Kernel ℝ (α × β) := L.map (fun x => (F x, G x)) with hκ
  set η : Kernel ℝ (α × β) := (L.map F) ⊗ₖ (Kernel.prodMkLeft ℝ K') with hη
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map L hFG
  have : IsMarkovKernel (L.map F) := Kernel.IsMarkovKernel.map L hF
  have key : ∀ᵐ c ∂ζ, κ c = η c := by
    refine xc_ae_kernel_eq ζ κ η (image2 (· ×ˢ ·) Cα Cβ) (hac.image2 hbc _) (hap.prod hbp) ?_
      ⟨univ, hau, univ, hbu, univ_prod_univ⟩ ?_ ?_
    · exact (generateFrom_eq_prod hag.symm hbg.symm ⟨fun _ => univ, fun _ => hau, iUnion_const _⟩
        ⟨fun _ => univ, fun _ => hbu, iUnion_const _⟩).symm
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (ham A hA).prod (hbm B hB)
    · rintro _ ⟨A, hA, B, hB, rfl⟩ D hD
      have hA' := ham A hA
      have hB' := hbm B hB
      have hS : MeasurableSet (F ⁻¹' A ∩ G ⁻¹' B) := (hF hA').inter (hG hB')
      have hKm : Measurable (fun x => K' (F x) B) := (K'.measurable_coe hB').comp hF
      have l1 : ∫⁻ c in D, κ c (A ×ˢ B) ∂ζ = (ζ.bind L) ((φ ∘ F) ⁻¹' D ∩ (F ⁻¹' A ∩ G ⁻¹' B)) := by
        rw [xc_bind_fibre_set ζ L (c0 := φ ∘ F) hfib (hφ.comp hF) hS hD]
        refine lintegral_congr fun c => ?_
        rw [hκ, Kernel.map_apply' _ hFG _ (hA'.prod hB')]
        rfl
      have e2 : (φ ∘ F) ⁻¹' D ∩ (F ⁻¹' A ∩ G ⁻¹' B)
          = {ω | F ω ∈ A ∩ φ ⁻¹' D ∧ G ω ∈ B} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, Function.comp, mem_setOf_eq]
        tauto
      have e3 : F ⁻¹' (A ∩ φ ⁻¹' D) = (φ ∘ F) ⁻¹' D ∩ F ⁻¹' A := by
        rw [preimage_inter, inter_comm]; rfl
      rw [l1, e2, hg.2.2.2.2 _ _ (hA'.inter (hφ hD)) hB',
        ← lintegral_indicator (hF (hA'.inter (hφ hD))), e3, ← indicator_indicator,
        xc_bind_fibre ζ L (c0 := φ ∘ F) hfib (hφ.comp hF) (hKm.indicator (hF hA')) hD]
      refine lintegral_congr fun c => ?_
      rw [hη, Kernel.compProd_apply_prod hA' hB', lintegral_indicator (hF hA'),
        Kernel.map_apply _ hF, setLIntegral_map hA' (by exact K'.measurable_coe hB') hF]
      rfl
  filter_upwards [key] with c hc
  refine ⟨hF.aemeasurable, hG.aemeasurable, hK2m.aemeasurable,
    ae_of_all _ (fun a => hM.isProbabilityMeasure a), fun A B hA hB => ?_⟩
  have h1 : κ c (A ×ˢ B) = η c (A ×ˢ B) := by rw [hc]
  rw [hκ, hη, Kernel.map_apply' _ hFG _ (hA.prod hB), Kernel.compProd_apply_prod hA hB,
    Kernel.map_apply _ hF, setLIntegral_map hA (by exact K'.measurable_coe hB) hF] at h1
  exact h1

theorem xc_cond_fibre {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] [Nonempty β]
    (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Ω) [IsMarkovKernel L] {F : Ω → α} {G : Ω → β}
    (hF : Measurable F) (hG : Measurable G) {φ : α → ℝ} (hφ : Measurable φ)
    (hfib : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, φ (F x) = c)
    {Q : α → Measure β → Prop} (h : Conditional (ζ.bind L) F G Q) :
    ∀ᵐ c ∂ζ, Conditional (L c) F G Q := by
  obtain ⟨K, hK, hQ⟩ := h
  obtain ⟨K', -, hae, hg⟩ := xc_given_fibre ζ L hF hG hφ hfib hK
  have h2 : ∀ᵐ a ∂(ζ.bind L).map F, Q a (K' a) := by
    filter_upwards [hQ, hae] with a h1 h2
    rw [h2]; exact h1
  filter_upwards [hg, xc_ae_map_fibre ζ L hF h2] with c h1 h3
  exact ⟨K', h1, h3⟩

theorem xc_given_tower {Ω τ α β : Type} [MeasurableSpace Ω] [MeasurableSpace τ]
    [StandardBorelSpace τ] [Nonempty τ] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsFiniteMeasure P] {T : Ω → τ} {G : Ω → β}
    (hT : Measurable T) (hG : Measurable G) {e : τ → α} (he : Measurable e)
    (K : Kernel τ β) [IsMarkovKernel K] (hK : Given P T G K) {P' : τ → Prop}
    (hP' : ∀ᵐ t ∂P.map T, P' t) :
    ∃ K' : Kernel α β, Given P (fun ω => e (T ω)) G K' ∧
      ∀ᵐ a ∂P.map (fun ω => e (T ω)), ∃ σ : Measure τ, IsProbabilityMeasure σ ∧
        K' a = σ.bind K ∧ ∀ᵐ t ∂σ, e t = a ∧ P' t := by
  have hE : Measurable (fun ω => e (T ω)) := he.comp hT
  set E : Ω → α := fun ω => e (T ω) with hEdef
  set κ := condDistrib T E P with hκ
  have hcp : P.map E ⊗ₘ κ = P.map (fun ω => (E ω, T ω)) :=
    compProd_map_condDistrib hE.aemeasurable hT.aemeasurable
  have hET : Measurable (fun ω => (E ω, T ω)) := hE.prodMk hT
  refine ⟨K ∘ₖ κ, ⟨hE.aemeasurable, hG.aemeasurable, (K ∘ₖ κ).measurable.aemeasurable,
    ae_of_all _ (fun a => inferInstance), fun A B hA hB => ?_⟩, ?_⟩
  · have hKB : Measurable (fun t => K t B) := K.measurable_coe hB
    have h1 : P {ω | E ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in T ⁻¹' (e ⁻¹' A), K (T ω) B ∂P :=
      hK.2.2.2.2 (e ⁻¹' A) B (he hA) hB
    have h2 : ∫⁻ ω in E ⁻¹' A, (K ∘ₖ κ) (E ω) B ∂P = ∫⁻ a in A, (K ∘ₖ κ) a B ∂P.map E :=
      (setLIntegral_map hA ((K ∘ₖ κ).measurable_coe hB) hE).symm
    have h3 : ∫⁻ a in A, (K ∘ₖ κ) a B ∂P.map E = ∫⁻ a in A, ∫⁻ t in univ, K t B ∂κ a ∂P.map E := by
      refine lintegral_congr fun a => ?_
      rw [Measure.restrict_univ, Kernel.comp_apply' _ _ _ hB]
    have h4 : ∫⁻ z in A ×ˢ univ, K z.2 B ∂(P.map E ⊗ₘ κ)
        = ∫⁻ a in A, ∫⁻ t in univ, K t B ∂κ a ∂P.map E :=
      Measure.setLIntegral_compProd (hKB.comp measurable_snd) hA MeasurableSet.univ
    have h5 : ∫⁻ z in A ×ˢ univ, K z.2 B ∂(P.map E ⊗ₘ κ)
        = ∫⁻ ω in (fun ω => (E ω, T ω)) ⁻¹' (A ×ˢ univ), K (T ω) B ∂P := by
      rw [hcp]
      exact setLIntegral_map (hA.prod MeasurableSet.univ) (hKB.comp measurable_snd) hET
    have h6 : (fun ω => (E ω, T ω)) ⁻¹' (A ×ˢ univ) = T ⁻¹' (e ⁻¹' A) := by
      ext ω; simp [hEdef]
    rw [h1, h2, h3, ← h4, h5, h6]
  · obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP')
    have hD : MeasurableSet {z : α × τ | e z.2 = z.1} :=
      measurableSet_eq_fun (he.comp measurable_snd) measurable_fst
    have hbad : MeasurableSet ({z : α × τ | e z.2 = z.1}ᶜ ∪ univ ×ˢ N) :=
      hD.compl.union (MeasurableSet.univ.prod hNm)
    have h0 : (P.map E ⊗ₘ κ) ({z : α × τ | e z.2 = z.1}ᶜ ∪ univ ×ˢ N) = 0 := by
      rw [hcp, Measure.map_apply hET hbad]
      refine measure_mono_null (t := T ⁻¹' N) (fun ω hω => ?_) ?_
      · rcases hω with h | h
        · exact absurd rfl h
        · exact h.2
      · rw [← Measure.map_apply hT hNm]; exact hN0
    have h1 : ∀ᵐ z ∂(P.map E ⊗ₘ κ), e z.2 = z.1 ∧ z.2 ∉ N := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      refine ⟨not_not.1 fun h => hz (Or.inl h), fun h => hz (Or.inr ⟨trivial, h⟩)⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
    refine ⟨κ a, inferInstance, Kernel.comp_apply _ _ _, ?_⟩
    filter_upwards [ha] with t ht
    exact ⟨ht.1, not_not.1 fun h => ht.2 (hN h)⟩

theorem xc_bind_map_const {τ β γ : Type} [MeasurableSpace τ] [MeasurableSpace β]
    [MeasurableSpace γ] (σ : Measure τ) [IsProbabilityMeasure σ] (K : Kernel τ β) {f : β → γ}
    (hf : Measurable f) {m : Measure γ} (h : ∀ᵐ t ∂σ, (K t).map f = m) : (σ.bind K).map f = m := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hf hS, Measure.bind_apply (hf hS) K.measurable.aemeasurable,
    lintegral_congr_ae (g := fun _ => m S), lintegral_const, measure_univ, mul_one]
  filter_upwards [h] with t ht
  rw [← ht, Measure.map_apply hf hS]

/-! ### Fibres along a measurable limit -/

end IGBlueprint.Root80_5

end

end

end

end

end

end
