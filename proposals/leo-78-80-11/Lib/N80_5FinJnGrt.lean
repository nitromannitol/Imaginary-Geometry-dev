import IGBlueprint.Lib.N80_5FinJnExc1
import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.Lib.N80_5FinJnStb
import IGBlueprint.Lib.N80_5FinJnExc3
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N80_5FinJnExc4
import IGBlueprint.Lib.N80_5FinLvl
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1FinPart
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.SphereTopology
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N21_3CoherentLocal
import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N4_7Inv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.Floor
import SupercriticalConformalCovariance.GM24.Bridge
import SupercriticalConformalCovariance.ZBConformal.GFFLaw
import QuantumZipper.Proofs.GFF.K3.GreenLower3

/-! # Node 80.5: `LevelReading` and `LevelGrowth` from their pieces

Taken over from the other group, `80.5/Root80_5Growth.lean`; names and statements unchanged. Declarations which other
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

noncomputable section

section Reading

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric

open QuantumZipper

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

theorem dualNormSq_exhaust {V : Set ℂ} (Vn : ℕ → Set ℂ) (hVn : ∀ n, IsOpen (Vn n))
    (hsub : ∀ n, Vn n ⊆ V) (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ Vn n)
    (μ : Measure ℂ) :
    Tendsto (fun n => dualNormSq (Vn n) (zeroSpace (Vn n)) μ) atTop
      (𝓝 (dualNormSq V (zeroSpace V) μ)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold dualNormSq at ha
    obtain ⟨f, hf⟩ := lt_iSup_iff.1 ha
    obtain ⟨hfm, hf⟩ := lt_iSup_iff.1 hf
    obtain ⟨hfZ, hE⟩ := hfm
    filter_upwards [hex _ hfZ.2.1 hfZ.2.2] with n hn
    have h1 : dirichletEnergyOn (Vn n) f = dirichletEnergyOn V f := by
      rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hn,
        QuantumZipper.K3.energy_eq_of_tsupport_subset hfZ.2.2]
    have hmem : f ∈ {f ∈ zeroSpace (Vn n) | 0 < dirichletEnergyOn (Vn n) f} :=
      ⟨⟨hfZ.1, hfZ.2.1, hn⟩, h1.symm ▸ hE⟩
    unfold dualNormSq
    refine hf.trans_le ?_
    rw [← h1]
    exact le_iSup₂ (α := ℝ≥0∞)
      (f := fun g (_ : g ∈ {g ∈ zeroSpace (Vn n) | 0 < dirichletEnergyOn (Vn n) g}) =>
        ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (Vn n) g)) f hmem
  · exact Eventually.of_forall fun n =>
      (QuantumZipper.K3.dualNormSq_zeroSpace_mono (hVn n) (hsub n)).trans_lt ha

theorem greenCov_exhaust {U : Window} (hU : ZBAdmissible U) (φ : Test U) {V : Set ℂ}
    (hVU : V ⊆ points U) (Vn : ℕ → Set ℂ) (hVn : ∀ n, IsOpen (Vn n))
    (hsub : ∀ n, Vn n ⊆ V) (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ Vn n)
    (hVo : IsOpen V) :
    Tendsto (fun n => greenCov (Vn n) φ φ) atTop (𝓝 (greenCov V φ φ)) := by
  obtain ⟨hAp, hAn⟩ := hU φ
  have hadd : ∀ μ ν : Measure ℂ, IsAdmissibleDual U (zeroSpace U) μ →
      IsAdmissibleDual U (zeroSpace U) ν → dualNormSq V (zeroSpace V) (μ + ν) ≠ ⊤ :=
    fun μ ν hμ hν => ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt
      (QuantumZipper.K3.IsAdmissibleDual.add (QuantumZipper.K3.isDNSpace_zeroSpace _) hμ hν).2.2).ne
  obtain ⟨hfp, -, hdp⟩ := id hAp
  obtain ⟨hfn, -, hdn⟩ := id hAn
  have := hfp
  have := hfn
  have hp : dualNormSq V (zeroSpace V) (testMeasPos φ) ≠ ⊤ :=
    ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt hdp).ne
  have hn : dualNormSq V (zeroSpace V) (testMeasNeg φ) ≠ ⊤ :=
    ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt hdn).ne
  have hT : ∀ μ : Measure ℂ, dualNormSq V (zeroSpace V) μ ≠ ⊤ →
      Tendsto (fun n => (dualNormSq (Vn n) (zeroSpace (Vn n)) μ).toReal) atTop
        (𝓝 (dualNormSq V (zeroSpace V) μ).toReal) := fun μ hμ =>
    (ENNReal.tendsto_toReal hμ).comp (dualNormSq_exhaust Vn hVn hsub hex μ)
  have hC : ∀ μ ν : Measure ℂ, IsAdmissibleDual U (zeroSpace U) μ →
      IsAdmissibleDual U (zeroSpace U) ν →
      dualNormSq V (zeroSpace V) μ ≠ ⊤ → dualNormSq V (zeroSpace V) ν ≠ ⊤ →
      Tendsto (fun n => dualCov (Vn n) (zeroSpace (Vn n)) μ ν) atTop
        (𝓝 (dualCov V (zeroSpace V) μ ν)) := by
    intro μ ν hμa hνa hμ hν
    unfold dualCov
    exact (((hT _ (hadd μ ν hμa hνa)).sub (hT μ hμ)).sub (hT ν hν)).div_const 2
  show Tendsto (fun n => zeroGFFTestCov (Vn n) φ φ) atTop (𝓝 (zeroGFFTestCov V φ φ))
  unfold zeroGFFTestCov
  exact (((hC _ _ hAp hAp hp hp).sub (hC _ _ hAp hAn hp hn)).sub (hC _ _ hAn hAp hn hp)).add
    (hC _ _ hAn hAn hn hn)

/-! ## The exteriors of a ray exhaust the exterior at the limit time -/

theorem isClosed_pt_trace {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    IsClosed (pt '' e.trace t) := by
  have hη := IGBlueprint.Lib.N24_5.continuous_η_of_generated hg
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg t).1
  have hc : IsCompact (e.trace t) := by
    refine isCompact_of_finite_subcover fun {ι} V hVo hcov => ?_
    obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert 0 _))
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually ((hVo i0).mem_nhds hi0))
    have hK : IsCompact (e.η '' Icc a t) := isCompact_Icc.image hη
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hVo
      (fun z hz => hcov (mem_insert_of_mem _ (image_mono Icc_subset_Iic_self hz)))
    refine ⟨insert i0 F, ?_⟩
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
    · by_cases hua : u ≤ a
      · exact mem_biUnion (Finset.mem_insert_self _ _) (ha u hua)
      · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (hF ⟨u, ⟨(not_le.1 hua).le, hu⟩, rfl⟩)
        exact mem_biUnion (Finset.mem_insert_of_mem hi) hz
  exact (hc.image OnePoint.continuous_coe).isClosed

theorem pole_notMem_pt (A : Set ℂ) : pole ∈ (pt '' A)ᶜ := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem domain_exhaust {e : PlaneRay} (hg : e.generated) {t : ℝ} {u : ℕ → ℝ} (htu : ∀ n, t ≤ u n)
    (hu : Tendsto u atTop (𝓝 t)) {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ e.exterior t) :
    ∀ᶠ n in atTop, C ⊆ e.exterior (u n) := by
  haveI : LocallyConnectedSpace Sph := inferInstance
  have hη := IGBlueprint.Lib.N24_5.continuous_η_of_generated hg
  -- points with a neighbourhood which lies in the domains from some time on
  set D : Set Sph := {y | ∃ B : Set Sph, IsOpen B ∧ y ∈ B ∧ ∀ᶠ n in atTop, B ⊆ e.domain (u n)}
    with hD
  have hDo : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨B, hBo, hyB, hB⟩ => ?_
    exact mem_of_superset (hBo.mem_nhds hyB) fun z hz => ⟨B, hBo, hz, hB⟩
  -- a connected neighbourhood which avoids the trace from some time on
  have hnbhd : ∀ y ∈ (pt '' e.trace t)ᶜ, ∃ B : Set Sph, IsOpen B ∧ y ∈ B ∧ IsPreconnected B ∧
      ∀ᶠ n in atTop, B ⊆ (pt '' e.trace (u n))ᶜ := by
    intro y hy
    have hyt : y ≠ pt (e.η t) := fun h =>
      hy ⟨e.η t, mem_insert_of_mem _ ⟨t, mem_Iic.2 le_rfl, rfl⟩, h.symm⟩
    obtain ⟨N1, N2, hN1, hN2, hy1, h2, hdis⟩ := t2_separation hyt
    set N : Set Sph := N1 ∩ (pt '' e.trace t)ᶜ with hN
    have hNo : IsOpen N := hN1.inter (isClosed_pt_trace hg t).isOpen_compl
    have hyN : y ∈ N := ⟨hy1, hy⟩
    refine ⟨connectedComponentIn N y, hNo.connectedComponentIn, mem_connectedComponentIn hyN,
      isPreconnected_connectedComponentIn, ?_⟩
    have hc : Continuous fun s => pt (e.η s) := OnePoint.continuous_coe.comp hη
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.tendsto t (hN2.mem_nhds h2))
    filter_upwards [hu.eventually (gt_mem_nhds (show t < t + δ by linarith))] with n hn
    refine (connectedComponentIn_subset N y).trans ?_
    rintro w ⟨hw1, hwt⟩ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact hwt ⟨0, mem_insert 0 _, rfl⟩
    · by_cases hst : s ≤ t
      · exact hwt ⟨e.η s, mem_insert_of_mem _ ⟨s, hst, rfl⟩, rfl⟩
      · have h3 : s ∈ ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h4 : s ≤ u n := hs
          constructor <;> linarith [not_le.1 hst]
        exact hdis.le_bot ⟨hw1, hball h3⟩
  have hsubD : e.domain t ⊆ D := by
    have hpre : IsPreconnected (e.domain t) := isPreconnected_connectedComponentIn
    refine hpre.subset_of_closure_inter_subset hDo ?_ ?_
    · refine ⟨pole, mem_connectedComponentIn (pole_notMem_pt _), ?_⟩
      obtain ⟨B, hBo, hyB, hBc, hB⟩ := hnbhd pole (pole_notMem_pt _)
      exact ⟨B, hBo, hyB, hB.mono fun n hn =>
        hBc.subset_connectedComponentIn hyB hn⟩
    · rintro y ⟨hycl, hyt⟩
      obtain ⟨B, hBo, hyB, hBc, hB⟩ := hnbhd y (connectedComponentIn_subset _ _ hyt)
      obtain ⟨w, hwB, B', -, hwB', hB'⟩ := mem_closure_iff.1 hycl B hBo hyB
      refine ⟨B, hBo, hyB, ?_⟩
      filter_upwards [hB, hB'] with n hn hn'
      have h1 : B ⊆ connectedComponentIn (pt '' e.trace (u n))ᶜ w :=
        hBc.subset_connectedComponentIn hwB hn
      show B ⊆ connectedComponentIn (pt '' e.trace (u n))ᶜ pole
      rwa [connectedComponentIn_eq (hn' hwB')]
  have hcov : ∀ z ∈ C, ∃ B : Set Sph, IsOpen B ∧ pt z ∈ B ∧ ∀ᶠ n in atTop, B ⊆ e.domain (u n) :=
    fun z hz => hsubD (hCt hz)
  choose! B hBo hzB hB using hcov
  obtain ⟨F, hFC, hF⟩ := hC.elim_nhds_subcover (fun z => pt ⁻¹' B z)
    (fun z hz => ((hBo z hz).preimage OnePoint.continuous_coe).mem_nhds (hzB z hz))
  filter_upwards [(eventually_all_finset F).2 fun z hz => hB z (hFC z hz)] with n hn
  intro w hw
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hF hw)
  exact hn z hz hwz

theorem outer_admissible {I : AnnularCut} (hI : I.marked) :
    ZBAdmissible (win (pt ⁻¹' I.outer.region)) := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hpole, hc, -, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have hsub : points (win (pt ⁻¹' I.outer.region)) ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.outer.region := interior_subset (s := pt ⁻¹' I.outer.region) hz
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points (win (pt ⁻¹' I.outer.region))) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points (win (pt ⁻¹' I.outer.region))) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points (win (pt ⁻¹' I.outer.region))) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-! ## Cuts which approach a stop -/

/-- The windows of approaching cuts exhaust the exterior, and the covariances tend to the covariance
off the stopped trace. -/
theorem cov_limit (M : OuterObservation) (e0 : PlaneRay) (t : ℝ) (J : ℕ → AnnularCut)
    (hJ : Approaches M e0 t J) (φ : Test (win (pt ⁻¹' M.region)))
    (hφ : tsupport φ ⊆ e0.exterior t) :
    (∀ᶠ n in atTop, tsupport φ ⊆ points (J n).window) ∧
      Tendsto (fun n => levelCov φ (J n)) atTop
        (𝓝 (greenCov (points (win (pt ⁻¹' M.region)) \ e0.trace t) φ φ)) := by
  obtain ⟨e, hg, hag, hn, hu⟩ := hJ
  have htr : e.trace t = e0.trace t := by
    unfold PlaneRay.trace
    exact congrArg (insert 0) (image_congr fun s hs => hag s (mem_Iic.1 hs))
  have hext : e.exterior t = e0.exterior t := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hdata : ∀ n, (J n).region = M.region ∩ e.domain (J n).time ∧ IsOpen M.region := by
    intro n
    obtain ⟨-, -, -, -, hreg, ho, -⟩ := IGBlueprint.QLines.cut_data (hn n).1 hg (hn n).2.2.1
    rw [(hn n).2.1] at hreg ho
    exact ⟨hreg, ho⟩
  have hMo : IsOpen (pt ⁻¹' M.region) := (hdata 0).2.preimage OnePoint.continuous_coe
  have hUp : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hMo.interior_eq
  have hEo : ∀ s, IsOpen (e.exterior s) := fun s =>
    (IGBlueprint.Lib.N24_5Ray.atTip_of_generated hg s).1.1.1.2.1.1.preimage OnePoint.continuous_coe
  set V : Set ℂ := pt ⁻¹' M.region ∩ e.exterior t with hV
  have hVn : ∀ n, points (J n).window = pt ⁻¹' M.region ∩ e.exterior (J n).time := by
    intro n
    have h1 : pt ⁻¹' (J n).region = pt ⁻¹' M.region ∩ e.exterior (J n).time := by
      rw [(hdata n).1]; rfl
    show interior (pt ⁻¹' (J n).region) = _
    rw [h1]
    exact (hMo.inter (hEo _)).interior_eq
  have hmono : ∀ n, e.exterior (J n).time ⊆ e.exterior t := by
    intro n
    have h1 : e.trace t ⊆ e.trace (J n).time :=
      insert_subset_insert (image_mono (Iic_subset_Iic.2 (hn n).2.2.2))
    exact preimage_mono (connectedComponentIn_mono pole
      (compl_subset_compl.2 (image_mono h1)))
  have hsub : ∀ n, points (J n).window ⊆ V := fun n => by
    rw [hVn n]; exact inter_subset_inter_right _ (hmono n)
  have hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ points (J n).window := by
    intro C hC hCV
    filter_upwards [domain_exhaust hg (fun n => (hn n).2.2.2) hu hC
      (hCV.trans inter_subset_right)] with n h
    rw [hVn n]
    exact subset_inter (hCV.trans inter_subset_left) h
  have hφU : tsupport φ ⊆ pt ⁻¹' M.region := φ.tsupport_subset.trans (subset_of_eq hUp)
  have hφV : tsupport φ ⊆ V := subset_inter hφU (hφ.trans (subset_of_eq hext.symm))
  have hcpt : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine ⟨hex _ hcpt hφV, ?_⟩
  have hVU : V ⊆ points (win (pt ⁻¹' M.region)) := by rw [hUp]; exact inter_subset_left
  have hadm : ZBAdmissible (win (pt ⁻¹' M.region)) := by
    have h := outer_admissible (hn 0).1
    rwa [(hn 0).2.1] at h
  have h1 := greenCov_exhaust hadm φ hVU (fun n => points (J n).window)
    (fun n => (J n).window.isOpen) hsub hex (hMo.inter (hEo t))
  have h2 : greenCov (points (win (pt ⁻¹' M.region)) \ e0.trace t) φ φ = greenCov V φ φ := by
    rw [hUp, ← htr]
    refine IGBlueprint.Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general (C := V) (hMo.inter (hEo t))
      ?_ ?_ ?_
    · rintro z ⟨hz1, hz2⟩
      refine ⟨hz1, fun h => ?_⟩
      exact connectedComponentIn_subset _ _ hz2 ⟨z, h, rfl⟩
    · have hcl : IsClosed (pt '' e.trace t) := isClosed_pt_trace hg t
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨⟨hzM, hzt⟩, hzV⟩ := hz
      have hzc : pt z ∈ (pt '' e.trace t)ᶜ := by
        rintro ⟨w, hw, h⟩
        exact hzt (OnePoint.coe_injective h ▸ hw)
      have hopen : IsOpen (pt ⁻¹' (pt '' e.trace t)ᶜ) :=
        hcl.isOpen_compl.preimage OnePoint.continuous_coe
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hMo.inter hopen) z ⟨hzM, hzc⟩
      refine mem_of_superset (ball_mem_nhds z hr) fun w hw => ?_
      refine ⟨⟨(hball hw).1, fun h => (hball hw).2 ⟨w, h, rfl⟩⟩, fun hwV => hzV ⟨hzM, ?_⟩⟩
      have hB : IsPreconnected (pt '' ball z r) :=
        (convex_ball z r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have h3 : pt '' ball z r ⊆ connectedComponentIn (pt '' e.trace t)ᶜ (pt w) :=
        hB.subset_connectedComponentIn (mem_image_of_mem _ hw)
          (image_subset_iff.2 fun y hy => (hball hy).2)
      rw [← connectedComponentIn_eq hwV.2] at h3
      exact h3 (mem_image_of_mem _ (mem_ball_self hr))
    · intro z hz
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hφV h)
  rw [h2]
  exact h1

/-! ## The pieces and the assembly -/

/-- The exit time of a ray which tends to the origin is at most any time at which it is outside. -/
theorem exitTime_le {V : Window} (hV : (0 : ℂ) ∈ points V) {a b : PlaneRay}
    (ha : Tendsto a.η atBot (𝓝 0)) (hab : ∀ s ≤ a.exitTime V, a.η s = b.η s) {s : ℝ}
    (hs : b.η s ∉ points V) : a.exitTime V ≤ s := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 (ha.eventually (V.isOpen.mem_nhds hV))
  have hbdd : BddBelow {s | a.η s ∉ points V} :=
    ⟨r, fun w hw => le_of_not_gt fun h => hw (hr w h.le)⟩
  by_contra h
  have h' := (not_le.1 h).le
  exact h (csInf_le hbdd (show a.η s ∉ points V by rw [hab s h']; exact hs))

theorem levelReading_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hS : LevelStubs p T) (hA : LevelApproach p T) (hG : GroundedReading p T)
    (hM : MeanLimit p T) : LevelReading p T := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT
  filter_upwards [hS M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hA M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hG M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hM M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT] with c hSc hAc hGc hMc
  intro hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hS1 := hSc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hA1 := hAc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hG1 := hGc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hM1 := hMc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  intro J Kτ K hK
  obtain ⟨idx, hidx, happ⟩ := hA1 K hK
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := hG1
  refine ⟨N, hN1, hN2, hN3, hN4, fun φ => ⟨idx, hidx, ?_⟩⟩
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V :=
    ae_of_ae_map (ha.prodMk hH.aemeasurable) hτ.2
  filter_upwards [hS1 K hK, happ, hM1 K hK N hN1 φ, hax, hτle] with x hSx hax' hMx hx hτx hsupp
  have hcan : Tendsto (a x).η atBot (𝓝 0) := (hx.2.1.1).1
  obtain ⟨sx, hsx, hout⟩ := hx.2.2.2
  have hexit : (a x).exitTime V ≤ sx := exitTime_le hV.1 hcan hx.2.2.1 hout
  have hApp : Approaches M (a x) (τ (a x)) (fun n => K (idx n x) x) := by
    obtain ⟨e, hg, hag, hst⟩ := hSx.2 (idx 0 x)
    refine ⟨e, hg, fun t ht => ?_, fun n => ?_, hax'.2.2⟩
    · rw [hag t (ht.trans (hτx.trans (hexit.trans hsx))), hx.2.2.1 t (ht.trans hτx)]
    · exact ⟨(hSx.1 _).1, (hSx.1 _).2.1, hst _ (hax'.1 n), hax'.2.1 n⟩
  have hcov := cov_limit M (a x) (τ (a x)) _ hApp φ hsupp
  exact ⟨hcov.1, hMx (fun n => idx n x) hApp hsupp, hcov.2⟩

end IGBlueprint.Root80_5

end Reading

noncomputable section

section Growth

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric

open QuantumZipper

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-- A property of the histories which holds on almost every fibre holds almost surely, when its set is
null measurable. -/
theorem ae_of_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X}
    {ν : Measure Y} {κ : Y → Measure X} (hmix : ∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂ν)
    {Q : X → Prop} (hQ : NullMeasurableSet {x | ¬ Q x} P) (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, Q x) :
    ∀ᵐ x ∂P, Q x := by
  obtain ⟨B, hBsub, hBm, hB⟩ := hQ.exists_measurable_subset_ae_eq
  have h0 : P B = 0 := by
    rw [hmix B hBm]
    refine (lintegral_congr_ae (g := fun _ => 0) (h.mono fun y hy => ?_)).trans (by simp)
    exact measure_mono_null hBsub (ae_iff.1 hy)
  rw [ae_iff, ← measure_congr hB]
  exact h0

theorem ae_map_standard {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : ∀ᵐ x ∂μ, P (g x) := by
    filter_upwards [h, hf.ae_eq_mk] with x hx e
    rwa [hg, ← e]
  set s := (toMeasurable μ {x | ¬ P (g x)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hs0 : μ sᶜ = 0 := by
    rw [hs, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h'
  have hsub : ∀ y ∈ g '' s, P y := by
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hnull : NullMeasurableSet (g '' s) (μ.map g) := by
    obtain ⟨tα, hbα, hpα⟩ := StandardBorelSpace.polish (α := α)
    obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
    letI := tα
    letI := tβ
    exact InteractingSLE.analyticSet_nullMeasurableSet (hsm.analyticSet_image hgm) _
  have h0 : μ.map g (g '' s)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hnull.compl]
    exact measure_mono_null (fun x (hx : g x ∉ g '' s) hxs => hx ⟨x, hxs, rfl⟩) hs0
  rw [Measure.map_congr hf.ae_eq_mk, ← hg]
  refine ae_iff.2 (measure_mono_null (fun y (hy : ¬ P y) hmem => hy (hsub y hmem)) h0)

/-- A property which holds almost surely under a mixture holds almost surely in almost every part. -/
theorem ae_ae_of_bind {X : Type*} [MeasurableSpace X] {ζ : Measure ℝ} (L : Kernel ℝ X)
    {R : Measure X} (hR : R = Measure.bind ζ L) {Q : X → Prop} (h : ∀ᵐ x ∂ R, Q x) :
    ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Q x := by
  set N := toMeasurable R {x | ¬ Q x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : R N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  rw [hR, Measure.bind_apply hNm L.measurable.aemeasurable,
    lintegral_eq_zero_iff (L.measurable_coe hNm)] at h0
  filter_upwards [h0] with c hc
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) hc)

/-- A cut with a longer stub and the same outer lines has a smaller window. -/
theorem window_le_of_stub {I J : AnnularCut} (ho : J.outer = I.outer)
    (hs : I.stub.StrictPrefix J.stub) : J.window ≤ I.window := by
  have htr : I.stub.trace ⊆ J.stub.trace := by
    obtain ⟨⟨t, ht, h⟩, -⟩ := hs
    rw [← h, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hfill : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono pole (compl_subset_compl.2 htr))
  have hreg : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]
    exact diff_subset_diff_right hfill
  exact interior_mono (preimage_mono hreg)

/-- For a random marked cut, whether a given finite union of discs lies in its window is, almost
surely, a Borel condition on the cut. -/
theorem blocks_borel (p : PairParameters) (hW : CutMeasurable p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → AnnularCut) (hK : Measurable K)
    (hm : ∀ᵐ x ∂P, (K x).marked) :
    ∃ A : List Disc → Set AnnularCut, (∀ l, MeasurableSet (A l)) ∧
      ∀ᵐ x ∂P, ∀ l, (K x ∈ A l ↔
        (block l : Set ℂ) ⊆ points (K x).window) := by
  set U : Window := win univ with hU
  have hUp : points U = univ := interior_univ
  have htest : ∀ (l : List Disc) (m : ℕ), ∃ φ : Test U,
      (block l : Set ℂ) ⊆ tsupport φ ∧
      tsupport φ ⊆ cthickening (1 / (m + 1 : ℝ)) (block l : Set ℂ) := by
    intro l m
    set B : Set ℂ := (block l : Set ℂ) with hB
    have hBc : IsCompact B := (block l).isCompact
    have hδ : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    obtain ⟨f, hf, hfc, -⟩ := (isOpen_thickening (δ := 1 / (m + 1 : ℝ)) (E := B)).exists_contDiff_support_eq
      (n := (⊤ : ℕ∞))
    have hts : tsupport f = closure (thickening (1 / (m + 1 : ℝ)) B) := by
      unfold tsupport; rw [hf]
    have hsub : tsupport f ⊆ cthickening (1 / (m + 1 : ℝ)) B :=
      hts ▸ closure_thickening_subset_cthickening _ _
    have hcs : HasCompactSupport f :=
      hBc.cthickening.of_isClosed_subset (isClosed_tsupport f) hsub
    refine ⟨⟨f, hfc, hcs, by rw [show (U : Set ℂ) = univ from hUp]; exact subset_univ _⟩, ?_, hsub⟩
    show B ⊆ tsupport f
    rw [hts]
    exact (self_subset_thickening hδ B).trans subset_closure
  choose φ hφ1 hφ2 using htest
  have h := fun (j : List Disc × ℕ) =>
    hW 0 U (φ j.1 j.2) Ω P K hK hm
  choose C Z Ψ hC hZ hΨ hKZ hiff using h
  refine ⟨fun l => ⋃ m, C (l, m), fun l => MeasurableSet.iUnion fun m => hC (l, m), ?_⟩
  filter_upwards [hm, ae_all_iff.2 hKZ] with x hx hxZ l
  rw [mem_iUnion]
  constructor
  · rintro ⟨m, hm'⟩
    exact (hφ1 l m).trans ((hiff (l, m) (K x) hx (hxZ (l, m))).1.1 hm')
  · intro hsub
    obtain ⟨δ, hδ, hδs⟩ :=
      (block l).isCompact.exists_cthickening_subset_open
        (K x).window.isOpen hsub
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, (hiff (l, m) (K x) hx (hxZ (l, m))).1.2
      ((hφ2 l m).trans ((cthickening_mono hm'.le _).trans hδs))⟩

theorem levelGrowth_of (p : PairParameters) (hGr : GrowsSome p) (hV : GrowthVersion p)
    (hMN : MarkedNull) (hW : CutMeasurable p) : LevelGrowth p := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace (markedHistory M) :=
    have : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
      LQGMetric.standardBorelSpace_distOn _
    inferInstance
  -- the listed cuts are good under the whole entrance law
  have hgoodR : ∀ᵐ x ∂ R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    have h1 : ∀ n, ∀ᵐ x ∂ R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
        (x.1 n).modulus = s n := by
      intro n
      have hev : Measurable (fun x : markedHistory M => x.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      refine ae_of_ae_map (p := fun I : AnnularCut => I.marked ∧ I.separated ∧ I.outer = M ∧
        I.modulus = s n) hev.aemeasurable ?_
      rw [(hR.1 n).1]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      exact (hsel.2.2.1 n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    filter_upwards [ae_all_iff.2 h1, hR.2.2.1] with x hx hx2
    exact ⟨hx, hx2.2.1⟩
  filter_upwards [hfib, ae_ae_of_bind L hRL hgoodR] with c hc hgood
  intro i
  obtain ⟨hPp, -, hcond, -⟩ := hc
  have := hPp
  set P := L c with hPdef
  set n := i.1.1 with hn
  set q : ℝ := (i.1.2 : ℝ) with hq
  set I : markedHistory M → AnnularCut := fun x => x.1 n with hI
  have hIm : Measurable I := (measurable_pi_apply n).comp measurable_fst
  set U0 : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hU0
  have hIgood : ∀ᵐ x ∂P, (I x).marked ∧ (I x).separated ∧ (I x).outer.matched p ∧
      q ∈ Ioo 0 (I x).modulus := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx.1 n
    refine ⟨h1, h2, ?_, ?_⟩
    · show (x.1 n).outer.matched p
      rw [h3]; exact hMm
    · show q ∈ Ioo 0 (x.1 n).modulus
      rw [h4]; exact i.2
  have hIU0 : ∀ᵐ x ∂P, (I x).window ≤ U0 := by
    filter_upwards [hgood] with x hx
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun n => (x.1 n).region) n).trans hx.2.subset
  -- the joint version of the growth
  have hfm : Measurable fun x : markedHistory M => (I x, q) := hIm.prodMk measurable_const
  obtain ⟨G, hGm, hG⟩ := hV (P.map fun x => (I x, q)) inferInstance
    (ae_map_standard (f := fun x : markedHistory M => (I x, q))
      (P := fun z : AnnularCut × ℝ => z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧
        z.2 ∈ Ioo 0 z.1.modulus) hfm.aemeasurable hIgood)
  set ν : Measure AnnularCut := P.map I with hν
  have hGν : ∀ᵐ J ∂ν, ∀ᵐ h ∂J.gaussian p,
      G ((J, q), code J.window h) = J.unselectedGrowth p q h := by
    have hmap : P.map (fun x => (I x, q)) = ν.map (fun J => (J, q)) := by
      rw [hν, Measure.map_map (show Measurable fun J : AnnularCut => (J, q) from
        measurable_id.prodMk measurable_const) hIm]
      rfl
    rw [hmap] at hG
    exact ae_of_ae_map (show Measurable fun J : AnnularCut => (J, q) from
      measurable_id.prodMk measurable_const).aemeasurable hG
  -- the coded field of the window of the listed cut, as a measurable function of the history
  obtain ⟨A, hA, hAiff⟩ := blocks_borel p hW P I hIm (hIgood.mono fun _ h => h.1)
  set D : markedHistory M → FieldCode := fun x j =>
    if I x ∈ A j.1 then
      (if hj : (block j.1 : Set ℂ) ⊆ U0 then
        x.2 (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) else 0)
    else 0 with hD
  have hDm : Measurable D := by
    refine measurable_pi_iff.2 fun j => Measurable.ite (hIm (hA j.1)) ?_ measurable_const
    by_cases hj : (block j.1 : Set ℂ) ⊆ U0
    · simp only [dif_pos hj]
      exact (LQGMetric.measurable_distOn_apply _).comp measurable_snd
    · simp only [dif_neg hj]
      exact measurable_const
  have hDae : ∀ᵐ x ∂P, D x = code (I x).window
      (restrictField (I x).window x.2) := by
    filter_upwards [hAiff, hIU0] with x hx hle
    funext j
    by_cases hj : (block j.1 : Set ℂ) ⊆ (I x).window
    · have hj0 : (block j.1 : Set ℂ) ⊆ U0 := hj.trans hle
      simp only [hD, code, if_pos ((hx j.1).2 hj), dif_pos hj0, dif_pos hj]
      rw [IGBlueprint.Lib.N4_7.restrictField_apply hle]
      exact congrArg x.2 (DFunLike.ext _ _ fun z => (IGBlueprint.Lib.N4_7.asTest_apply hle
        (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) z).symm)
    · have h1 : I x ∉ A j.1 := fun h => hj ((hx j.1).1 h)
      simp only [hD, code, if_neg h1, dif_neg hj]
  set K : markedHistory M → AnnularCut := fun x => G ((I x, q), D x) with hK
  have hKm : Measurable K := hGm.comp ((hIm.prodMk measurable_const).prodMk hDm)
  -- on the fibres over the listed cut, `K` is the growth
  have heq : ∀ κ : AnnularCut → Measure (markedHistory M), Given P I id κ →
      (∀ᵐ J ∂ν, HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) →
      ∀ᵐ J ∂ν, ∀ᵐ x ∂κ J, K x = J.unselectedGrowth p q (restrictField J.window x.2) := by
    intro κ hGiven hlaw
    obtain ⟨-, hfibre⟩ := fibre_facts P I hIm κ hGiven
    filter_upwards [hfibre _ hDae, hlaw, hGν] with J h1 h2 h3
    have h4 : ∀ᵐ x ∂κ J, G ((J, q), code J.window
        (restrictField J.window x.2)) = J.unselectedGrowth p q (restrictField J.window x.2) := by
      rw [← h2.2] at h3
      exact ae_of_ae_map h2.1 h3
    filter_upwards [h1, h4] with x hx hx4
    obtain ⟨hxD, hxI⟩ := hx
    subst hxI
    show G ((I x, q), D x) = _
    rw [hxD]
    exact hx4
  obtain ⟨κ, hGiven, hlaw⟩ := hcond n
  have hlaw' : ∀ᵐ J ∂ν, HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p) := hlaw
  obtain ⟨hmix, hfibre⟩ := fibre_facts P I hIm κ hGiven
  have hgrown : ∀ᵐ J ∂ν, ∀ᵐ x ∂κ J, I x = J ∧ (K x).marked ∧ (K x).window ≤ J.window := by
    have hJg : ∀ᵐ J ∂ν, J.marked ∧ J.separated ∧ J.outer.matched p ∧ q ∈ Ioo 0 J.modulus :=
      ae_map_standard (f := I)
        (P := fun J : AnnularCut => J.marked ∧ J.separated ∧ J.outer.matched p ∧
          q ∈ Ioo 0 J.modulus) hIm.aemeasurable hIgood
    filter_upwards [hJg, heq κ hGiven hlaw', hlaw', hfibre (fun _ => True) (by simp)]
      with J hJ h1 h2 h3
    have hgr := hGr J hJ.1 hJ.2.1 hJ.2.2.1 q hJ.2.2.2
    have h4 : ∀ᵐ x ∂κ J, J.grownIn p (restrictField J.window x.2) q
        (J.unselectedGrowth p q (restrictField J.window x.2)) := by
      have h5 := hgr.2.1
      rw [← h2.2] at h5
      exact ae_of_ae_map h2.1 h5
    filter_upwards [h1, h3, h4] with x hx hx3 hx4
    obtain ⟨B, -, hcut⟩ := hx4
    rw [hx]
    exact ⟨hx3.2, hcut.2.1, window_le_of_stub hcut.1 hcut.2.2.2.2.1⟩
  have hKmk : ∀ᵐ x ∂P, (K x).marked := by
    have h1 : NullMeasurableSet (K ⁻¹' {J : AnnularCut | J.marked}) P :=
      (hMN (P.map K) inferInstance).preimage ⟨hKm, Measure.AbsolutelyContinuous.rfl⟩
    exact ae_of_fibres hmix h1.compl (hgrown.mono fun J h => h.mono fun x hx => hx.2.1)
  have hKw : ∀ᵐ x ∂P, (K x).window ≤ (I x).window := by
    obtain ⟨A', hA', hA'iff⟩ := blocks_borel p hW P K hKm hKmk
    have hB : ∀ᵐ x ∂P, ∀ l, K x ∈ A' l → I x ∈ A l := by
      have hQm : MeasurableSet {x : markedHistory M | ¬ ∀ l, K x ∈ A' l → I x ∈ A l} := by
        have e : {x : markedHistory M | ¬ ∀ l, K x ∈ A' l → I x ∈ A l} =
            (⋂ l, (K ⁻¹' (A' l))ᶜ ∪ I ⁻¹' (A l))ᶜ := by
          ext x
          simp only [mem_setOf_eq, mem_compl_iff, mem_iInter, mem_union, mem_preimage, imp_iff_not_or]
        rw [e]
        exact (MeasurableSet.iInter fun l => (hKm (hA' l)).compl.union (hIm (hA l))).compl
      refine ae_of_fibres hmix hQm.nullMeasurableSet ?_
      filter_upwards [hgrown, hfibre _ (hA'iff.and hAiff)] with J h1 h2
      filter_upwards [h1, h2] with x hx hx2 l hl
      have h3 : (block l : Set ℂ) ⊆ points (I x).window := by
        rw [hx.1]
        exact ((hx2.1.1 l).1 hl).trans hx.2.2
      exact (hx2.1.2 l).2 h3
    filter_upwards [hB, hAiff, hA'iff] with x h1 h2 h3
    intro z hz
    obtain ⟨l, hl, hlU⟩ := exists_block (K x).window.isOpen
      (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
    exact (show (block l : Set ℂ) ⊆ points (I x).window from (h2 l).1 (h1 l ((h3 l).2 hlU)))
      (hl rfl)
  refine ⟨K, hKm, ?_, heq⟩
  filter_upwards [hIgood, hKmk, hKw] with x h1 h2 h3
  exact ⟨h1.1, hGr _ h1.1 h1.2.1 h1.2.2.1 q h1.2.2.2, h2, h3⟩

end IGBlueprint.Root80_5

end Growth

end

end

end

end

end

end

end
