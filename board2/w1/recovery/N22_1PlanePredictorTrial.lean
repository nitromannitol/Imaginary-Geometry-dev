import IGBlueprint.Lib.N22_1PlaneCollarResidual
import IGBlueprint.Lib.N22_1CollarTransport
import IGBlueprint.Lib.N22_1PlaneAmbientEnergy
import IGBlueprint.Lib.N22_1PlaneCollarRange
import Mathlib.Analysis.InnerProductSpace.Adjoint
import IGBlueprint.Lib.N22_1GroundCutoff
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_2EnergyDistribution

noncomputable section
section

set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
open InteractingSLE.GFF LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- The Gaussian pairing of a plane mean-zero test supported in a proper
common domain agrees with the actual local Dirichlet test pairing. -/
theorem cmIso_inner_localTest (hh : IsWholePlaneGFF h P) {A : Window}
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (φ : TestC0)
    (hφ : tsupport φ.1⊆points A) (v : gradClosure A (zeroSpace A)) :
    ⟪(memLp_pair hh φ).toLp _,cmIso hh A v⟫=⟪testVector (⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩ : Test A),v⟫ := by
  let ψ : Test A := ⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (cmIso hh A).continuous) (continuous_const.inner continuous_id)
  · rw [real_inner_comm _ ((memLp_pair hh φ).toLp _),inner_cmIso_gradLin]
    change ∫ z,φ.1 z*f.1 z=⟪zbRiesz A ψ,gradFeat A f⟫
    rw [inner_zbRiesz_gradFeat hA (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) ψ f.2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by change φ.1 z*f.1 z=f.1 z*φ.1 z;ring

/-- For any Gaussian coordinate orthogonal to the outer side, its
plane collar residual is exactly the same projected supported energy
in a common proper interior. -/
theorem plane_local_residual_transport (hh : IsNormalizedWPGFF h P)
    {V B C A : Window} (hVne : (points V).Nonempty)
    (hV : Disjoint (points V) (sphere (0:ℂ) 1))
    (hBC : Disjoint (points B) (points C))
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (hBA : B≤A)
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hXA : X⊆points A)
    (hX : (nbhdO ε (points V)ᶜ : Set ℂ)⊆X) (hY : Disjoint (points V) Y)
    (α : PlaneTest) (hα : mass α=1) (hαX : tsupport α⊆X)
    (hαV : Disjoint (tsupport α) (points V))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (f : Lp ℝ 2 P) (hf : f∈gaussSpace (pairProc h) (memLp_pair hh.1))
    (q : gradClosure A (zeroSpace A))
    (hpair : ∀ x : gradClosure A (zeroSpace A),⟪f,cmIso hh.1 A x⟫=⟪q,x⟫)
    (hOuter : ∀ v : gradClosure (V⊓C : Window) (zeroSpace (V⊓C : Window)),⟪f,cmIso hh.1 (V⊓C) v⟫=0) :
    let S := collarNull A X ⊓ supportedEnergy A (points B)
    let T := gaussSpace (pairProc h) (memLp_pair hh.1) ⊓ (germSpan hh.1 X)ᗮ
    letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
    T.starProjection f=cmIso hh.1 A (S.starProjection q) := by
  intro S T
  letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
  have hIA : V⊓B≤A := inf_le_right.trans hBA
  have hIB : V⊓B≤B := inf_le_right
  have hαA : tsupport α⊆points A := hαX.trans hXA
  let αA : Test A := ⟨α,α.contDiff,α.hasCompactSupport,hαA⟩
  have hIncl (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      inclEnergy hIA u∈supportedEnergy A (points B) := by
    have hu : inclEnergy hIA u∈supportedEnergy A (points (V⊓B)) := by
      change inclEnergy hIA u∈supportedEnergy A ((V⊓B : Window):Set ℂ)
      rw [supportedEnergy_eq_range hIA]
      exact ⟨u,rfl⟩
    exact Submodule.topologicalClosure_mono (by rintro _ ⟨g,hg,rfl⟩;exact ⟨g,⟨hg.1,hg.2.1,hg.2.2.trans (inter_subset_inter_right _ hIB)⟩,rfl⟩) hu
  have hPin (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      ⟪testVector αA,inclEnergy hIA u⟫=0 := by
    have hS : Disjoint (tsupport αA) (points (V⊓B : Window)) := hαV.mono_right inf_le_left
    apply testVector_inner_supported_zero hAne hA αA hS
    change inclEnergy hIA u∈supportedEnergy A ((V⊓B : Window):Set ℂ)
    rw [supportedEnergy_eq_range hIA]
    exact ⟨u,rfl⟩
  have hLocal (u : gradClosure A (zeroSpace A)) (hu : u∈collarNull A X) :
      cmIso hh.1 A u∈(germSpan hh.1 X)ᗮ := by
    have hle : germSpan hh.1 X≤(ℝ ∙ cmIso hh.1 A u)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.2
        rintro _ ⟨φ,hφ,rfl⟩
        apply (Submodule.mem_orthogonal_singleton_iff_inner_left).2
        rw [cmIso_inner_localTest hh.1 hA hAne φ (hφ.trans hXA)]
        exact (mem_collarNull.1 hu) _ hφ
      · exact Submodule.isClosed_orthogonal _
    exact (Submodule.mem_orthogonal _ _).2 fun z hz=>(Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle hz)
  refine projection_transport (cmIso hh.1 A) S T hpair ?_ ?_
  · intro x hx
    exact ⟨cmIso_mem_gaussSpace hh.1 A x,hLocal x hx.1⟩
  · intro y hy
    obtain ⟨u,v,hyuv,hu,hv⟩ := plane_collar_split hh hVne hV hBC hε hX hY α hα hαX hαV
      hψ hθ hψK hθK hψB hθC hψb hθb hcut hy.1 hy.2
    let x := inclEnergy hIA u
    have hx : x∈S := by
      refine ⟨mem_collarNull.2 ?_,hIncl u⟩
      intro φ hφ
      let fφ : PlaneTest := LQGMetric.MarkovGerm.extC A φ
      let χ := pinZeroTest α hα fφ
      have hχ : tsupport χ.1⊆X := by
        have hφ' : tsupport fφ⊆X := by
          change tsupport (⇑(LQGMetric.MarkovGerm.extC A φ))⊆X
          rw [LQGMetric.MarkovGerm.coe_extC φ]
          exact hφ
        change tsupport (fun z=>fφ z-mass fφ*α z)⊆X
        apply (tsupport_sub (⇑fφ) (fun z=>mass fφ*α z)).trans
        exact union_subset hφ' ((tsupport_smul_subset_right (fun _ : ℂ=>mass fφ) (⇑α)).trans hαX)
      have hZ := (Submodule.mem_orthogonal _ _).1 hu _ (toLp_mem_germSpan hh.1 χ hχ)
      rw [←cmIso_inclEnergy hh.1 hIA u,cmIso_inner_localTest hh.1 hA hAne χ (hχ.trans hXA)] at hZ
      let χA : Test A := ⟨χ.1,χ.1.contDiff,χ.1.hasCompactSupport,hχ.trans hXA⟩
      have he : χA=φ-mass fφ • αA := by
        ext z
        change fφ z-mass fφ*α z=φ z-mass fφ*α z
        rw [show fφ z=φ z from congrFun (LQGMetric.MarkovGerm.coe_extC φ) z]
      change ⟪testVector χA,x⟫=0 at hZ
      -- Pairing against a test is linear by the actual energy distribution.
      change energyDist hAne hA x χA=0 at hZ
      rw [he,map_sub,map_smul,smul_eq_mul] at hZ
      have hp := hPin u
      change energyDist hAne hA x αA=0 at hp
      rw [hp,mul_zero,sub_zero] at hZ
      exact hZ
    refine ⟨x,hx,cmIso hh.1 (V⊓C) v,?_,hOuter v,?_⟩
    · rw [cmIso_inclEnergy hh.1 hIA];exact hyuv
    · intro w
      -- Every supported common inner energy is orthogonal to the outer
      -- component, using the full plane energy inclusion.
      let D := V⊓C
      let A' : Window := A⊓B
      have hAB : points B=points A' := by ext z;exact ⟨fun hz=>⟨hBA hz,hz⟩,fun hz=>hz.2⟩
      have hw := w.2.2
      rw [hAB] at hw
      change w.1∈supportedEnergy A (A':Set ℂ) at hw
      rw [supportedEnergy_eq_range (inf_le_left : A'≤A)] at hw
      obtain ⟨w',hw'⟩ := hw
      change inclEnergy (inf_le_left : A'≤A) w'=w.1 at hw'
      rw [←hw',cmIso_inclEnergy hh.1]
      exact (real_inner_comm _ _).trans (cmIso_disjoint hh.1 (hBC.mono inter_subset_right inter_subset_right) w' v)

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
open SupercriticalConformalCovariance.Markov
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov N30_2MultiplierRiesz

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- The adjoint of a whole-plane subdomain isometry reads the exact local
ambient Riesz vector of a mean-zero test. This avoids any unbounded
homogeneous-energy multiplier on the whole plane. -/
theorem plane_pair_adjoint (hh : IsWholePlaneGFF h P) {V : Window} (hV : ZBAdmissible V)
    (hVne : (points V).Nonempty) (φ : TestC0) :
    (cmIso hh V).toContinuousLinearMap.adjoint ((memLp_pair hh φ).toLp (pairProc h φ))=
      ambientVector V φ.1 := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪cmIso hh V u,(memLp_pair hh φ).toLp _⟫=⟪u,ambientVector V φ.1⟫
  refine (denseRange_gradLin V).induction_on u ?_ (fun f=>?_)
  · exact isClosed_eq ((cmIso hh V).continuous.inner continuous_const) (continuous_id.inner continuous_const)
  · rw [inner_cmIso_gradLin,real_inner_comm]
    change ∫ z,φ.1 z*f.1 z=⟪ambientRiesz V φ.1,gradFeat V f⟫
    rw [ambientRiesz_eq_plane_rieszFun,
      inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) φ.1 f.2]

/-- An actual plane collar predictor sequence transports in norm to the
same proper-domain predictor whenever the residual is common. -/
theorem plane_predictor_to_proper (hh : IsWholePlaneGFF h P) {V A : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty) (hAV : A≤V)
    (φ : TestC0) (χ : ℕ→TestC0) (w : gradClosure A (zeroSpace A))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh A w))) :
    Tendsto (fun n=>ambientVector V (χ n).1) atTop (𝓝 (ambientVector V φ.1-inclEnergy hAV w)) := by
  let I := (cmIso hh V).toContinuousLinearMap
  have hI : I.adjoint (cmIso hh A w)=inclEnergy hAV w := by
    rw [←cmIso_inclEnergy hh hAV]
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (cmIso hh V).inner_map_map u (inclEnergy hAV w)
  have he := I.adjoint.continuous.tendsto.comp hLim
  change Tendsto (fun n=>I.adjoint ((memLp_pair hh (χ n)).toLp (pairProc h (χ n)))) atTop
    (𝓝 (I.adjoint ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh A w))) at he
  simp only [map_sub] at he
  have hJ (q : TestC0) : I.adjoint ((memLp_pair hh q).toLp (pairProc h q))=ambientVector V q.1 :=
    plane_pair_adjoint hh hV hVne q
  simp_rw [hJ,hI] at he
  exact he

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- The forward grounded mean exists as an entire ambient distribution,
using the actual whole-plane conditional mean, a smooth correction
off the trace, and the zero-extended Green source. The trace part of
the original mean is retained by this construction. -/
theorem exists_groundedMean {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} (hMW : Represents MW (e.outside s) (e.mean p s)) :
    ∃ MP : Fld U,e.grounded p m s MP ∧
      ∃ S : Test U,(S:ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport S⊆points U\e.trace s ∧
      MP=restrictField U MW+
        regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU (A:=⟨points U\e.trace s,U.isOpen.sdiff hK⟩) sdiff_subset S := by
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  have hd : ContinuousOn d (points U) := by
    intro z hz
    by_cases he : z∈e.outside s
    · have hd1 : ContinuousAt d z :=
        (continuousAt_const.sub hψ.1.continuous.continuousAt).mul
          ((hm z hz).1.continuousAt.sub (hb.1 z he).1.continuousAt)
      exact hd1.continuousWithinAt
    · obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
      have hzn : z∈N := hKN (not_not.mp he)
      have hEq : d=ᶠ[𝓝 z] 0 := by
        filter_upwards [hN.mem_nhds hzn] with w hw
        simp [d,hOne hw]
      exact (continuousAt_const.congr hEq.symm).continuousWithinAt
  have hdl : LocallyIntegrableOn d (points U) volume := hd.locallyIntegrableOn U.isOpen.measurableSet
  obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hb hK hKU hψ
  let MP := restrictField U MW+regular U d+ambientCovDist hUne hU hAU S
  have hFixed (φ : Test U) (hφ : tsupport φ⊆points A) :
      MP φ=against (m+ψ*(e.mean p s-m)) φ+
        greenCov (points A) (e.sourceTerm p s m ψ) φ := by
    let φA : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    let φP := testIncl U (⊤:Window) φ
    have hφP : (φP:ℂ→ℝ)=φ := coe_testIncl le_top φ
    have hMW' : restrictField U MW φ=∫ z,e.mean p s z*φ z := by
      rw [restrictField_eq le_top,restrictDist_apply]
      change MW φP=_
      rw [hMW φP (by rw [hφP];exact hφ.trans (sdiff_subset_compl _ _)),hφP]
    have hi1 : Integrable (fun z=>e.mean p s z*φ z) := by
      change Integrable (fun z=>e.mean p s z*φA z)
      exact integrable_mul_test ((continuousOn_of_harmonic hb.1).mono (sdiff_subset_compl _ _)) φA
    have hi2 : Integrable (fun z=>d z*φ z) := integrable_mul_test hd φ
    change restrictField U MW φ+regular U d φ+ambientCovDist hUne hU hAU S φ=_
    rw [hMW',regular_apply hdl,ambientCovDist_apply (U:=U) (A:=A) hUne hU hAU S φ,hS,←integral_add hi1 hi2]
    unfold against
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by dsimp [d];simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply];ring
  refine ⟨MP,⟨hb,?_⟩,S,hS,hSsup,rfl⟩
  intro χ hχ φ hφ
  exact (hFixed φ hφ).trans (grounded_cutoff_identity p s hU hm hb hK hKU hψ hχ φ hφ)

end IGBlueprint.Lib.N22_1
end
