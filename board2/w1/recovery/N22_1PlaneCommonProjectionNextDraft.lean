import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N22_1PlanePredictorPin
import IGBlueprint.Lib.N22_1PlaneCollarApprox
import IGBlueprint.Lib.N22_1PlaneAmbientTransport

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer InteractingSLE.GFF LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier N30_2MultiplierRiesz

/-- Common projection data for the actual pinned whole-plane field
and a Greenian Dirichlet field. The mean-zero approximants are restored
by the observed pin to retain the original test mass. -/
theorem plane_common_projection {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {V D A B C Y : Window} (hVne : (points V).Nonempty) (hV : ZBAdmissible V)
    (hD : ZBAdmissible D) (hAne : (points A).Nonempty) (hAD : A≤D)
    (hBA : B≤A) (hYA : Y≤A) (hBC : Disjoint (points B) (points C))
    {ε : ℝ} (hε : 0<ε) (hY : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points Y)
    {Z : Set ℂ} (hZ : Disjoint (points V) Z)
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    (hαV : Disjoint (tsupport α) (points V))
    (hαO : tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Z)
    (hcutY : Z⊆points Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) (points C))
    (hαC : Disjoint (tsupport α) (points (V⊓C : Window))) :
    ∃ χ : ℕ→Test Y,∃ w : Lp ℝ 2 P,∃ v : gradClosure D (zeroSpace D),
      (∀ n,mass (χ n)=mass φ) ∧
      w∈gaussSpace (pairProc h) (memLp_pair hh.1) ∧ w∈(germSpan hh.1 (points Y))ᗮ ∧
      v∈collarNull D (points Y) ∧ v∈supportedEnergy D (points B) ∧ ‖w‖=‖v‖ ∧
      (∃ wb : gradClosure B (zeroSpace B),w=cmIso hh.1 B wb) ∧
      Tendsto (fun n=>(memLp_pair hh.1 (pinZeroTest α hα (testIncl Y ⊤ (χ n)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl Y ⊤ (χ n))))) atTop
        (𝓝 ((memLp_pair hh.1 (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w)) ∧
      Tendsto (fun n=>ambientVector D (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector D φ-v)) := by
  let hA := zbAdmissible_mono hAD hD
  let S := collarNull A (points Y) ⊓ supportedEnergy A (points B)
  let T := gaussSpace (pairProc h) (memLp_pair hh.1) ⊓ (germSpan hh.1 (points Y))ᗮ
  let G := germSpan hh.1 (points Y)
  let W := collarNull D (points Y)
  letI : CompleteSpace ↥S := (isClosed_collarNull A (points Y) |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
  letI : CompleteSpace ↥G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : CompleteSpace ↥W := (isClosed_collarNull D (points Y)).completeSpace_coe
  let φ₀ := pinZeroTest α hα φ
  let f := (memLp_pair hh.1 φ₀).toLp (pairProc h φ₀)
  have hf := toLp_mem_gaussSpace (memLp_pair hh.1) φ₀
  let q := ambientVector A φ₀.1
  have hPair (u : gradClosure A (zeroSpace A)) : ⟪f,cmIso hh.1 A u⟫=⟪q,u⟫ := by
    let I := (cmIso hh.1 A).toContinuousLinearMap
    calc
      ⟪f,cmIso hh.1 A u⟫=⟪I u,f⟫ := real_inner_comm _ _
      _=⟪u,I.adjoint f⟫ := (ContinuousLinearMap.adjoint_inner_right I u f).symm
      _=⟪u,q⟫ := by rw [show I.adjoint f=q from plane_pair_adjoint hh.1 hA hAne φ₀]
      _=⟪q,u⟫ := real_inner_comm _ _
  have hOuter (u : gradClosure (V⊓C : Window) (zeroSpace (V⊓C : Window))) :
      ⟪f,cmIso hh.1 (V⊓C) u⟫=0 := by
    apply cmIso_inner_pair_zero hh.1 φ₀ _ u
    intro z hz
    change φ z-mass φ*α z=0
    rw [image_eq_zero_of_notMem_tsupport (fun hs=>Set.disjoint_left.1 hφC hs hz.2),
      image_eq_zero_of_notMem_tsupport (fun hs=>Set.disjoint_left.1 hαC hs hz),mul_zero,sub_zero]
  let w := T.starProjection f
  have hw : w=cmIso hh.1 A (S.starProjection q) :=
    plane_local_residual_transport_anchored hh hVne hV hBC hA hAne hBA hε hYA hY hZ
      α hα hαY hαV hαO hψ hθ hψK hθK hψB hθC hψb hθb hcut f hf q hPair hOuter
  let L := plane_ambientVectorLin hA hAne
  let αA : Test A := ⟨α,α.contDiff,α.hasCompactSupport,hαY.trans hYA⟩
  have hαA : testIncl A ⊤ αA=α := by ext z;rw [coe_testIncl le_top];rfl
  have hαorth : L α∈Sᗮ := by
    have hαv : L α=testVector αA := by change ambientVector A α=_;rw [←hαA,plane_ambientVector_incl hA]
    rw [hαv]
    exact (Submodule.mem_orthogonal _ _).2 fun x hx=>real_inner_comm _ _ |>.trans ((mem_collarNull.1 hx.1) αA hαY)
  have hαproj : S.starProjection (L α)=0 := S.starProjection_apply_eq_zero_iff.2 hαorth
  have hq : S.starProjection q=S.starProjection (ambientVector A φ) := by
    change S.starProjection (L (φ-mass φ • α))=S.starProjection (L φ)
    rw [map_sub,map_smul,map_sub,map_smul,hαproj,smul_zero,sub_zero]
  let u := S.starProjection (ambientVector A φ)
  rw [hq] at hw
  let v := W.starProjection (ambientVector D φ)
  have hDne := hAne.mono hAD
  have hv : v=inclEnergy hAD u :=
    plane_ambient_collar_residual_transport hD hDne hAne hAD hBA hYA hBC hψ hθ hψK hθK
      zero_le_one zero_le_one hψb hθb hψB hθC (hcut.trans hcutY) φ hφC
  have hwT := T.starProjection_apply_mem f
  have hvW := W.starProjection_apply_mem (ambientVector D φ)
  have hvB : v∈supportedEnergy D (points B) := by
    have hu := (S.starProjection_apply_mem (ambientVector A φ)).2
    change u∈supportedEnergy A (B:Set ℂ) at hu
    rw [supportedEnergy_eq_range hBA] at hu
    obtain ⟨u',hu'⟩ := hu
    rw [hv,←hu']
    change inclEnergy hAD (inclEnergy hBA u')∈supportedEnergy D (B:Set ℂ)
    rw [supportedEnergy_eq_range (hBA.trans hAD)]
    refine ⟨u',?_⟩
    refine (denseRange_gradLin B).induction_on u'
      (isClosed_eq (inclEnergy (hBA.trans hAD)).continuous ((inclEnergy hAD).continuous.comp (inclEnergy hBA).continuous)) ?_
    intro x
    change inclEnergy (hBA.trans hAD) (gradLin B x)=inclEnergy hAD (inclEnergy hBA (gradLin B x))
    rw [inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin]
    rfl
  have hwB : ∃ wb : gradClosure B (zeroSpace B),w=cmIso hh.1 B wb := by
    have hu := (S.starProjection_apply_mem (ambientVector A φ)).2
    change u∈supportedEnergy A (B:Set ℂ) at hu
    rw [supportedEnergy_eq_range hBA] at hu
    obtain ⟨wb,hwb⟩ := hu
    refine ⟨wb,?_⟩
    rw [hw]
    change cmIso hh.1 A u=cmIso hh.1 B wb
    change inclEnergy hBA wb=u at hwb
    rw [←hwb,cmIso_inclEnergy hh.1 hBA]
  have hn : ‖w‖=‖v‖ := by rw [hw,hv,LinearIsometry.norm_map,LinearIsometry.norm_map]
  have hp : f-G.starProjection f∈T :=
    ⟨sub_mem hf (germSpan_le_gaussSpace hh.1 _ (G.starProjection_apply_mem f)),G.sub_starProjection_mem_orthogonal f⟩
  have hg : G.starProjection f∈Tᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun x hx=>?_
    exact (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).1 hx.2 _ (G.starProjection_apply_mem f))
  have hproj : w=f-G.starProjection f :=
    T.eq_starProjection_of_mem_orthogonal' hp hg (sub_add_cancel _ _).symm
  have hPred : f-w∈G := by rw [hproj,sub_sub_cancel];exact G.starProjection_apply_mem f
  obtain ⟨ξ,hξ,hLim⟩ := exists_plane_collar_approx hh.1 hPred
  have hψsup (n : ℕ) : tsupport ((ξ n).1+mass φ • α : PlaneTest)⊆points Y :=
    (tsupport_add _ _).trans (union_subset (hξ n) ((tsupport_smul_subset_right (fun _ : ℂ=>mass φ) (⇑α)).trans hαY))
  let χ (n : ℕ) : Test Y := ⟨(ξ n).1+mass φ • α,((ξ n).1+mass φ • α).contDiff,
    ((ξ n).1+mass φ • α).hasCompactSupport,hψsup n⟩
  have hχ (n : ℕ) : testIncl Y ⊤ (χ n)=(ξ n).1+mass φ • α := by ext z;rw [coe_testIncl le_top];rfl
  have hαint : (∫ z,α z)=1 := hα
  have hmass (n : ℕ) : mass (χ n)=mass φ := by
    unfold mass
    change (∫ z,(ξ n).1 z+mass φ*α z)=_
    rw [integral_add ((ξ n).1.continuous.integrable_of_hasCompactSupport (ξ n).1.hasCompactSupport)
      (α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport |>.const_mul _),integral_const_mul,
      (ξ n).2,hαint,mul_one,zero_add]
    rfl
  have hpin (n : ℕ) : pinZeroTest α hα (testIncl Y ⊤ (χ n))=ξ n := by
    apply Subtype.ext
    change testIncl Y ⊤ (χ n)-mass (testIncl Y ⊤ (χ n)) • α=(ξ n).1
    rw [show mass (testIncl Y ⊤ (χ n))=mass (χ n) from by unfold mass;rw [coe_testIncl le_top],hmass,hχ,add_sub_cancel_right]
  refine ⟨χ,w,v,hmass,hwT.1,hwT.2,hvW,hvB,hn,hwB,?_,?_⟩
  · simp_rw [hpin]
    exact hLim
  · rw [hw] at hLim
    have hDlim := plane_predictor_restore_pin hh.1 hD hDne hAD α hα φ ξ u hLim
    rw [hv]
    simpa only [hχ] using hDlim

end IGBlueprint.Lib.N22_1
