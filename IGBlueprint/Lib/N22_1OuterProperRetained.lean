import IGBlueprint.Lib.N22_1ProjectionResidualSupport
import IGBlueprint.Lib.N22_1CommonAmbientRetainedReader
import IGBlueprint.Lib.N22_1CollarNullRetained
import IGBlueprint.Lib.N22_1ProperOuterMean
import IGBlueprint.Lib.N22_1AmbientTestCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- Conditional proper fields have a common outer reader given the
entire retained field, provided the residual is exterior to it. -/
theorem outer_proper_retained_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {U D A B Y O : Window} {e : PlaneRay} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hDU : D≤U) (hDne : (points D).Nonempty)
    (hD : points D=points U\e.trace s)
    (hBD : points U∩points B⊆points D) (hYD : Y≤D) (hYA : Y≤A) (hAU : A≤U)
    (hOD : O≤D) (hYO : Y≤O)
    (hA : points A⊆points Y∪(closure (points B))ᶜ)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    {h : Ω→PlaneField} (hh : IsZBGFFExtOn U ⊤ h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {m ψ θ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) (hθ : plateau (e.trace s) U θ 1)
    (hθO : Disjoint (tsupport θ) (points O))
    (hψB : Disjoint (tsupport ψ) (points B)) (hθB : Disjoint (tsupport θ) (points B))
    (S : Test U) (hS : Disjoint (tsupport S) (points B))
    (hSource : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    {MP : Fld U} (hM : e.grounded p m s MP)
    {C : Set ℂ} (hBC : Disjoint (points B) C)
    {χ η : ℂ→ℝ} (hχ : smooth χ) (hη : smooth η)
    (hχK : HasCompactSupport (fderiv ℝ χ)) (hηK : HasCompactSupport (fderiv ℝ η))
    (hχb : ∀ z,|χ z|≤1) (hηb : ∀ z,|η z|≤1)
    (hχB : tsupport χ⊆points B) (hηC : tsupport η⊆C)
    (hcut : tsupport (fun z=>1-χ z-η z)⊆points Y)
    (φ : Test U) (hφO : tsupport φ⊆points O)
    (hφC : Disjoint (tsupport φ) C) :
    ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (fun x=>restrictDist A (restrictDist U (h x)+regular U m))
        (fun x=>(restrictDist U (h x)+regular U m) φ)
        (fun y=>gaussianReal (r (restrictDist Y y)) v) ∧
      Given Q (fun x=>restrictDist A (restrictDist U (g x)+MP))
        (fun x=>(restrictDist U (g x)+MP) φ)
        (fun y=>gaussianReal (r (restrictDist Y y)) v) := by
  let Φ := testIncl U ⊤ φ
  have hΦC : Disjoint (tsupport Φ) C := by rw [coe_testIncl le_top];exact hφC
  have hDA := zbAdmissible_mono hDU hU
  obtain ⟨ξ,v,w,hvY,hwY,hwB,hn,hvLim,hwLim⟩ :=
    ambient_common_projection hU hUne hDU hDne le_rfl hYD hBD hBC
      hχ hη hχK hηK hχb hηb hχB hηC hcut Φ hΦC
  have hvB := ambient_projection_supported_side hU hUne hDU hDne le_rfl hYD hBD hBC
      hχ hη hχK hηK hχb hηb hχB hηC hcut Φ hΦC ξ hvY hvLim
  let ξU (n : ℕ) := testIncl Y U (ξ n)
  have hYU : Y≤U := hYD.trans hDU
  have hξU (n : ℕ) : (ξU n:ℂ→ℝ)=ξ n := coe_testIncl hYU _
  have hξO (n : ℕ) : tsupport (ξU n)⊆points O := by rw [hξU];exact (ξ n).tsupport_subset.trans hYO
  have hwLim' : Tendsto (fun n=>ambientVector D (ξU n)) atTop (𝓝 (ambientVector D φ-w)) := by
    have he (n : ℕ) : ambientVector D (testIncl Y ⊤ (ξ n))=ambientVector D (ξU n) :=
      ambientVector_congr_test _ _ (by rw [coe_testIncl le_top,hξU])
    simpa only [he,ambientVector_congr_test (A:=D) Φ φ (coe_testIncl le_top φ)] using hwLim
  have hML := proper_outer_mean_predictor p s hU hDU hD hDne hOD hK hKU
    hm hb hψ hθ hθO hψB hθB S hS hSource hM φ hφO ξU hξO hwB hwLim'
  let M := restrictDist A (regular U m)
  let N := restrictDist A MP
  let H (x : Ω) := restrictDist A (restrictDist U (h x)+regular U m)
  let G (x : Ξ) := restrictDist A (restrictDist U (g x)+MP)
  have hHm : Measurable H := (measurable_restrictDist A).comp
    ((measurable_add_fld (regular U m)).comp ((measurable_restrictDist U).comp hh.measurable))
  have hGm : Measurable G := (measurable_restrictDist A).comp
    ((measurable_add_fld MP).comp ((measurable_restrictDist U).comp hg.measurable))
  have he (ζ : Test A) : testIncl U ⊤ (testIncl A U ζ)=testIncl A ⊤ ζ := by
    ext z
    rw [coe_testIncl le_top,coe_testIncl hAU,coe_testIncl le_top]
  have hmLoc : LocallyIntegrableOn m (points U) volume := (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hHp (x : Ω) (ζ : Test A) : H x ζ=h x (testIncl A ⊤ ζ)+M ζ := by
    dsimp [H,M]
    rw [restrictDist_apply]
    change restrictDist U (h x) (testIncl A U ζ)+regular U m (testIncl A U ζ)=h x (testIncl A ⊤ ζ)+regular U m (testIncl A U ζ)
    rw [restrictDist_apply,he]
  have hGp (x : Ξ) (ζ : Test A) : G x ζ=g x (testIncl A ⊤ ζ)+N ζ := by
    dsimp [G,N]
    rw [restrictDist_apply]
    change restrictDist U (g x) (testIncl A U ζ)+MP (testIncl A U ζ)=g x (testIncl A ⊤ ζ)+MP (testIncl A U ζ)
    rw [restrictDist_apply,he]
  have hML' : Tendsto (fun n=>N (testIncl Y A (ξ n))-M (testIncl Y A (ξ n))) atTop
      (𝓝 (MP φ-against m φ)) := by
    refine hML.congr' (Eventually.of_forall fun n=>?_)
    have he' : testIncl A U (testIncl Y A (ξ n))=ξU n := by
      ext z
      rw [coe_testIncl hAU,coe_testIncl hYA,hξU]
    dsimp [M,N]
    rw [restrictDist_apply,restrictDist_apply,he',regular_apply hmLoc]
    rfl
  have hvO (ζ : Test A) : ⟪ambientVector U (testIncl A ⊤ ζ),v⟫=0 :=
    ambient_collar_null_retained hU hUne hYU hA hvY hvB _ (by rw [coe_testIncl le_top];exact ζ.tsupport_subset)
  have hwO (ζ : Test A) : ⟪ambientVector D (testIncl A ⊤ ζ),w⟫=0 :=
    ambient_collar_null_retained hDA hDne hYD hA hwY hwB _ (by rw [coe_testIncl le_top];exact ζ.tsupport_subset)
  obtain ⟨r,hr,hP,hQ⟩ := common_ambient_retained_reader_of_projection hYA hU hDA hh hg
    hHm M hHp hGm N hGp Φ ξ v w hvO hwO hn hvLim hwLim (against m φ) (MP φ) hML'
  refine ⟨r,(‖w‖^2).toNNReal,hr,?_,?_⟩
  · have he : (fun x=>h x Φ+against m φ)=fun x=>(restrictDist U (h x)+regular U m) φ := by
      funext x
      change _=restrictDist U (h x) φ+regular U m φ
      rw [restrictDist_apply,regular_apply hmLoc]
      rfl
    rwa [he] at hP
  · have he : (fun x=>g x Φ+MP φ)=fun x=>(restrictDist U (g x)+MP) φ := by
      funext x
      change _=restrictDist U (g x) φ+MP φ
      rw [restrictDist_apply]
    rwa [he] at hQ

end IGBlueprint.Lib.N22_1
