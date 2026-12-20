import IGBlueprint.Lib.N22_1AmbientCommonProjection
import IGBlueprint.Lib.N22_1CommonAmbientReader
import IGBlueprint.Lib.N22_1GroundedMeanLimit
import IGBlueprint.Lib.N22_1AmbientTestCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The two conditional killed fields have the same scalar reader on
the inner side of their common exterior collar. The full grounded
distribution on the trace is retained in the mean comparison. -/
theorem inner_killed_scalar_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {U V D B Y O : Window} {e : PlaneRay} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hDU : D≤U) (hDne : (points D).Nonempty)
    (hD : points D=points U\e.trace s)
    (hBD : points V∩points B⊆points D) (hYD : Y≤D)
    (hOU : insideCompactly O U) (hKO : e.trace s⊆points O)
    (hYO : Y≤O) (hK : IsClosed (e.trace s))
    {h : Ω→PlaneField} (hh : IsZBGFFExtOn V ⊤ h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} {MP : Fld U} (S : Test U)
    (hMean : MP=restrictField U MW+regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU hDU S)
    {N C : Set ℂ} (hN : IsOpen N) (hBN : points B⊆points O∩N)
    (hOne : EqOn ψ 1 N) (hS : Disjoint (tsupport S) (points B))
    (hBC : Disjoint (points B) C)
    {χ θ : ℂ→ℝ} (hχ : smooth χ) (hθ : smooth θ)
    (hχK : HasCompactSupport (fderiv ℝ χ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hχb : ∀ z,|χ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hχB : tsupport χ⊆points B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-χ z-θ z)⊆points Y)
    (φ : Test U) (hφO : tsupport φ⊆points O)
    (hφC : Disjoint (tsupport φ) C) :
    ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (fun x=>restrictDist Y (h x+MW))
        (fun x=>(h x+MW) (testIncl U ⊤ φ)) (fun y=>gaussianReal (r y) v) ∧
      Given Q (fun x=>restrictDist Y (restrictDist U (g x)+MP))
        (fun x=>(restrictDist U (g x)+MP) φ) (fun y=>gaussianReal (r y) v) := by
  let Φ := testIncl U ⊤ φ
  have hΦC : Disjoint (tsupport Φ) C := by rw [coe_testIncl le_top];exact hφC
  have hDA := zbAdmissible_mono hDV hV
  obtain ⟨ξ,v,w,hvY,hwY,hwB,hn,hvLim,hwLim⟩ :=
    ambient_common_projection hV hVne hDV hDne le_rfl hYD hBD hBC
      hχ hθ hχK hθK hχb hθb hχB hθC hcut Φ hΦC
  let ξU (n : ℕ) := testIncl Y U (ξ n)
  have hYU : Y≤U := hYD.trans hDU
  have hξU (n : ℕ) : (ξU n:ℂ→ℝ)=ξ n := coe_testIncl hYU _
  have hξO (n : ℕ) : tsupport (ξU n)⊆points O := by rw [hξU];exact (ξ n).tsupport_subset.trans hYO
  have hwLim' : Tendsto (fun n=>ambientVector D (ξU n)) atTop (𝓝 (ambientVector D φ-w)) := by
    have he (n : ℕ) : ambientVector D (testIncl Y ⊤ (ξ n))=ambientVector D (ξU n) :=
      ambientVector_congr_test _ _ (by rw [coe_testIncl le_top,hξU])
    simpa only [he,ambientVector_congr_test (A:=D) Φ φ (coe_testIncl le_top φ)] using hwLim
  have hM := grounded_mean_difference_predictor p s hUne hU hOU hK hKO hDU hD hDne
    hm hb hψ S hMean hN hBN (grounded_correction_harmonic_one p s hN hOne) hS φ hφO ξU hξO hwB hwLim'
  let M := restrictDist Y MW
  let M' := restrictDist Y MP
  let H (x : Ω) := restrictDist Y (h x+MW)
  let G (x : Ξ) := restrictDist Y (restrictDist U (g x)+MP)
  have hHm : Measurable H := (measurable_restrictDist Y).comp ((measurable_add_fld MW).comp hh.measurable)
  have hGm : Measurable G := (measurable_restrictDist Y).comp
    ((measurable_add_fld MP).comp ((measurable_restrictDist U).comp hg.measurable))
  have hHp (x : Ω) (η : Test Y) : H x η=h x (testIncl Y ⊤ η)+M η := by
    dsimp [H,M]
    rw [restrictDist_apply]
    change h x (testIncl Y ⊤ η)+MW (testIncl Y ⊤ η)=_
    rw [restrictDist_apply]
  have hGp (x : Ξ) (η : Test Y) : G x η=g x (testIncl Y ⊤ η)+M' η := by
    dsimp [G,M']
    rw [restrictDist_apply]
    change restrictDist U (g x) (testIncl Y U η)+MP (testIncl Y U η)=_
    rw [restrictDist_apply,restrictDist_apply]
    have he : testIncl U ⊤ (testIncl Y U η)=testIncl Y ⊤ η := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl hYU,coe_testIncl le_top]
    rw [he]
  have hmLim : Tendsto (fun n=>M' (ξ n)-M (ξ n)) atTop (𝓝 (MP φ-MW Φ)) := by
    refine hM.congr' (Eventually.of_forall fun n=>?_)
    change MP (ξU n)-MW (testIncl U ⊤ (ξU n))=M' (ξ n)-M (ξ n)
    rw [show M' (ξ n)=MP (ξU n) from restrictDist_apply _ _ _,show M (ξ n)=MW (testIncl Y ⊤ (ξ n)) from restrictDist_apply _ _ _]
    have he : testIncl U ⊤ (ξU n)=testIncl Y ⊤ (ξ n) := by
      ext z
      rw [coe_testIncl le_top,hξU,coe_testIncl le_top]
    rw [he]
  have ho {D' : Window} (hD' : ZBAdmissible D') (hYD' : Y≤D')
      {u : gradClosure D' (zeroSpace D')} (hu : u∈collarNull D' (points Y)) (η : Test Y) :
      ⟪ambientVector D' (testIncl Y ⊤ η),u⟫=0 := by
    rw [ambientVector_congr_test (A:=D') (testIncl Y ⊤ η) (testIncl D' ⊤ (testIncl Y D' η))
      (by rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl hYD']),plane_ambientVector_incl hD']
    apply (mem_collarNull.1 hu)
    rw [coe_testIncl hYD']
    exact η.tsupport_subset
  obtain ⟨r,hr,hP,hQ⟩ := common_ambient_reader_of_projection hV hDA hh hg hHm M hHp hGm M' hGp
    Φ ξ v w (ho hV (hYD.trans hDV) hvY) (ho hDA hYD hwY) hn hvLim hwLim (MW Φ) (MP φ) hmLim
  refine ⟨r,(‖w‖^2).toNNReal,hr,?_,?_⟩
  · exact hP
  · have he : (fun x=>g x Φ+MP φ)=fun x=>(restrictDist U (g x)+MP) φ := by
      funext x
      change _=restrictDist U (g x) φ+MP φ
      rw [restrictDist_apply]
    rwa [he] at hQ

end IGBlueprint.Lib.N22_1
