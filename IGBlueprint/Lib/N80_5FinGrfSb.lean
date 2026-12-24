import IGBlueprint.Lib.N80_5FinGrfSa

/-! # Node 80.5: the seam comparison of node 22.1 for a hull in place of a trace (2 of 4)

See `N80_5FinGrfSa`: the theorems of `N22_1*` with the same names, `Hull` in place of `PlaneRay`. -/

set_option autoImplicit false

noncomputable section

/-! ### From `N22_1InnerKilledScalar` -/

section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The two conditional killed fields have the same scalar reader on
the inner side of their common exterior collar. The full grounded
distribution on the trace is retained in the mean comparison. -/
theorem inner_killed_scalar_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {U V D B Y O : Window} {e : Hull} (p : Seed) (s : ℝ)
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

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1OuterProperRetained` -/

section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- Conditional proper fields have a common outer reader given the
entire retained field, provided the residual is exterior to it. -/
theorem outer_proper_retained_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {U D A B Y O : Window} {e : Hull} (p : Seed) (s : ℝ)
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

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1ReverseGroundedMean` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- Reverse grounding preserves the arbitrary distribution on the
trace while restoring the actual full-plane bank mean and source
identity used by the seam comparison. -/
theorem exists_reverse_groundedMean {e : Hull} {U : Window} (p : Seed) (s : ℝ)
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {MP : Fld U} (hMP : e.grounded p m s MP) :
    ∃ MW : PlaneField,Represents MW (e.outside s) (e.mean p s) ∧
      ∃ S : Test U,(S:ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport S⊆points U\e.trace s ∧
      MP=restrictField U MW+
        regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU (A:=⟨points U\e.trace s,U.isOpen.sdiff hK⟩) sdiff_subset S := by
  have hb := hMP.1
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
  let N := MP-regular U d-ambientCovDist hUne hU hAU S
  have hN : Represents N (points A) (e.mean p s) := by
    intro φ hφ
    let φA : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hM := hMP.2 ψ hψ φ hφ
    have hi1 : Integrable (fun z=>e.mean p s z*φ z) := by
      change Integrable (fun z=>e.mean p s z*φA z)
      exact integrable_mul_test ((continuousOn_of_harmonic hb.1).mono (sdiff_subset_compl _ _)) φA
    have hi2 : Integrable (fun z=>d z*φ z) := integrable_mul_test hd φ
    have hMean : against (m+ψ*(e.mean p s-m)) φ=(∫ z,e.mean p s z*φ z)+∫ z,d z*φ z := by
      rw [←integral_add hi1 hi2]
      unfold against
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by dsimp [d];ring
    change MP φ-regular U d φ-ambientCovDist hUne hU hAU S φ=_
    rw [hM,regular_apply hdl,ambientCovDist_apply (U:=U) (A:=A) hUne hU hAU S φ,hS,hMean]
    have hcov : greenCov (points U\e.trace s) (e.sourceTerm p s m ψ) φ =
        zeroGFFTestCov (A:Set ℂ) (e.sourceTerm p s m ψ) φ := rfl
    rw [hcov]
    ring
  obtain ⟨MW,hMW,hEq⟩ := exists_plane_mean_patch hK hKU hb.1 hψ hN
  refine ⟨MW,hMW,S,hS,hSsup,?_⟩
  rw [hEq]
  change MP=MP-regular U d-ambientCovDist hUne hU hAU S+regular U d+ambientCovDist hUne hU hAU S
  abel

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1SeamInsideReaders` -/

section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution N21_2

/-- Full inner-side conditional comparisons for the fixed retained
window, before and after killing the actual stopped trace. -/
theorem seam_inside_readers {Ω Ξ Ξ' Ξ'' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace Ξ'']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {R : Measure Ξ'} [IsProbabilityMeasure R] {S : Measure Ξ''} [IsProbabilityMeasure S]
    {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D V O : Window} {e : Hull} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hDU : D≤U) (hDne : (points D).Nonempty)
    (hD : points D=points U\e.trace s) (hV' : points V=(e.trace s)ᶜ)
    (hOU : insideCompactly O U) (hKO : e.trace s⊆points O) (hK : IsClosed (e.trace s))
    (hAO : thickening d K⊆points O) (hYD : collarWindow K a d≤D)
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn U ⊤ g Q)
    {k : Ξ'→PlaneField} (hk : IsZBGFFExtOn V ⊤ k R)
    {l : Ξ''→PlaneField} (hl : IsZBGFFExtOn D ⊤ l S)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} {MP : Fld U} (T : Test U)
    (hMean : MP=restrictField U MW+regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
      ambientCovDist hUne hU hDU T)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U)
    (hBN : points J.B⊆N) (hOne : EqOn ψ 1 N)
    (hT : (T:ℂ→ℝ)=e.sourceTerm p s m ψ)
    (hYne : (points (collarWindow K a d)).Nonempty) :
    let A : Window := ⟨thickening d K,isOpen_thickening⟩
    let Y := collarWindow K a d
    let W := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 J.α)) x.2
    let F := fun x : Ξ=>restrictDist U (g x)+regular U m
    let WK := fun x : Ξ'=>k x+MW
    let PK := fun x : Ξ''=>restrictDist U (l x)+MP
    ∀ φ : Test A, ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist Y∘W) (fun x=>restrictDist A (W x) φ) (fun y=>gaussianReal (r y) v) ∧
      Given Q (restrictDist Y∘F) (fun x=>restrictDist A (F x) φ) (fun y=>gaussianReal (r y) v) ∧
      ∃ r' : Fld Y→ℝ,∃ v' : ℝ≥0,Measurable r' ∧
      Given R (restrictDist Y∘WK) (fun x=>restrictDist A (WK x) φ) (fun y=>gaussianReal (r' y) v') ∧
      Given S (restrictDist Y∘PK) (fun x=>restrictDist A (PK x) φ) (fun y=>gaussianReal (r' y) v') := by
  intro A Y W F WK PK
  have hOU' : O≤U := fun _ hz=>hOU.2 (subset_closure hz)
  have hAU : A≤U := hAO.trans hOU'
  have hYA : Y≤A := fun _ hz=>hz.1
  have hYU : Y≤U := hYA.trans hAU
  have hYO : Y≤O := hYA.trans hAO
  have hBO : J.B≤O := J.Binner.trans hAO
  have hBU : J.B≤U := hBO.trans hOU'
  have hBD : points V∩points J.B⊆points D := by
    rw [hV',hD]
    exact fun z hz=>⟨hBU hz.2,hz.1⟩
  have hTS : Disjoint (tsupport T) (points J.B) := by
    rw [hT]
    exact (ground_source_support p s hm hb hN hNU hOne).2.mono_right hBN
  have hWm : Measurable W := (measurable_shift_eval.comp
    (measurable_snd.prodMk ((pinned_intensity_eq hh.1 J.α J.mass).2.1.measurable.comp measurable_fst)))
  have hFm : Measurable F := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hg.measurable)
  have hWKm : Measurable WK := (measurable_add_fld _).comp hk.measurable
  have hPKm : Measurable PK := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hl.measurable)
  -- The only infinite observation law is the unpinned plane intensity.
  haveI : SigmaFinite ((P.prod volume).map (restrictDist Y∘W)) := by
    rw [←Measure.map_map (measurable_restrictDist Y) hWm,
      (pinned_intensity_eq hh.1 J.α J.mass).2.2]
    exact sigmaFinite_local_unpinned hh.1.measurable hYne
  have hRead : ∀ φ : Test A,Disjoint (tsupport φ) (points J.C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist Y∘W) (fun x=>W x (testIncl A ⊤ φ)) (fun y=>gaussianReal (r y) v) ∧
      Given Q (restrictDist Y∘F) (fun x=>F x (testIncl A U φ)) (fun y=>gaussianReal (r y) v) := by
    intro φ hφ
    have hφO : tsupport (testIncl A U φ)⊆points O := by rw [coe_testIncl hAU];exact φ.tsupport_subset.trans hAO
    have hφC : Disjoint (tsupport (testIncl A U φ)) (points J.C) := by rw [coe_testIncl hAU];exact hφ
    have hφP : testIncl U ⊤ (testIncl A U φ)=testIncl A ⊤ φ := by ext z;rw [coe_testIncl le_top,coe_testIncl hAU,coe_testIncl le_top]
    obtain ⟨r,v,hr,h₁,h₂⟩ := baseline_scalar_reader hh hU hUne J.adm J.Vne hBU hYU J.disj
      hOU hBO hYO hg hm J.εpos J.nbhd J.VZ J.α J.mass J.anchor_in_collar J.anchor_disjoint_germ J.αnbhd
      J.ψsmooth J.θsmooth J.ψgrad J.θgrad J.ψside J.θside J.abs_ψ J.abs_θ J.transition J.Zcollar
      (testIncl A U φ) hφO hφC
    rw [hφP] at h₁
    exact ⟨r,v,hr,h₁,h₂⟩
  have hReadK : ∀ φ : Test A,Disjoint (tsupport φ) (points J.C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given R (restrictDist Y∘WK) (fun x=>WK x (testIncl A ⊤ φ)) (fun y=>gaussianReal (r y) v) ∧
      Given S (restrictDist Y∘PK) (fun x=>PK x (testIncl A U φ)) (fun y=>gaussianReal (r y) v) := by
    intro φ hφ
    have hφO : tsupport (testIncl A U φ)⊆points O := by rw [coe_testIncl hAU];exact φ.tsupport_subset.trans hAO
    have hφC : Disjoint (tsupport (testIncl A U φ)) (points J.C) := by rw [coe_testIncl hAU];exact hφ
    have hφP : testIncl U ⊤ (testIncl A U φ)=testIncl A ⊤ φ := by ext z;rw [coe_testIncl le_top,coe_testIncl hAU,coe_testIncl le_top]
    obtain ⟨r,v,hr,h₁,h₂⟩ := inner_killed_scalar_reader p s hU hUne hV hVne hDV hDU hDne hD hBD hYD
       hOU hKO hYO hK hk hl hm hb hψ T hMean hN (fun z hz=>⟨hBO hz,hBN hz⟩) hOne hTS J.disj
       J.ψsmooth J.θsmooth J.ψgrad J.θgrad J.abs_ψ J.abs_θ J.ψside J.θside (J.transition.trans J.Zcollar)
       (testIncl A U φ) hφO hφC
    rw [hφP] at h₁
    exact ⟨r,v,hr,h₁,h₂⟩
  have hBase := common_scalar_reader_of_split (A:=A) (C:=J.C) le_top hAU le_top hYU
    ((measurable_restrictDist Y).comp hWm) ((measurable_restrictDist Y).comp hFm)
    hWm hFm (fun _=>rfl) (fun _=>rfl) J.inner_retained_split hRead
  have hKilled := common_scalar_reader_of_split (A:=A) (C:=J.C) le_top hAU le_top hYU
    ((measurable_restrictDist Y).comp hWKm) ((measurable_restrictDist Y).comp hPKm)
    hWKm hPKm (fun _=>rfl) (fun _=>rfl) J.inner_retained_split hReadK
  intro φ
  obtain ⟨r,v,hr,h₁,h₂⟩ := hBase φ
  obtain ⟨r',v',hr',h₃,h₄⟩ := hKilled φ
  exact ⟨r,v,hr,h₁,h₂,r',v',hr',h₃,h₄⟩

end IGBlueprint.Lib.N22_1.HullForm

end

end
