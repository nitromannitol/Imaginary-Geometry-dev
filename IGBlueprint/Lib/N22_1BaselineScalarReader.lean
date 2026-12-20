import IGBlueprint.Lib.N22_1PlaneProperReader
import IGBlueprint.Lib.N22_1PlaneCommonProjection
import IGBlueprint.Lib.N22_1LocalMeanPredictor
import IGBlueprint.Lib.N22_1AmbientTestCongr
import IGBlueprint.Lib.N22_1PinnedIntensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The common inner-side scalar comparison for the unpinned
whole-plane field and the proper field with a harmonic mean. All
geometric data come from the observed buffered exterior collar. -/
theorem baseline_scalar_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V B C Y O : Window} (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hBU : B≤U) (hYU : Y≤U) (hBC : Disjoint (points B) (points C))
    (hOU : insideCompactly O U) (hBO : B≤O) (hYO : Y≤O)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn U ⊤ g Q)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    {ε : ℝ} (hε : 0<ε) (hY : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points Y)
    {Z : Set ℂ} (hZ : Disjoint (points V) Z)
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    (hαV : Disjoint (tsupport α) (points V))
    (hαO : tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Z) (hcutY : Z⊆points Y)
    (φ : Test U) (hφO : tsupport φ⊆points O) (hφC : Disjoint (tsupport φ) (points C)) :
    ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume)
        (fun x=>restrictDist Y (shift (shift (h x.1) (-h x.1 α)) x.2))
        (fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 (testIncl U ⊤ φ))
        (fun y=>gaussianReal (r y) v) ∧
      Given Q
        (fun x=>restrictDist Y (restrictDist U (g x)+regular U m))
        (fun x=>(restrictDist U (g x)+regular U m) φ)
        (fun y=>gaussianReal (r y) v) := by
  let Φ := testIncl U ⊤ φ
  have hΦC : Disjoint (tsupport Φ) (points C) := by rw [coe_testIncl le_top];exact hφC
  have hαC : Disjoint (tsupport α) (points (V⊓C : Window)) :=
    hαV.mono_right inf_le_left
  obtain ⟨χ,w,v,hMass,hw,hwY,hvY,hvB,hn,_,hPlane,hProper⟩ :=
    plane_common_projection hh hVne hV hU hUne le_rfl hBU hYU hBC hε hY hZ
      α hα hαY hαV hαO hψ hθ hψK hθK hψB hθC hψb hθb hcut hcutY Φ hΦC hαC
  let χU (n : ℕ) := testIncl Y U (χ n)
  have hχU (n : ℕ) : (χU n:ℂ→ℝ)=χ n := coe_testIncl hYU _
  have hχO (n : ℕ) : tsupport (χU n)⊆points O := by rw [hχU];exact (χ n).tsupport_subset.trans hYO
  have hVector (n : ℕ) : ambientVector U (testIncl Y ⊤ (χ n))=ambientVector U (χU n) :=
    ambientVector_congr_test _ _ (by rw [coe_testIncl le_top,hχU])
  have hVector' : ambientVector U Φ=ambientVector U φ :=
    ambientVector_congr_test _ _ (coe_testIncl le_top φ)
  have hProper' : Tendsto (fun n=>ambientVector U (χU n)) atTop (𝓝 (ambientVector U φ-v)) := by
    simpa only [hVector,hVector'] using hProper
  have hM := local_harmonic_predictor_limit hU hUne hOU
    (fun z hz=>(_root_.HarmonicAt.analyticAt (hm z hz)).contDiffAt)
    U.isOpen hm (fun z hz=>⟨hBO hz,hBU hz⟩) φ hφO χU hχO hvB hProper'
  let M := regular Y m
  have hmY : Harmonic (points Y) m := hm.mono hYU
  have hmYl := (continuousOn_of_harmonic hmY).locallyIntegrableOn (μ:=volume) Y.isOpen.measurableSet
  have hmUl := (continuousOn_of_harmonic hm).locallyIntegrableOn (μ:=volume) U.isOpen.measurableSet
  have hM' : Tendsto (fun n=>M (χ n)) atTop (𝓝 (against m φ)) := by
    refine hM.congr' (Eventually.of_forall fun n=>?_ )
    change against m (χU n)=M (χ n)
    rw [show M (χ n)=∫ z,m z*χ n z from regular_apply hmYl (χ n)]
    unfold against
    rw [hχU]
  let H (x : Ω) := restrictDist Y (shift (h x) (-h x α))
  let G (x : Ξ) := restrictDist Y (restrictDist U (g x)+regular U m)
  have hPin := pinned_intensity_eq hh.1 α hα
  have hHm : Measurable H := (measurable_restrictDist Y).comp hPin.2.1.measurable
  have hGm : Measurable G := (measurable_restrictDist Y).comp
    ((measurable_add_fld (regular U m)).comp ((measurable_restrictDist U).comp hg.measurable))
  have hHp (x : Ω) (ξ : Test Y) : H x ξ=pairProc h (pinZeroTest α hα (testIncl Y ⊤ ξ)) x := by
    rw [show H x=restrictDist Y (shift (h x) (-h x α)) from rfl,restrictDist_apply,shift_apply_window]
    change _=h x (testIncl Y ⊤ ξ-mass (testIncl Y ⊤ ξ) • α)
    rw [map_sub,map_smul]
    ring
  have hGp (x : Ξ) (ξ : Test Y) : G x ξ=g x (testIncl Y ⊤ ξ)+M ξ := by
    unfold G M
    rw [restrictDist_apply]
    change restrictDist U (g x) (testIncl Y U ξ)+regular U m (testIncl Y U ξ)=_
    rw [restrictDist_apply,regular_apply hmUl,regular_apply hmYl,coe_testIncl hYU]
    congr 1
    have he : testIncl U ⊤ (testIncl Y U ξ)=testIncl Y ⊤ ξ := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl hYU,coe_testIncl le_top]
    rw [he]
  have hv (ξ : Test Y) : ⟪ambientVector U (testIncl Y ⊤ ξ),v⟫=0 := by
    rw [ambientVector_congr_test (A:=U) (testIncl Y ⊤ ξ) (testIncl U ⊤ (testIncl Y U ξ)) (by rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl hYU]),plane_ambientVector_incl hU]
    apply (mem_collarNull.1 hvY)
    rw [coe_testIncl hYU]
    exact ξ.tsupport_subset
  obtain ⟨r,hr,hP,hQ⟩ := plane_proper_reader_of_projection hh.1 hU hg α hα hαY hHm hHp
    hGm M hGp Φ χ hMass w v hw hwY hv hn hPlane hProper _ hM'
  refine ⟨r,(‖v‖^2).toNNReal,hr,?_,?_⟩
  · have hObs : (fun x : Ω×ℝ=>shift (H x.1) x.2)=
        fun x=>restrictDist Y (shift (shift (h x.1) (-h x.1 α)) x.2) := by
      funext x
      simpa only [H,restrictField_eq le_top] using (N21_2.restrict_shift (U:=⊤) (V:=Y) le_top (shift (h x.1) (-h x.1 α)) x.2).symm
    have hVal : (fun x : Ω×ℝ=>pairProc h (pinZeroTest α hα Φ) x.1+mass Φ*x.2)=
        fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 Φ := by
      funext x
      change h x.1 (Φ-mass Φ • α)+mass Φ*x.2=_
      rw [map_sub,map_smul,shift_apply_window,shift_apply_window]
      ring
    rwa [hObs,hVal] at hP
  · have hVal : (fun x=>g x Φ+against m φ)=fun x=>(restrictDist U (g x)+regular U m) φ := by
      funext x
      change _=restrictDist U (g x) φ+regular U m φ
      rw [restrictDist_apply,regular_apply hmUl]
      rfl
    rwa [hVal] at hQ

end IGBlueprint.Lib.N22_1
