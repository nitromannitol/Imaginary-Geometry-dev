import IGBlueprint.Lib.N22_1PlaneProperReader
import IGBlueprint.Lib.N22_1PlaneCommonProjection
import IGBlueprint.Lib.N22_1ExteriorMeanPinLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 N30_2EnergyDistribution N30_2EnergyTesting N30_2EnergyHarmonic
open N30_2CompletedMultiplier

/-- The unpinned plane field and its conditional killed field have a
common scalar reader on the exterior side. The full mean is restored
from the finite-energy reciprocal bank mean and the observed mass. -/
theorem outer_plane_scalar_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {D V B C Y L : Window} (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    (hL : ZBAdmissible L) (hBL : B≤L)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hBD : B≤D) (hYD : Y≤D) (hBC : Disjoint (points B) (points C))
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {M : PlaneField} {f : ℂ→ℝ} {E : Set ℂ} (hM : Represents M E f)
    (hYE : points Y⊆E) {u : gradClosure L (zeroSpace L)}
    (hRep : EnergyRep u f) (hH : Harmonic (points B) f)
    (hPair : ∀ φ : TestC0,⟪(memLp_pair hh.1 φ).toLp (pairProc h φ),cmIso hh.1 L u⟫=∫ z,f z*φ.1 z)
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
    (φ : PlaneTest) (hφE : tsupport φ⊆E) (hφC : Disjoint (tsupport φ) (points C)) :
    ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume)
        (fun x=>restrictDist Y (shift (shift (h x.1) (-h x.1 α)) x.2))
        (fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 φ)
        (fun y=>gaussianReal (r y) v) ∧
      Given Q (fun x=>restrictDist Y (g x+M)) (fun x=>(g x+M) φ)
        (fun y=>gaussianReal (r y) v) := by
  have hαC : Disjoint (tsupport α) (points (V⊓C : Window)) := hαV.mono_right inf_le_left
  obtain ⟨χ,w,v,hMass,hw,hwY,hvY,hvB,hn,⟨wb,hwb⟩,hPlane,hProper⟩ :=
    plane_common_projection hh hVne hV hD hDne le_rfl hBD hYD hBC hε hY hZ
      α hα hαY hαV hαO hψ hθ hψK hθK hψB hθC hψb hθb hcut hcutY φ hφC hαC
  rw [hwb] at hPlane
  have hχE (n : ℕ) : tsupport (testIncl Y ⊤ (χ n))⊆E := by
    rw [coe_testIncl le_top]
    exact (χ n).tsupport_subset.trans hYE
  have hχmass (n : ℕ) : mass (testIncl Y ⊤ (χ n))=mass φ := by
    rw [show mass (testIncl Y ⊤ (χ n))=mass (χ n) from by unfold mass;rw [coe_testIncl le_top]]
    exact hMass n
  have hML := exterior_mean_pin_limit hh.1 hL hBL hRep hH hPair hM α hα
    (hαY.trans hYE) φ hφE (fun n=>testIncl Y ⊤ (χ n)) hχE hχmass wb hPlane
  let M' := restrictDist Y M
  let H (x : Ω) := restrictDist Y (shift (h x) (-h x α))
  let G (x : Ξ) := restrictDist Y (g x+M)
  have hPin := pinned_intensity_eq hh.1 α hα
  have hHm : Measurable H := (measurable_restrictDist Y).comp hPin.2.1.measurable
  have hGm : Measurable G := (measurable_restrictDist Y).comp ((measurable_add_fld M).comp hg.measurable)
  have hHp (x : Ω) (η : Test Y) : H x η=pairProc h (pinZeroTest α hα (testIncl Y ⊤ η)) x := by
    rw [show H x=restrictDist Y (shift (h x) (-h x α)) from rfl,restrictDist_apply,shift_apply_window]
    change _=h x (testIncl Y ⊤ η-mass (testIncl Y ⊤ η) • α)
    rw [map_sub,map_smul]
    ring
  have hGp (x : Ξ) (η : Test Y) : G x η=g x (testIncl Y ⊤ η)+M' η := by
    dsimp [G,M']
    rw [restrictDist_apply,map_add,restrictDist_apply]
  have hv (η : Test Y) : ⟪ambientVector D (testIncl Y ⊤ η),v⟫=0 := by
    have he : testIncl Y ⊤ η=testIncl D ⊤ (testIncl Y D η) := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl hYD]
    rw [he,plane_ambientVector_incl hD]
    apply (mem_collarNull.1 hvY)
    rw [coe_testIncl hYD]
    exact η.tsupport_subset
  have hML' : Tendsto (fun n=>M' (χ n)) atTop (𝓝 (M φ)) := by
    refine hML.congr' (Eventually.of_forall fun n=>?_ )
    exact (restrictDist_apply Y M (χ n)).symm
  obtain ⟨r,hr,hP,hQ⟩ := plane_proper_reader_of_projection hh.1 hD hg α hα hαY hHm hHp hGm M' hGp
    φ χ hMass w v hw hwY hv hn (hwb.symm ▸ hPlane) hProper _ hML'
  refine ⟨r,(‖v‖^2).toNNReal,hr,?_,?_⟩
  · have hObs : (fun x : Ω×ℝ=>shift (H x.1) x.2)=
        fun x=>restrictDist Y (shift (shift (h x.1) (-h x.1 α)) x.2) := by
      funext x
      simpa only [H,restrictField_eq le_top] using (restrict_shift (W:=⊤) (V:=Y) le_top (shift (h x.1) (-h x.1 α)) x.2).symm
    have hVal : (fun x : Ω×ℝ=>pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2)=
        fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 φ := by
      funext x
      change h x.1 (φ-mass φ • α)+mass φ*x.2=_
      rw [map_sub,map_smul,shift_apply_window,shift_apply_window]
      ring
    rwa [hObs,hVal] at hP
  · exact hQ

end IGBlueprint.Lib.N22_1
