import IGBlueprint.Lib.N22_1PinnedIntensity
import IGBlueprint.Lib.N22_1PlaneProperRetainedReader
import IGBlueprint.Lib.N22_1PlaneNullRetained
import IGBlueprint.Lib.N22_1CollarNullRetained
import IGBlueprint.Lib.N22_1PlaneCommonProjection
import IGBlueprint.Lib.N22_1ExteriorMeanPinLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 N30_2EnergyDistribution N30_2EnergyTesting N30_2EnergyHarmonic
open N30_2CompletedMultiplier

/-- The unpinned plane field and its conditional killed field have a
common scalar reader on the exterior side. The full mean is restored
from the finite-energy reciprocal bank mean and the observed mass. -/
theorem outer_plane_retained_reader {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {D V B C Y L A : Window} (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    (hL : ZBAdmissible L) (hBL : B≤L)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hBD : B≤D) (hYD : Y≤D) (hYA : Y≤A)
    (hA : points A⊆points Y∪(closure (points B))ᶜ) (hBC : Disjoint (points B) (points C))
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {M : PlaneField} {f : ℂ→ℝ} {E : Set ℂ} (hM : Represents M E f)
    (hYE : points Y⊆E) {u : gradClosure L (zeroSpace L)}
    (hRep : EnergyRep u f) (hH : Harmonic (points B) f)
    (hPair : ∀ φ : TestC0,⟪(memLp_pair hh.1 φ).toLp (pairProc h φ),cmIso hh.1 L u⟫=∫ z,f z*φ.1 z)
    {ε : ℝ} (hε : 0<ε) (hY : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points Y)
    {Z : Set ℂ} (hZ : Disjoint (points V) Z)
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    (hαV : Disjoint (tsupport α) (points V)) (hαB : Disjoint (tsupport α) (points B))
    (hαO : tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Z) (hcutY : Z⊆points Y)
    (φ : PlaneTest) (hφE : tsupport φ⊆E) (hφC : Disjoint (tsupport φ) (points C)) :
    ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume)
        (fun x=>restrictDist A (shift (shift (h x.1) (-h x.1 α)) x.2))
        (fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 φ)
        (fun y=>gaussianReal (r (restrictDist Y y)) v) ∧
      Given Q (fun x=>restrictDist A (g x+M)) (fun x=>(g x+M) φ)
        (fun y=>gaussianReal (r (restrictDist Y y)) v) := by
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
  let M' := restrictDist A M
  let H (x : Ω) := restrictDist A (shift (h x) (-h x α))
  let G (x : Ξ) := restrictDist A (g x+M)
  have hPin := pinned_intensity_eq hh.1 α hα
  have hHm : Measurable H := (measurable_restrictDist A).comp hPin.2.1.measurable
  have hGm : Measurable G := (measurable_restrictDist A).comp ((measurable_add_fld M).comp hg.measurable)
  have hHp (x : Ω) (η : Test A) : H x η=pairProc h (pinZeroTest α hα (testIncl A ⊤ η)) x := by
    rw [show H x=restrictDist A (shift (h x) (-h x α)) from rfl,restrictDist_apply,shift_apply_window]
    change _=h x (testIncl A ⊤ η-mass (testIncl A ⊤ η) • α)
    rw [map_sub,map_smul]
    ring
  have hGp (x : Ξ) (η : Test A) : G x η=g x (testIncl A ⊤ η)+M' η := by
    dsimp [G,M']
    rw [restrictDist_apply]
    change g x (testIncl A ⊤ η)+M (testIncl A ⊤ η)=_
    rw [restrictDist_apply]
  have hwA (η : Test A) : ⟪w,(memLp_pair hh.1 (pinZeroTest α hα (testIncl A ⊤ η))).toLp
      (pairProc h (pinZeroTest α hα (testIncl A ⊤ η)))⟫=0 := by
    rw [hwb,real_inner_comm]
    apply plane_null_retained hh.1 α hα hαY hαB wb (hwb ▸ hwY)
    intro z hz
    have hzA := η.tsupport_subset (show z∈tsupport η from by
      rw [ ←coe_testIncl le_top η]
      exact hz.1)
    exact (hA hzA).resolve_right (not_not_intro hz.2)
  have hv (η : Test A) : ⟪ambientVector D (testIncl A ⊤ η),v⟫=0 :=
    ambient_collar_null_retained hD hDne hYD hA hvY hvB _ (by rw [coe_testIncl le_top];exact η.tsupport_subset)
  have hML' : Tendsto (fun n=>M' (testIncl Y A (χ n))) atTop (𝓝 (M φ)) := by
    refine hML.congr' (Eventually.of_forall fun n=>?_ )
    have he : testIncl A ⊤ (testIncl Y A (χ n))=testIncl Y ⊤ (χ n) := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl hYA,coe_testIncl le_top]
    change M (testIncl Y ⊤ (χ n))=M' (testIncl Y A (χ n))
    rw [show M' (testIncl Y A (χ n))=M (testIncl A ⊤ (testIncl Y A (χ n))) from restrictDist_apply _ _ _,he]
  obtain ⟨r,hr,hP,hQ⟩ := plane_proper_retained_reader_of_projection hh.1 hYA hD hg α hα hαY hHm hHp hGm M' hGp
    φ χ hMass w v hw hwA hv hn (hwb.symm ▸ hPlane) hProper _ hML'
  refine ⟨r,(‖v‖^2).toNNReal,hr,?_,?_⟩
  · have hObs : (fun x : Ω×ℝ=>shift (H x.1) x.2)=
        fun x=>restrictDist A (shift (shift (h x.1) (-h x.1 α)) x.2) := by
      funext x
      simpa only [H,restrictField_eq le_top] using (N21_2.restrict_shift (U:=⊤) (V:=A) le_top (shift (h x.1) (-h x.1 α)) x.2).symm
    have hVal : (fun x : Ω×ℝ=>pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2)=
        fun x=>shift (shift (h x.1) (-h x.1 α)) x.2 φ := by
      funext x
      change h x.1 (φ-mass φ • α)+mass φ*x.2=_
      rw [map_sub,map_smul,shift_apply_window,shift_apply_window]
      ring
    rwa [hObs,hVal] at hP
  · exact hQ

end IGBlueprint.Lib.N22_1
