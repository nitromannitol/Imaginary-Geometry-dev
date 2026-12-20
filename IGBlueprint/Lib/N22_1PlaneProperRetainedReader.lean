import IGBlueprint.Lib.N22_1PlaneReaderGeneral
import IGBlueprint.Lib.N22_1AmbientReaderGeneral
import IGBlueprint.Lib.N22_1CommonShiftGaussianRetained

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 InteractingSLE.GFF

/-- A common energy projection for the plane and a proper killed
field gives the actual common scalar conditional law at the observed
collar. The harmonic/distributional mean pairing enters only through
its limit along the common collar tests. -/
theorem plane_proper_retained_reader_of_projection {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D A Y : Window} (hYA : Y≤A) (hD : ZBAdmissible D) {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    {H : Ω→Fld A} (hH : Measurable H)
    (hH' : ∀ ω ψ,H ω ψ=pairProc h (pinZeroTest α hα (testIncl A ⊤ ψ)) ω)
    {G : Ξ→Fld A} (hG : Measurable G) (M : Fld A)
    (hG' : ∀ ω ψ,G ω ψ=g ω (testIncl A ⊤ ψ)+M ψ)
    (φ : PlaneTest) (χ : ℕ→Test Y) (hc : ∀ i,mass (χ i)=mass φ)
    (w : Lp ℝ 2 P) (v : gradClosure D (zeroSpace D))
    (hw : w∈gaussSpace (pairProc h) (memLp_pair hh)) (hwA : ∀ ψ : Test A,⟪w,(memLp_pair hh (pinZeroTest α hα (testIncl A ⊤ ψ))).toLp
      (pairProc h (pinZeroTest α hα (testIncl A ⊤ ψ)))⟫=0)
    (hv : ∀ ψ : Test A,⟪ambientVector D (testIncl A ⊤ ψ),v⟫=0)
    (hn : ‖w‖=‖v‖)
    (hPlane : Tendsto (fun i=>(memLp_pair hh (pinZeroTest α hα (testIncl Y ⊤ (χ i)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl Y ⊤ (χ i))))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w)))
    (hProper : Tendsto (fun i=>ambientVector D (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector D φ-v)))
    (m : ℝ) (hM : Tendsto (fun i=>M (testIncl Y A (χ i))) atTop (𝓝 m)) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given (P.prod volume) (fun x=>shift (H x.1) x.2)
        (fun x=>pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2)
        (fun y=>gaussianReal (r (restrictDist Y y)) (‖v‖^2).toNNReal) ∧
      Given Q G (fun ω=>g ω φ+m) (fun y=>gaussianReal (r (restrictDist Y y)) (‖v‖^2).toNNReal) := by
  let χA (i : ℕ) := testIncl Y A (χ i)
  have hχ (i : ℕ) : testIncl A ⊤ (χA i)=testIncl Y ⊤ (χ i) := by
    ext z
    rw [coe_testIncl le_top,coe_testIncl hYA,coe_testIncl le_top]
  have hP' : Tendsto (fun i=>(memLp_pair hh (pinZeroTest α hα (testIncl A ⊤ (χA i)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl A ⊤ (χA i))))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w)) := by
    simp_rw [hχ]
    exact hPlane
  have hG'': Tendsto (fun i=>ambientVector D (testIncl A ⊤ (χA i))) atTop
      (𝓝 (ambientVector D φ-v)) := by simp_rw [hχ];exact hProper
  obtain ⟨X,E,hE,hEI,hEL,hX,hEval⟩ := plane_reader_data_of_orth hh α hα hH' φ χA w hw hwA hP'
  obtain ⟨Z,F,hF,hFI,hFL,hZ,hGval⟩ := ambient_reader_data_of_orth hD hg M hG' φ χA v hv hG''
  rw [hn] at hEL
  have he : ∀ᵐ x∂P.prod (volume:Measure ℝ),
      pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2=X x.1+E x.1+0+mass φ*x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEval] with x hx
    rw [hx,add_zero]
  have hf : (fun ω=>g ω φ+m)=ᵐ[Q] fun ω=>Z ω+F ω+m :=
    hGval.mono (fun _ hx=>congrArg (fun z=>z+m) hx)
  have hX' : TendstoInMeasure P (fun i ω=>restrictDist Y (H ω) (χ i)) atTop X := by
    simpa only [restrictDist_apply] using hX
  have hZ' : TendstoInMeasure Q (fun i ω=>restrictDist Y (G ω) (χ i)-M (χA i)) atTop Z := by
    simpa only [restrictDist_apply] using hZ
  exact common_shifted_conditional_gaussian_retained hYA hH hG χ (mass φ) hc
    (fun _=>0) (fun i=>M (χA i)) 0 m (by simpa using hX') hZ' (by simpa using hM)
    hE hF hEI hFI _ hEL hFL he hf

end IGBlueprint.Lib.N22_1
