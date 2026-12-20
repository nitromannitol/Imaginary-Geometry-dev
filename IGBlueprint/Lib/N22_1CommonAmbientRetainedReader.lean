import IGBlueprint.Lib.N22_1AmbientReaderGeneral
import IGBlueprint.Lib.N22_1CommonGaussianRetained

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.GFF

/-- Two intrinsic killed Gaussian fields with common collar projection
tests, equal residual variances and a convergent tested mean difference
have exactly the same conditional scalar Gaussian kernel. -/
theorem common_ambient_retained_reader_of_projection {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {V D A Y : Window} (hYA : Y≤A) (hV : ZBAdmissible V) (hD : ZBAdmissible D)
    {h : Ω→PlaneField} (hh : IsZBGFFExtOn V ⊤ h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {H : Ω→Fld A} (hH : Measurable H) (M : Fld A)
    (hH' : ∀ ω ψ,H ω ψ=h ω (testIncl A ⊤ ψ)+M ψ)
    {G : Ξ→Fld A} (hG : Measurable G) (N : Fld A)
    (hG' : ∀ ω ψ,G ω ψ=g ω (testIncl A ⊤ ψ)+N ψ)
    (φ : PlaneTest) (χ : ℕ→Test Y)
    (w : gradClosure V (zeroSpace V)) (v : gradClosure D (zeroSpace D))
    (hw : ∀ ψ : Test A,⟪ambientVector V (testIncl A ⊤ ψ),w⟫=0)
    (hv : ∀ ψ : Test A,⟪ambientVector D (testIncl A ⊤ ψ),v⟫=0)
    (hn : ‖w‖=‖v‖)
    (hW : Tendsto (fun i=>ambientVector V (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector V φ-w)))
    (hV' : Tendsto (fun i=>ambientVector D (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector D φ-v)))
    (m n : ℝ) (hM : Tendsto (fun i=>N (testIncl Y A (χ i))-M (testIncl Y A (χ i))) atTop (𝓝 (n-m))) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given P H (fun ω=>h ω φ+m) (fun y=>gaussianReal (r (restrictDist Y y)) (‖v‖^2).toNNReal) ∧
      Given Q G (fun ω=>g ω φ+n) (fun y=>gaussianReal (r (restrictDist Y y)) (‖v‖^2).toNNReal) := by
  let χA (i : ℕ) := testIncl Y A (χ i)
  have hχ (i : ℕ) : testIncl A ⊤ (χA i)=testIncl Y ⊤ (χ i) := by
    ext z
    rw [coe_testIncl le_top,coe_testIncl hYA,coe_testIncl le_top]
  have hW' : Tendsto (fun i=>ambientVector V (testIncl A ⊤ (χA i))) atTop
      (𝓝 (ambientVector V φ-w)) := by simp_rw [hχ];exact hW
  have hV'' : Tendsto (fun i=>ambientVector D (testIncl A ⊤ (χA i))) atTop
      (𝓝 (ambientVector D φ-v)) := by simp_rw [hχ];exact hV'
  obtain ⟨X,E,hE,hEI,hEL,hX,hEval⟩ := ambient_reader_data_of_orth hV hh M hH' φ χA w hw hW'
  obtain ⟨Z,F,hF,hFI,hFL,hZ,hGval⟩ := ambient_reader_data_of_orth hD hg N hG' φ χA v hv hV''
  rw [hn] at hEL
  have hX' : TendstoInMeasure P (fun i ω=>restrictDist Y (H ω) (χ i)-M (χA i)) atTop X := by
    simpa only [restrictDist_apply] using hX
  have hZ' : TendstoInMeasure Q (fun i ω=>restrictDist Y (G ω) (χ i)-N (χA i)) atTop Z := by
    simpa only [restrictDist_apply] using hZ
  exact common_conditional_gaussian_retained_reader (restrictDist Y) (measurable_restrictDist Y)
    hH hG (fun i=>measurable_distOn_apply (χ i))
    (fun i=>M (χA i)) (fun i=>N (χA i)) m n hX' hZ' hM hE hF hEI hFI _ hEL hFL
    (hEval.mono fun _ hx=>congrArg (fun z=>z+m) hx) (hGval.mono fun _ hx=>congrArg (fun z=>z+n) hx)

end IGBlueprint.Lib.N22_1
