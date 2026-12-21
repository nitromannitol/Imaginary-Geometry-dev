import IGBlueprint.Lib.N42_1ComponentMoments

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ComponentExtend

open QuantumZipper N42_1ComponentCutoff N42_1CharLimit

set_option maxHeartbeats 6000000

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField) {O : Set ℂ}

/-- The test approximation error is exactly its centered difference, so the
Gaussian L¹ estimate applies directly to the actual scalar pairings. -/
theorem component_L1 (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov O φ φ).toNNReal)
    (φ : HTest) (ψ : ℕ → HTest)
    (hlim : Tendsto (fun n => greenCov O (ψ n-φ) (ψ n-φ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ g : HField, ‖(g (ψ n)-M (ψ n))-(g φ-M φ)‖ ∂P) atTop (𝓝 0) := by
  have hL := centered_L1 M hO hOH h hlim
  apply hL.congr
  intro n
  apply integral_congr_ae
  apply ae_of_all
  intro g
  congr 1
  simp only [map_sub]
  ring

/-- The full conditional characteristic law over a refined record follows
from the law on all pairs of tests supported in the old active and
passive open pieces, with their exact Green covariance after the step. -/
theorem all_ambient_tests (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D))
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)
    {G : MeasurableSpace HField} {V : HField → Set ℂ}
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C∪points D)
    (hpair : ∀ (a b : HTest), tsupport (a:ℂ→ℝ) ⊆ points C → tsupport (b:ℂ→ℝ) ⊆ points D →
      letI := DistOn.measurableSpace hWin
      P[fun g => cis (g (a+b)-M (a+b)) | G] =ᵐ[P] fun g =>
      charGaussian (P[fun g' => g' (a+b)-M (a+b)|G] g) (greenCov (V g) (a+b) (a+b))) :
    letI := DistOn.measurableSpace hWin
    ∀ φ : HTest, P[fun g => cis (g φ-M φ)|G] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|G] g) (greenCov (V g) φ φ) := by
  letI := DistOn.measurableSpace hWin
  intro φ
  obtain ⟨a,b,ha,hb,hcut⟩ := exists_component_tests C D hCH hDH hdis φ
  have hO := C.isOpen.union D.isOpen
  have hOH := union_subset hCH hDH
  have hInt (ψ : HTest) : Integrable (fun g : HField => g ψ-M ψ) P :=
    (centered_moments M hO hOH h ψ).1.integrable one_le_two
  let X (g : HField) : ℝ := g φ-M φ
  let Xn (n : ℕ) (g : HField) : ℝ := g (a n+b n)-M (a n+b n)
  let V0 (g : HField) : ℝ := greenCov (V g) φ φ
  let Vn (n : ℕ) (g : HField) : ℝ := greenCov (V g) (a n+b n) (a n+b n)
  have hX : Integrable X P := hInt φ
  have hXn (n : ℕ) : Integrable (Xn n) P := hInt (a n+b n)
  have hlim : Tendsto (fun n=>∫ g,‖Xn n g-X g‖ ∂P) atTop (𝓝 0) :=
    component_L1 M hO hOH h φ (fun n=>a n+b n) (hcut _ hO subset_rfl).1
  have hvlim : ∀ᵐ g ∂P,Tendsto (fun n=>Vn n g) atTop (𝓝 (V0 g)) :=
    hV.mono fun g hg=>(hcut (V g) hg.1 hg.2).2
  have hχ (n : ℕ) : P[fun g=>cis (Xn n g)|G]=ᵐ[P] fun g=>charGaussian (P[Xn n|G] g) (Vn n g) :=
    hpair _ _ (ha n) (hb n)
  exact condExp_char_limit (mΩ:=DistOn.measurableSpace hWin) (P:=P) (G:=G)
    (X:=X) (Xn:=Xn) (V:=V0) (Vn:=Vn) hX hXn hlim hvlim hχ

end IGBlueprint.Lib.N42_1ComponentExtend

#print axioms IGBlueprint.Lib.N42_1ComponentExtend.component_L1
#print axioms IGBlueprint.Lib.N42_1ComponentExtend.all_ambient_tests
