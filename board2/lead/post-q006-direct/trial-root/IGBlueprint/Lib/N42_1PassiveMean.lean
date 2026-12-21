import IGBlueprint.Lib.N42_1RefinedMean
import IGBlueprint.Lib.N42_1ComponentExtend
import IGBlueprint.Lib.N42_1GaussianProcess
import IGBlueprint.Lib.N42_1HarmonicUnion
import Mathlib.Probability.ConditionalExpectation

/-! The old passive component keeps its conditional mean under any
active-only observation. This applies simultaneously to its harmonic
Laplacian tests and gives harmonicity on the new full complement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PassiveMean

open InteractingSLE InteractingSLE.LocalSets LQGMetric.MarkovZB LQGMetric.MarkovAsm
open N42_1ComponentExtend N42_1GaussianProcess N42_1HarmonicUnion

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)
  {C D : Window} (hCH : C ≤ hWin) (hDH : D ≤ hWin)
  (hdis : Disjoint (points C) (points D))
  (h : ∀ φ : HTest, P.map (fun g => g φ) =
    gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)

include hCH hDH hdis h

set_option maxHeartbeats 2000000

/-- Centered passive evaluations have conditional mean zero after refining
any part of the record that depends only on the old active field. -/
theorem passive_mean_zero {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {φ : HTest} (hφ : tsupport (φ:ℂ→ℝ) ⊆ points D) :
    P[fun g => g φ-M φ|G] =ᵐ[P] fun _ => 0 := by
  let Y (g : HField) := g φ-M φ
  let A := observed (restrictField (U:=hWin) C)
  let B := observed Y
  have hAm : A ≤ DistOn.measurableSpace hWin := (N25_2.measurable_restrictField hCH).comap_le
  have hYm : @Measurable HField ℝ (DistOn.measurableSpace hWin) _ Y := (measurable_distOn_apply φ).sub_const _
  have hind : Indep B A P :=
    (indep_passive_scalar hCH D.isOpen hDH hdis M h measurable_id hφ).symm
  obtain ⟨_,h0,_⟩ := centered_moments M (C.isOpen.union D.isOpen) (union_subset hCH hDH) h φ
  have he := condExp_indep_eq hYm.comap_le (hG.trans hAm) (comap_measurable Y).stronglyMeasurable
    (indep_of_indep_of_le_right hind hG)
  simpa only [Y,h0] using he

/-- In the refined ambient conditional mean, every passive Laplacian
test still vanishes. The whole old passive domain is harmonic. -/
theorem harmonic_passive {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {M' : HField → HField} (hMD : IsHarmonicDistOn M (points D))
    (hM' : ∀ φ : HTest, (fun g => M' g φ) =ᵐ[P]
      fun g => M φ+P[fun f => f φ-M φ|G] g) :
    ∀ᵐ g ∂P, IsHarmonicDistOn (M' g) (points D) := by
  have hzero (j : ℕ × ℕ) : ∀ᵐ g ∂P, M' g (lapTest D (toZs (distGen D j))) = 0 := by
    let f := toZs (distGen D j)
    let φ := lapTest D f
    have hφ : tsupport (φ:ℂ→ℝ) ⊆ points D :=
      (tsupport_lapTest_subset hDH f).trans f.2.2.2
    have hz := IsHarmonicDistOn.apply_lapTest_eq_zero D.isOpen hMD hDH subset_rfl f
    filter_upwards [hM' φ,passive_mean_zero M hCH hDH hdis h hG hφ] with g hg hp
    rw [hg,hp,add_zero]
    exact hz
  filter_upwards [ae_all_iff.2 hzero] with g hg
  exact isHarmonicDistOn_of_lapTest hDH hg

/-- Once the active conditional mean is harmonic on its new trace
complement, the ambient conditional mean is harmonic on the whole
refined complement. -/
theorem harmonic_refined {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {M' : HField → HField} (hMD : IsHarmonicDistOn M (points D))
    (hM' : ∀ φ : HTest, (fun g => M' g φ) =ᵐ[P]
      fun g => M φ+P[fun f => f φ-M φ|G] g)
    {V : HField → Set ℂ}
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C ∧ IsHarmonicDistOn (M' g) (V g)) :
    ∀ᵐ g ∂P, IsHarmonicDistOn (M' g) (V g∪points D) := by
  filter_upwards [hV,harmonic_passive M hCH hDH hdis h hG hMD hM'] with g hg hd
  exact harmonic_union (C := ⟨V g,hg.1⟩) (D := D) (hdis.mono_left hg.2.1) hg.2.2 hd

end IGBlueprint.Lib.N42_1PassiveMean

#print axioms IGBlueprint.Lib.N42_1PassiveMean.passive_mean_zero
#print axioms IGBlueprint.Lib.N42_1PassiveMean.harmonic_passive
#print axioms IGBlueprint.Lib.N42_1PassiveMean.harmonic_refined
