import IGBlueprint.QScratch.BlockQ2
import InteractingSLE.Foundations.Harmonic.PoissonH

/-! Node 78.1, the held mean: the cut term. The same text as `EdgeExtMain`, over the copy of the annulus records which the drafts use. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The height made to take the values of the disk angle on the outer edge: `im w` plus the Poisson integral, in the
half plane `re w < modulus`, of the periodic part of the edge angle. It gains the same turns as `im (diskLift w)` and
has the same limits on the outer edge, but it stays at a bounded distance from `im w` everywhere. -/
def AnnularCut.edgeExt (I : AnnularCut) (w : ℂ) : ℝ :=
  w.im + ∫ u : ℝ, InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u * (I.edgeAngle u - u)

namespace E3

theorem edgeExt_deck (I : AnnularCut) (hI : I.marked) (n : ℤ) (w : ℂ) (hw : w.re < I.modulus) :
    I.edgeExt (deck n w) = I.edgeExt w + fullTurn * n := by
  sorry

theorem edgeExt_harmonic (I : AnnularCut) (hI : I.marked) :
    Harmonic {w : ℂ | w.re < I.modulus} I.edgeExt ∧
      ∃ C : ℝ, ∀ w : ℂ, w.re < I.modulus → |I.edgeExt w - w.im| ≤ C := by
  sorry

theorem edgeExt_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.edgeExt (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.edgeAngle y)) ∧
      Tendsto (fun w => (I.diskLift w).im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (I.edgeAngle y)) := by
  sorry

theorem diskTurn_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
  sorry

end E3
end IGBlueprint
