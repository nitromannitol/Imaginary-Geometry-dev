import IGBlueprint.Fields
import LQGMetric.Papers.GM.S2.SpatialIndepZB

/-! The conditional Dirichlet covariance splits across the active component
and the sealed open components, even for ambient tests meeting the trace. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Set QuantumZipper QuantumZipper.K3

namespace IGBlueprint.Lib.N4_1

private theorem dualCov_union {D E : Set ℂ} (hD : IsOpen D) (hE : IsOpen E)
    (hdis : Disjoint D E) (hDH : D ⊆ H) (hEH : E ⊆ H)
    {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    dualCov (D ∪ E) (zeroSpace (D ∪ E)) μ ν =
      dualCov D (zeroSpace D) μ ν + dualCov E (zeroSpace E) μ ν := by
  have finite {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {η : Measure ℂ}
      (hη : IsAdmissibleH η) : dualNormSq A (zeroSpace A) η < ⊤ :=
    (dualNormSq_zeroSpace_mono hA hAH).trans_lt (isAdmissibleDual_H_of_isAdmissibleH hη).2.2
  unfold dualCov
  rw [dualNormSq_union_of_disjoint hD hE hdis, dualNormSq_union_of_disjoint hD hE hdis,
    dualNormSq_union_of_disjoint hD hE hdis,
    ENNReal.toReal_add (finite hD hDH (isAdmissibleH_add hμ hν)).ne (finite hE hEH (isAdmissibleH_add hμ hν)).ne,
    ENNReal.toReal_add (finite hD hDH hμ).ne (finite hE hEH hμ).ne,
    ENNReal.toReal_add (finite hD hDH hν).ne (finite hE hEH hν).ne]
  ring

/-- The whole ambient Green form is the sum of the two Green forms.
There is no regularity or zero-area requirement on their separating set. -/
theorem greenCov_split_ambient {D E : Set ℂ} (hD : IsOpen D) (hE : IsOpen E)
    (hdis : Disjoint D E) (hDH : D ⊆ H) (hEH : E ⊆ H) (φ ψ : HTest) :
    greenCov (D ∪ E) φ ψ = greenCov D φ ψ + greenCov E φ ψ := by
  have plus (ξ : HTest) : IsAdmissibleH (testMeasPos ξ) :=
    isAdmissibleH_testMeasPos_of ξ.continuous ξ.hasCompactSupport
      (ξ.tsupport_subset.trans H_subset_Hbar_K3)
  have minus (ξ : HTest) : IsAdmissibleH (testMeasNeg ξ) :=
    isAdmissibleH_testMeasNeg_of ξ.continuous ξ.hasCompactSupport
      (ξ.tsupport_subset.trans H_subset_Hbar_K3)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_union hD hE hdis hDH hEH (plus φ) (plus ψ),
    dualCov_union hD hE hdis hDH hEH (plus φ) (minus ψ),
    dualCov_union hD hE hdis hDH hEH (minus φ) (plus ψ),
    dualCov_union hD hE hdis hDH hEH (minus φ) (minus ψ)]
  ring

end IGBlueprint.Lib.N4_1
