import IGBlueprint.S63GraphsData
import IGBlueprint.Lib.N63_4Fin
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N63_3Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N63_7Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan
import IGBlueprint.S48Block
import IGBlueprint.S48Closing
import IGBlueprint.S48Concat
import IGBlueprint.S62Witness
import IGBlueprint.S63End

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 63.3. In the narrower variance interval the landing
integer can require several returns to the same point. -/
theorem n63_3 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    liftedGeometry K .bare u ∧ ∀ s, byReturns K .bare u s ∧
    (6 ≤ K → ∀ᵐ g ∂Word.bare.field K,
      (outwardArrival K .bare u (s.θ+π) g).index = s.select 1 0) := by
  exact (Lib.N63_3Fin.n63_3_of n25_6 ⟨n34_2,n34_3,n34_4,n35_3,n36_2,n48_1,n48_3,n48_4⟩ (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n62_6) K u hK hu

/-- 63.4. Angle 2 is a strict letter in physical coordinates. -/
theorem n63_4 :
    0 < Word.bare.field 5 {g | noDirectCorner (π/2) g} ∧
    0 < Word.bare.field 5 {g | noDirectCorner 2 g} := by
  exact (Lib.N63_4Fin.n63_4_of n35_3)

/-- 63.7. The first representative in 62.3 and the native
one here differ by a period on every interval simultaneously. -/
theorem n63_7 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h) ∧
    (∀ s : Side, ∀ u ∈ H, ∀ e, byReturns K (s.rootWord K) u e) ∧
    (∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s => rootReturns K s Complex.I)) ∧
    ∀ (k c : ℝ) (n m : ℤ), k = dual K →
      genuineJump k (c+m*period k) (n+m) = genuineJump k c n := by
  exact (Lib.N63_7Fin.n63_7_of n25_6 n35_3 n63_3 n63_6) K hK

end IGBlueprint
