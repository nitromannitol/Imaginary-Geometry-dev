import IGBlueprint.S44OrderData
import IGBlueprint.HighOrder
import IGBlueprint.Lib.N44_1Fin
import IGBlueprint.Lib.N44_2Fin
import IGBlueprint.S35Targets
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N44_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 44.1. The filling is in the original forward chart. The order of
any prescribed dense family fixes the entire physical area path. -/
theorem n44_1 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : highConclusion K w U f := by
  exact Lib.N44_1Fin.n44_1 K w U a b f hK hw hb hf

/-- 44.2. Each target can have its own null set. -/
theorem n44_2 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    highProjections K w U f ∧ highConclusion K w U f ∧
      highProjections K (w.complement K) U (f ∘ exchange) := by
  exact (Lib.N44_2Fin.n44_2_of n25_6 n35_3) K w U a b f hK hw hb hf

/-- 44.3. The complementary interval includes both endpoints.
Jordan assertions transport under the closed Jordan chart f. -/
theorem n44_3 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    let B := fun j F => highConclusion K j U F ∧ highProjections K j U F ∧
      ∀ z ∈ H, ∀ᵐ h ∂j.field K, betweenArms K j z h
    B w f ∧ B (w.complement K) (f ∘ exchange) := by
  exact (Lib.N44_3Fin.n44_3_of n25_6 n44_2) K w U a b f hK hw hn hb hf

end IGBlueprint
