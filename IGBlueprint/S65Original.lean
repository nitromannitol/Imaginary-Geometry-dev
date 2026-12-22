import IGBlueprint.S65OriginalData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 65.1. Retain a positive cut of the forward perimeter
and a two-sided observation of the original visit. -/
theorem n65_1 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ e : Side, ∀ t ∈ (d.rootedArm e).lapContacts ∩ Iio (d.beforeFoot e),
        coverOut u (d.up ((d.rootedArm e).run t)) ∈ range realPt → d.parentWitness e t := by
  sorry

/-- 65.2. Compare the two occurrences in the same increasing lift. -/
theorem n65_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).genuineSheets := by
  sorry

/-- 65.3. One original representative crosses each attachment. -/
theorem n65_3 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).originalPassages := by
  sorry

/-- 65.4. Local observations use the physical field and the
original marked word rather than just the projected trace. -/
theorem n65_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    (∀ᵐ g ∂w.field K, (fusedAt K w g u).actualParentBanks) ∧
    ∀ (U : Window) s, pt (-u⁻¹) ∈ onSphere U →
      Recovers (w.field K) (fun g => restrictField U (centeredOut (dual K) g))
        (parentExitCode K w u s U) := by
  sorry

end IGBlueprint
