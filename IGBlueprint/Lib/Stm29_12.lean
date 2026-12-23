import IGBlueprint.S29OffData
import IGBlueprint.RegularStarts

/-! The statement of node 29.12 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.12. -/
abbrev n29_12 : Prop :=
  ∀ (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hw : Complex.exp u ∈ points b.U),
    let F := offGraph b p u v
    OffGraph b p u v F ∧
    (∀ᵐ h ∂b.law, (F h).allowedCrossings p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
      (θ : ℝ) (γ : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
      RaySample b p P 0 θ h γ →
        ∀ᵐ x ∂P, let a := Passage.fromRay b.U 0 (γ x) p θ
          a.selfCrossings = ∅ ∧
          (a.crossPairs (F (h x)).passage).encard ≤ ((2+⌈period p.q/p.r⌉₊ : ℕ) : ℕ∞)

end IGBlueprint.Lib.Stm
