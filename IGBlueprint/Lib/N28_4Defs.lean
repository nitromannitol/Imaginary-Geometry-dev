import IGBlueprint.S28GraphData
import IGBlueprint.Capacity

/-!
# Node 28.4: shared definitions

The pair statement (`Permanent`, `PairLaw`) and the measurable tail classes (`Classes`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

/-- A common piece forces a common tail, and a common tail gives the full coalescence. -/
def Permanent (k θ : ℝ) (z w : ℂ) (X Y : Ray) : Prop :=
  let a := Passage.ray ⊤ z X k θ
  let b := Passage.ray ⊤ w Y k θ
  let c := Ray.limitPath ⊤ z X
  let d := Ray.limitPath ⊤ w Y
  (a.shared b → c.sameTail d) ∧
    (c.sameTail d → coalesce k θ z w X Y)

/-- `Permanent` for every two samples with distinct seeds and one field, in the plane. -/
def PairLaw (k θ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U), b.fits (.flow k 0 0) → b.U = ⊤ →
    IsProbabilityMeasure P → HasLawOn P h b.law →
    ∀ (z w : ℂ) (X Y : Ω → Ray), z ≠ w →
      RaySample b (.flow k 0 0) P z θ h X →
      RaySample b (.flow k 0 0) P w θ h Y →
      ∀ᵐ x ∂P, Permanent k θ z w (X x) (Y x)

/-- Borel labels of the seeds which record equality of tails, with a disagreement probability
which is constant along lines. -/
def Classes (k θ : ℝ) (b : Background)
    (L : ℂ → Fld b.U → ℕ) : Prop :=
  (∀ z, Measurable (L z)) ∧
  (∀ z w : ℂ, z ≠ w → ∀ r s : ℝ, r < s →
    b.law {f | L (z + (r : ℂ) * (w-z)) f ≠ L (z + (s : ℂ) * (w-z)) f} =
      b.law {f | L z f ≠ L w f}) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
    IsProbabilityMeasure P → HasLawOn P h b.law →
    ∀ (z w : ℂ) (X Y : Ω → Ray), z ≠ w →
      RaySample b (.flow k 0 0) P z θ h X →
      RaySample b (.flow k 0 0) P w θ h Y →
      ∀ᵐ x ∂P, L z (h x) = L w (h x) ↔
        (Ray.limitPath ⊤ z (X x)).sameTail (Ray.limitPath ⊤ w (Y x))

end IGBlueprint.Lib.N28_4
