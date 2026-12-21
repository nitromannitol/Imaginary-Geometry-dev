import IGBlueprint.RegularStarts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def OffRay.allowedCrossings (a : OffRay) (p : Seed) :=
  (∀ z ∈ a.passage.selfCrossings, ∃ j : ℤ, j ≠ 0 ∧
    a.u z.1 = deck j (a.u z.2) ∧ |(j : ℝ)| * p.r < period p.q) ∧
  (0 ≤ p.A → a.passage.selfCrossings = ∅)

/-- 29.12. u fixes the logarithm at the regular start, v the added
ordinary height there. The source is at zero. -/
theorem n29_12 (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hw : Complex.exp u ∈ points b.U) :
    let F := offGraph b p u v
    OffGraph b p u v F ∧
    (∀ᵐ h ∂b.law, (F h).allowedCrossings p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
      (θ : ℝ) (γ : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
      RaySample b p P 0 θ h γ →
        ∀ᵐ x ∂P, let a := Passage.fromRay b.U 0 (γ x) p θ
          a.selfCrossings = ∅ ∧
          (a.crossPairs (F (h x)).passage).encard ≤ ((2+⌈period p.q/p.r⌉₊ : ℕ) : ℕ∞) := by
  sorry

def crossingBound (k α : ℝ) :=
  let J := ⌈(2*lam k - π*chi k)/period k⌉₊
  let M := ⌈period k/(fullTurn*(chi k+α))⌉₊
  2*M*(M-1)*(J+1+M) + Nat.choose (M+1) 2*(1+6*(J+1))

/-- 29.13. The proof supplies this explicit deterministic bound.
The logarithmic insertion, start, lift and domain are unrestricted. -/
theorem n29_13 (k α : ℝ) (hk : flowing k) (ha : -chi k < α) :
    ∀ (β : ℝ) (b : Background) (u : ℂ) (v : ℝ),
      let p := Seed.flow k α β
      b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
        ∀ᵐ h ∂b.law,
          (offGraph b p u v h).passage.selfCrossings.encard ≤ (crossingBound k α : ℕ∞) := by
  sorry

end IGBlueprint
