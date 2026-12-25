import MoT.Pf.S01_D4
import MoT.Pf.S01_E1
import MoT.Pf.S01_E5
import MoT.Pf.S01_E6

/-!
# Theorem 1.3 for two independent Brownian excursions

Almost surely the two paths are a good pair, and the conclusion holds for every good pair.
-/

open MeasureTheory ProbabilityTheory Set MoT.Top

namespace MoT.Pf.S01_T13

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **Theorem 1.3** (DMS 1.6 and 1.7). For two independent Brownian excursions, almost surely, for
every admissible height `C`, the mating relation is closed, the quotient is a sphere, and there is a
continuous surjection of `[0,T]` onto it which sends `t` to the class of `(t, X t)` and of
`(t, C - Y t)`. -/
theorem theorem_1_3 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Rect T C × Rect T C | matingSetoid T (X · ω) (Y · ω) C p.1 p.2} ∧
      IsTopSphere (Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  filter_upwards [hX.continuousOn, hY.continuousOn, MoT.Pf.S01_E1.excursion_pos hT hX,
    MoT.Pf.S01_E1.excursion_pos hT hY, MoT.Pf.S01_E5.no_common_oneSidedMin hT hX hY hXY,
    MoT.Pf.S01_E6.at_most_three hT hX, MoT.Pf.S01_E6.at_most_three hT hY]
    with ω h1 h2 h3 h4 h5 h6 h7 C hC
  exact MoT.Pf.S01_D4.GoodPair.theorem_1_3
    ⟨hT, h1, h2, h3.1, h3.2.1, h4.1, h4.2.1, h3.2.2, h4.2.2, h5, h6, h7⟩ hC

end MoT.Pf.S01_T13
