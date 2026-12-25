import MoT.Pf.S01_D0
import MoT.Pf.S01_E1
import MoT.Pf.S01_E5
import MoT.Pf.S01_E6

/-!
# Lemma 1.2

The nodes of the probability part (the excursions are positive inside, have no common one-sided
minimum, and take a level which bounds them below on an interval at most three times) give a good
pair almost surely, and Lemma 1.2 holds for a good pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set MoT.Top

namespace MoT.Pf.S01_T2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- Two independent Brownian excursions are almost surely a good pair. -/
theorem ae_goodPair (hT : 0 < T) (hX : IsBrownianExcursion T X P)
    (hY : IsBrownianExcursion T Y P) (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, GoodPair T (X · ω) (Y · ω) := by
  filter_upwards [hX.continuousOn, hY.continuousOn, MoT.Pf.S01_E1.excursion_pos hT hX,
    MoT.Pf.S01_E1.excursion_pos hT hY, MoT.Pf.S01_E5.no_common_oneSidedMin hT hX hY hXY,
    MoT.Pf.S01_E6.at_most_three hT hX, MoT.Pf.S01_E6.at_most_three hT hY] with ω h1 h2 h3 h4 h5 h6 h7
  exact ⟨hT, h1, h2, h3.1, h3.2.1, h4.1, h4.2.1, h3.2.2, h4.2.2, h5, h6, h7⟩

/-- **Lemma 1.2.** For two independent Brownian excursions, almost surely, for every admissible height
`C`: no `V_t` with `0 < t < T` has both ends on nondegenerate horizontal segments; and a nondegenerate
horizontal segment at an interior height (maximal or not) touches at most three verticals. -/
theorem lemma_1_2 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      (∀ t ∈ Ioo 0 T,
        ¬ ((∃ a b h, a < b ∧ LowerHoriz T (X · ω) a b h ∧ (t, X t ω) ∈ hseg a b h) ∧
          (∃ a b h, a < b ∧ UpperHoriz T (Y · ω) C a b h ∧ (t, C - Y t ω) ∈ hseg a b h))) ∧
      ∀ a b h, a < b → 0 < h → h < C →
        (LowerHoriz T (X · ω) a b h ∨ UpperHoriz T (Y · ω) C a b h) →
        {t ∈ Icc 0 T | (vert (X · ω) (Y · ω) C t ∩ hseg a b h).Nonempty}.encard ≤ 3 := by
  filter_upwards [ae_goodPair hT hX hY hXY] with ω h C hC using
    MoT.Pf.S01_D0.GoodPair.lemma_1_2 h hC

end MoT.Pf.S01_T2
