import MoT.Pf.S01_T1
import MoT.Pf.S01_T13

/-!
# Items 1.6, 1.7 and 1.8 of DMS

The three quoted items of the start of the paper follow from 1.3 and 1.1.
-/

set_option autoImplicit false

open MeasureTheory Set
open MoT.Top

namespace MoT.Pf.S01_Items

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **DMS Proposition 1.6.** The relation is almost surely topologically closed. -/
theorem item_1_6 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Rect T C × Rect T C | matingSetoid T (X · ω) (Y · ω) C p.1 p.2} := by
  filter_upwards [S01_T13.theorem_1_3 hT hX hY hXY] with ω h C hC using (h C hC).1

/-- **DMS Proposition 1.7.** The quotient is almost surely a sphere, and `t ↦ [(t, X t)] = [(t, C - Y t)]`
is a continuous surjection of `[0,T]` onto it. -/
theorem item_1_7 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsTopSphere (Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  filter_upwards [S01_T13.theorem_1_3 hT hX hY hXY] with ω h C hC using (h C hC).2

/-- **DMS Proposition 1.8** (R. L. Moore). -/
theorem item_1_8 (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hproper : ∀ a, {b | r a b} ≠ univ) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  S01_T1.prop_1_1 r hclosed hconn hproper

end MoT.Pf.S01_Items
