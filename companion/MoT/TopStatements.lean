import MoT.Pf.S01_Items
import MoT.Pf.S01_T2

/-!
# Section 1 of the text (1.1, 1.2, 1.3) and DMS 1.6, 1.7, 1.8

The items `item_1_6`, `item_1_7`,
`item_1_8` are DMS's statements and follow from them in one line each.
-/

open MeasureTheory ProbabilityTheory Set

namespace MoT.Top

/-- **Proposition 1.1** (Moore; DMS 1.8). For a closed equivalence relation on the sphere with
connected classes, none of them the whole sphere, the quotient is a sphere if and only if every class
has connected complement. -/
theorem prop_1_1 (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hproper : ∀ a, {b | r a b} ≠ univ) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  MoT.Pf.S01_Items.item_1_8 r hclosed hconn hproper

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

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
        {t ∈ Icc 0 T | (vert (X · ω) (Y · ω) C t ∩ hseg a b h).Nonempty}.encard ≤ 3 :=
  MoT.Pf.S01_T2.lemma_1_2 hT hX hY hXY

/-- **Theorem 1.3** (DMS 1.6 and 1.7). For two independent Brownian excursions, almost surely, for
every `C` greater than the maximum of `X + Y`: the relation `∼` is closed, its quotient is a sphere,
and there is a continuous surjection of `[0,T]` onto the quotient which sends `t` to the class of
`(t, X t)` and of `(t, C - Y t)`, that is, to the image of `V_t`. -/
theorem theorem_1_3 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Rect T C × Rect T C | matingSetoid T (X · ω) (Y · ω) C p.1 p.2} ∧
      IsTopSphere (Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ :=
  MoT.Pf.S01_T13.theorem_1_3 hT hX hY hXY

/-- **DMS Proposition 1.6.** The relation is almost surely topologically closed. -/
theorem item_1_6 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Rect T C × Rect T C | matingSetoid T (X · ω) (Y · ω) C p.1 p.2} := by
  filter_upwards [MoT.Pf.S01_T13.theorem_1_3 hT hX hY hXY] with ω h C hC using (h C hC).1

/-- **DMS Proposition 1.7.** The quotient is almost surely a sphere, and `t ↦ [(t, X t)] = [(t, C - Y t)]`
is a continuous surjection of `[0,T]` onto it. -/
theorem item_1_7 (hT : 0 < T) (hX : IsBrownianExcursion T X P) (hY : IsBrownianExcursion T Y P)
    (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsTopSphere (Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  filter_upwards [MoT.Pf.S01_T13.theorem_1_3 hT hX hY hXY] with ω h C hC using (h C hC).2

/-- **DMS Proposition 1.8** (R. L. Moore). -/
theorem item_1_8 (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hproper : ∀ a, {b | r a b} ≠ univ) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  MoT.Pf.S01_Items.item_1_8 r hclosed hconn hproper

end MoT.Top
