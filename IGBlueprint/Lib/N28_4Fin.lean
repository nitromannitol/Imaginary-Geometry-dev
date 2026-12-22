import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.Stm28_4
import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.Stm27_1
import IGBlueprint.Lib.N28_4FinNode

/-!
# Node 28.4: equal angles from distinct seeds

`n28_4_of`: the exact type of the frozen `IGBlueprint.n28_4`, from the exact frozen statements of
27.1, 27.5 and 28.2. Node 28.3 follows from 27.5 and 28.2 (`n28_3_of` in `N28_4FinRkE`). The other
inputs (21.2, 22.1, 23.1, 24.1, 24.4, 24.5 and 26.3) are used as proved.
The companion `traceDimension` is in `N28_4FinTrace` and has no hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint

/-- **Node 28.4** from the frozen 27.1, 27.5 and 28.2. -/
theorem n28_4_of
    (h27_1 : ∀ (k : ℝ), flowing k →
      (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k)
    (h27_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
      (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
      (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
      (_ : flowing k) (_ : IsProbabilityMeasure P)
      (_ : OnSheet P k b p θ h γ O l) (_ : OnSheet P k c q φ g δ O j)
      (T : GatePair → Set HField) (_ : Typical k T),
      ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
        ∀ (m n : ℤ) (s t : ℝ),
          let A := Passage.fromRay b.U l.z (γ x) p θ m
          let B := Passage.fromRay c.U j.z (δ x) q φ n
          A.freshAt B s t → A.pos s ∈ points O →
          l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
            LocalRule k T (l.field O p (h x)) A B s t)
    (h28_2 : ∀ (p : Seed), p.good → p.q < 4 → p.ρ < avoid p.q →
      representsReturns p ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
        (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
        RayFamily b p P (fun _ => 0) θ h γ →
        ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.over O →
        ∀ T, Typical p.q T →
        ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
          let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
          let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
          a.pairedAt c s t → a.pos s ∈ points O →
          l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
            LocalRule p.q T (l.field O p (h x)) a c s t)
    {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ)
    (b : Background) (P : Measure Ω) (z : ι → ℂ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hf : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    Recovers P h Z ∧
    (b.U = ⊤ →
      (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      (denseList b.U z → Recovers P Z h)) :=
  ⟨clause_one @h27_5 h28_2 hf, fun hU => ⟨clause_two h27_1 @h27_5 h28_2 hf hU, clause_three hf hU⟩⟩

/-- The conclusion and the hypotheses are the frozen statements. -/
theorem n28_4_of_frozen (h27_1 : IGBlueprint.Lib.Stm.n27_1) (h27_5 : IGBlueprint.Lib.Stm.n27_5)
    (h28_2 : IGBlueprint.Lib.Stm.n28_2) : IGBlueprint.Lib.Stm.n28_4 :=
  @n28_4_of h27_1 h27_5 h28_2

end IGBlueprint.Lib.N28_4Fin
