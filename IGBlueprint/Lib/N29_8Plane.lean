import IGBlueprint.Lib.N29_8PlaneAsm
import IGBlueprint.Lib.N29_8PlaneHas

/-!
# Node 29.8, from the plane to the fibres over the first ray and back

`plane_graphs`: `PlaneGraphs` from `Banks` and `FibreGraph`, from the frozen statements of nodes 27.5 and 28.2.
`plane_graphs_all`: the same with `banks` and `fibre_graph` put in.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib

/-- **From the plane to the fibres over the first ray and back**, from the frozen statements of nodes 27.5 and 28.2. -/
theorem plane_graphs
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
            LocalRule p.q T (l.field O p (h x)) a c s t) :
    N29_8Fin.Banks → N29_8Fin.FibreGraph → N29_8Fin.PlaneGraphs :=
  plane_graphs_code hasCode h27_5 h28_2

/-- **The graph statement in the plane**, from the frozen statements of nodes 27.5 and 28.2. -/
theorem plane_graphs_all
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
            LocalRule p.q T (l.field O p (h x)) a c s t) :
    N29_8Fin.PlaneGraphs :=
  plane_graphs h27_5 h28_2 N29_8Fin.banks N29_8Fib.fibre_graph

end IGBlueprint.Lib.N29_8Plane
