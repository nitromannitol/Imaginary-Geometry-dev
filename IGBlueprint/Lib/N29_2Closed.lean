import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_2ClosedE

/-!
# Nodes 29.1 and 29.2 from 27.5 and 28.2 only

The library proofs of the two nodes, with the proved versions of all other inputs
(`N29_2ClosedA` to `N29_2ClosedE`). The hypotheses are the exact frozen 27.5 and 28.2, the
conclusions are the exact frozen 29.1 and 29.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_2Closed
open IGBlueprint

/-- **Node 29.1** from the frozen 27.5 and 28.2. -/
theorem n29_1_of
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
    {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1)) :=
  ae_ordering_of_sublinear @h27_5 h28_2 hp hk hg ha hb hc

/-- **Node 29.2** from the frozen 27.5 and 28.2. -/
theorem n29_2_of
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
    {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      (a 0).between (b 0) (a 1) :=
  ae_indexed_ordering @h27_5 h28_2 hp hk hg hd

end IGBlueprint.Lib.N29_2Closed
