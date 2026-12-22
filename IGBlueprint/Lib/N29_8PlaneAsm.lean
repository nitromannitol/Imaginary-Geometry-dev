import IGBlueprint.Lib.N29_8PlaneBack
import IGBlueprint.Lib.N29_8FibGraph
import IGBlueprint.Lib.N29_8FinLens
import IGBlueprint.Lib.N29_8FinBnk
import IGBlueprint.Lib.N29_5Closed

/-!
# Node 29.8, from the plane to the fibres over the first ray and back: the assembly

`plane_graphs_from`: `PlaneGraphs` from the exact statements of nodes 29.1, 29.2, 29.5, from `Banks` and `FibreGraph`.
`plane_graphs_code`: the same from the frozen statements of nodes 27.5 and 28.2. Both have the hypothesis `HasCode`
(every scaled lens has a code), which `N29_8Plane.lean` removes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

theorem measurable_graph {p : Seed} (hp : p.good) (d : ℝ) : Measurable (graphPath p.q (coneWord p d)) :=
  (N15_6.fieldGraph_graphPath hp.1 (cone_ordered p d)).1

/-- **The graph statement in the plane**, from the statements of nodes 29.1, 29.2, 29.5, conditional on `HasCode`. -/
theorem plane_graphs_from (hcode : HasCode)
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    (h29_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        (a 0).between (b 0) (a 1))
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1)) :
    Banks → FibreGraph → PlaneGraphs := by
  intro hB hFG Ω _ p P θ h γ hp hk hg hd
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  obtain ⟨ν, κ, Z, hν, hκ, hZ, hdis, hread, hF⟩ := exists_fibres h29_1 h29_2 h29_5 hB S' hstd hd
  have h1 := all_lenses hcode (p := p) (θ := θ 0) (φ := θ 1) (measurable_graph hp ((θ 1 - θ 0) * p.σ)) (ν := ν) (κ := κ)
    (hF.mono fun a ha => ⟨ha.clean, ha.pair, fun l hl hs => hFG hp hk hd ha l hl hs⟩)
  rw [← hdis] at h1
  have h2 := ae_of_ae_map hZ.aemeasurable h1
  have h3 : ∀ᵐ x ∂P.map R, ∀ l : Lens, l.based p (θ 0) (we x 0).sequence → l.scaled →
      l.transit p (θ 1) (nu we wj x).sequence =
        graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) (gr p Prod.fst wj x)) := by
    filter_upwards [h2, hread, N29_8Geo.ae_pair h29_1 h29_2 hp hk S'.fam hd, S'.frozen, S'.nice, S'.nu_fine]
      with x h4 h5 h6 h7 h8 h9
    rw [h5.1, h5.2.1, h5.2.2] at h4
    exact h4 (h6 _ _ (h8 0).2 h9 h7.1 h7.2.1)
  filter_upwards [ae_of_ae_map hR.aemeasurable h3, hRe, S.frozen] with x h4 h5 h6 l hl hs
  rw [h5] at h4
  rw [h6.1] at hl
  rw [h6.2.1, h6.2.2]
  exact h4 l hl hs

/-- **From the plane to the fibres over the first ray and back**, from the frozen statements of nodes 27.5 and 28.2,
conditional on `HasCode`. -/
theorem plane_graphs_code (hcode : HasCode)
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
  plane_graphs_from hcode (N29_2Closed.n29_1_of h27_5 h28_2) (N29_2Closed.n29_2_of h27_5 h28_2)
    (N29_5Closed.n29_5_of h27_5 h28_2)

end IGBlueprint.Lib.N29_8Plane
