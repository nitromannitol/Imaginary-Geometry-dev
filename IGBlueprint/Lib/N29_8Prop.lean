import IGBlueprint.Lib.N29_8PropPairs

/-!
# Node 29.8: proper domains from the plane

`proper_graphs`: the graph statement in the plane (`PlaneGraphs`) implies the clause of 29.8 on proper domains
(`ProperGraphs`). The hypotheses are the exact frozen 27.5 and 28.2.

Almost surely every compact subset of the domain is in a window for which the pair of rays has a `Twin` in the plane
(`ae_twin`); the rest is the deterministic `lens_graph`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-- **The clause of 29.8 on proper domains**, from the plane, with the frozen 27.5 and 28.2. -/
theorem proper_graphs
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
    N29_8Fin.PlaneGraphs → N29_8Fin.ProperGraphs := by
  intro H Ω _ p P θ γ U m h hp hk hU hg hd
  have htw : ∀ᵐ x ∂P, ∀ a b : Finset (ℕ × ℕ), Pr (cw a) (cw b) → insideCompactly (cw b) U →
      ∃ e B g M, Twin p (θ 0) (θ 1) (h x) (γ x 0) (γ x 1) (cw a) e B g M := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
    · exact (ae_twin @h27_5 h28_2 H hp hk hU hg hd hc.1 hc.2).mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  have hrg : ∀ᵐ x ∂P, ∀ i, N25_1Fin.Rg p (around U 0) (γ x i) ∧ N28_2Fin.Fine (around U 0) (γ x i) := by
    rw [ae_all_iff]; intro i
    have hs := hg.2.2.2.1 i
    have hV := N30_2Around.properData_around (z := 0) (θ i * p.σ) hU.1 hU.2.2.2.1 hU.2.1 hU.2.2.2.2 hU.2.2.1
    filter_upwards [N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV) (maximal_of hU.2.2.2.1 hs),
      N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk hg.1 hs] with x h1 h2 using ⟨h1, h2⟩
  filter_upwards [htw, hrg] with x h1 h2
  have h0 : points (around U 0) = points U := by rw [N25_6Fin.around_zero]
  have hex := (h2 0).1.ex
  rw [N25_6Fin.around_zero] at hex
  refine lens_graph ?_ ?_ fun K hKU hK => ?_
  · have := past_compact (θ := θ 0) (h2 0).1 (h2 0).2
    rwa [h0] at this
  · have := past_compact (θ := θ 1) (h2 1).1 (h2 1).2
    rwa [h0] at this
  · obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hex hK hKU
    exact ⟨cw a, hKa, h1 a b hab hb⟩

end IGBlueprint.Lib.N29_8Prop
