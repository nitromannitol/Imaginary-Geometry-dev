import MoT.S16C2C
import MoT.Sk16Def

/-!
# Piece 16.C2: the pair of rays

Text: `paper/parts/22-zip.tex`, 89 to 123.
The law is `canonicalPair ⟨k, W·lam k, W·lam k/2⟩ 0` of the library. That it has the two conditional laws is a theorem of the library for
every fixed drift (`Lib.N77_1Fin.resample`), so neither the mixture of 77.1 nor the winding rate 76.7 is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C2

open MoT.Sk16 (outLaw)
open IGBlueprint.Lib

/-- **16.C2, the pair of rays.** There is a pair `(A, B)` of outward rays with law `wpTrace k (W-2) 0` each, such that given `A` the other ray
crosses the pieces of the slit plane of `A` by independent chords `SLE_k(W/2-2; W/2-2)`, and the same with `A` and `B` exchanged; the lifts
are ordered, `a ≤ b ≤ a + 2πi`, without shared arcs. -/
theorem pair_of_rays {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∃ M : Measure (Curve × Curve), IsProbabilityMeasure M ∧ M.map Prod.fst = outLaw γ W ∧ M.map Prod.snd = outLaw γ W ∧
      (∀ᵐ x ∂M, ∃ a b : Passage, orderedLifts a b x) ∧
      Conditional M Prod.fst Prod.snd (fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) ∧
      Conditional M Prod.snd Prod.fst (fun B ν => S28K1.ChordsIn (fun _ => B) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hl : 0 < lam (γ ^ 2) := by unfold lam InteractingSLE.sleLambda; positivity
  have h : 0 < W * lam (γ ^ 2) := mul_pos hW hl
  let p : PairParameters := ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩
  have hp : p.good :=
    ⟨⟨hk, hk4⟩, ⟨by show (0 : ℝ) < W * lam (γ ^ 2) / 2; positivity, by show W * lam (γ ^ 2) / 2 < W * lam (γ ^ 2); linarith⟩⟩
  have hL : p.left = W / 2 - 2 := by
    show (W * lam (γ ^ 2) - W * lam (γ ^ 2) / 2) / lam (γ ^ 2) - 2 = _
    field_simp; ring
  have hR : p.right = W / 2 - 2 := by
    show W * lam (γ ^ 2) / 2 / lam (γ ^ 2) - 2 = _
    field_simp
  have hρ : p.ρ = W - 2 := by
    show p.left + p.right + 2 = _
    rw [hL, hR]; ring
  have hs : p.swap = p := by
    show (⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) - W * lam (γ ^ 2) / 2⟩ : PairParameters) = ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩
    congr 1; ring
  have hO := N77_1Fin.resample p hp 0
  obtain ⟨m1, m2⟩ := N74_0Fin.marginals p hp 0
  rw [hρ, neg_zero, zero_div] at m1 m2
  have conv : ∀ {F G : Curve × Curve → Curve}, Conditional (canonicalPair p 0) F G (N77_2Fin.pairComponents' p) →
      Conditional (canonicalPair p 0) F G
        (fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) := fun {F G} hc => by
    obtain ⟨K, hK, hKp⟩ := hc
    refine ⟨K, hK, ?_⟩
    filter_upwards [hKp, hK.2.2.2.1] with A h1 h2
    have h3 := chords_of_components (q := p) hk h1
    rwa [hL, hR] at h3
  have hO2 := hO.2.2.2
  rw [hs] at hO2
  exact ⟨canonicalPair p 0, hO.1, m1, m2, (N77_1Fin.lifts_ordered p _ hO).mono fun x hx => ⟨_, _, hx⟩, conv hO.2.2.1, conv hO2⟩

end MoT.S16C2
