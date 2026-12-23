import IGBlueprint.Lib.N72_7FinAbsTri
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 72.7, `AbvSide`: the assembly

`abvSide_loc`: `AbvSide` from `AbsCut`, `AbsLoc`, `AbsBank`. `abvSide_of`: the same with `AbsNear`, the open half of `AbsLoc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

/-- **`AbvSide` from its three parts.** -/
theorem abvSide_loc (h1 : AbsCut) (h2 : AbsLoc) (h3 : AbsBank) : AbvSide := by
  intro p hp hc
  have h2' : ∀ ρ : ℚ, ∃ (A : Set HField) (Q : Set ((Word × ℝ) × HField)), (∀ᵐ G ∂(flat p).law, G ∈ A) ∧ (0 < ρ → ρ < 1 → Wide p.K Q ∧
      (∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
      ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → ((w, τ), g) ∈ Q → ∃ L, SideOk p ρ A w τ g L) := fun ρ => by
    by_cases h : 0 < ρ ∧ ρ < 1
    · obtain ⟨A, hA, Q, hQ⟩ := h2 p hp hc ρ h.1 h.2
      exact ⟨A, Q, hA, fun _ _ => hQ⟩
    · exact ⟨univ, ∅, ae_of_all _ fun _ => mem_univ _, fun a b => absurd ⟨a, b⟩ h⟩
  choose A Q hA hQ using h2'
  refine ⟨⋂ ρ, A ρ, (ae_all_iff.2 hA).mono fun G hG => mem_iInter.2 hG, fun S hS => ?_⟩
  have h4 : ∀ᵐ x ∂markedLaw p, ∀ ρ : ℚ, 0 < ρ → ρ < 1 → ∀ (v : ℚ≥0) (y : ℚ) (f : SphereMap) (s : ℝ≥0), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f →
      Beyond p x v y ρ → Alive x v y ρ s → ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ Clean p w ρ τ ∧ ((w, τ), g) ∈ Q ρ ∧ Starts p.K x v y τ s w g ∧
        ∀ a, Lift H (localCoord f) a → boundaryValue (N72_5Fin.passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
          Reads (dual p.K) ρ τ (restrictField cap (N72_5Fin.passageField p x f a)) g := by
    refine ae_all_iff.2 fun ρ => ?_
    by_cases h : 0 < ρ ∧ ρ < 1
    · obtain ⟨q1, q2, -⟩ := hQ ρ h.1 h.2
      exact (h1 p hp hc ρ h.1 h.2 (Q ρ) q1 q2).mono fun x hx _ _ => hx
    · exact ae_of_all _ fun x a b => absurd ⟨a, b⟩ h
  filter_upwards [h4, h3 p hp hc S hS] with x a1 a2 hf hs d hd t ht e
  obtain ⟨v, y, ρ, f, s, hv, hρ1, hN, hB, hL, hA', h5⟩ := a2 hf hs d hd t ht e
  have hρ0 : 0 < ρ := by exact_mod_cast hN.pos
  obtain ⟨w, τ, g, hw, hC, hg, hS', hR⟩ := a1 ρ hρ0 hρ1 v y f s hv hN hB hA'
  obtain ⟨L, ⟨R', g1⟩, g2⟩ := (hQ ρ hρ0 hρ1).2.2 w τ g hw hC hg
  obtain ⟨l, hl, r, hr, c, hc', k1, k2⟩ := h5 w τ g hw hC hS' L R' g1
  refine ⟨v, y, ρ, f, hv, hN, hL, fun a ha hb G hG hGe => ?_⟩
  obtain ⟨m1, m2, m3⟩ := g2 G (mem_iInter.1 hG ρ) (hGe ▸ hR a ha hb)
  obtain ⟨σ, hσ, m4, m5⟩ := m3 c hc' k1
  obtain ⟨q, hq, m6⟩ := k2 _ m1 m2 σ hσ m4 m5
  refine ⟨m1, m2, l, hl, r, hr, q, σ, hq.1, hq.2, hσ.2, ?_, m6⟩
  refine Subset.trans ?_ m4
  rw [N15_1.trace_part _ hq.1 hq.2.le hσ.2, N15_1.trace_part _ le_rfl hσ.1.le hσ.2]
  exact image_mono (Icc_subset_Icc hq.1 le_rfl)

theorem abvSide_of (h1 : AbsCut) (h2 : AbsNear) (h3 : AbsBank) : AbvSide := abvSide_loc h1 (absLoc_of h2) h3

end IGBlueprint.Lib.N72_7Fin
