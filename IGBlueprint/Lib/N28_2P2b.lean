import IGBlueprint.Lib.N28_2P2bRide

/-!
# Node 28.2, piece P2b: the path after a landing is read from the field

`landRead_of`: the chart `χ` of the cell at a landing is `f ∘ B` for the chart `f` behind the landing and a normalized
map `B` onto a cell of the half-plane; if the reading function reads the chord through `B`, it reads the path after
the landing through `χ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint.Lib.N28_2P2b in
/-- **The path after a landing is read from the field**, in the chart of the cell in which it enters. -/
theorem landRead_of {W : Set ℂ} {p : ℝ → ℂ} {τ : ℝ} {f : ℂ → ℂ} {α : ℂ → ℝ} {c : Curve} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hB : Behind W p τ f c) (hα : Lift H f α) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {u : ℂ} {N : Nest}
    (hN : N.valid) {e : Side} {χ : ℂ → ℂ} {ω : ℂ → ℝ} (hL : Lands D W u N e p τ χ) (hω : Lift H χ ω) :
    ∃ z ∈ H, f z = u ∧ ∃ (B : ℂ → ℂ) (β : ℂ → ℝ), Inlay N (H ∩ f ⁻¹' D) z B β ∧
      ∀ (k m : ℝ) (s : Side) (g h : HField) (c₀ : ℝ), -2 < m → g = coordField hWin f α (chi k) (shift h c₀) →
        Reads k m s N B β (c, g) → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N s χ ω h p τ τ' := by
  have _ := hD
  obtain ⟨j, hI⟩ := exists_inlay hτ hB hα hDH hN hL hω
  obtain ⟨hz, hzu⟩ := push_eq hτ hB hDH hL I_mem
  rw [hL.base] at hz hzu
  refine ⟨inv f u, hz, hzu, inv f ∘ χ, _, hI, fun k m s g h c₀ hm hg hR => ?_⟩
  obtain ⟨τ', hτ', hRd⟩ := rides_of hN inter_subset_left hI hτ hB
    (fun y hy => inv_eq (outer_image hτ hB hDH hN hL hy)) (s := s) hm
  have he := inlay_field hτ hB hα hDH hN hL hω j (chi k) c₀ h
  rw [← hg] at he
  obtain ⟨h1, h2⟩ := hR
  refine ⟨τ', hτ', m, c₀ + chi k * (j * fullTurn), hm, ?_⟩
  rw [← he]
  exact ⟨h2, h1 ▸ hRd⟩

end IGBlueprint.Lib.N28_2P2
