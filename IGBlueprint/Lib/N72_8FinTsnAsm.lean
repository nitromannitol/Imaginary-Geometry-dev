import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 72.8: `TurnSeenT` from its parts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- **A held stage is a sample of each full set.** -/
theorem held_full {k : ℝ} {E : Set StS} (hE : FullS k E) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → HeldStage} (h : heldLaw k P A) :
    ∀ᵐ x ∂P, ((A x).w, ((A x).X, (A x).h)) ∈ E := by
  have hm : Measurable fun q : (Word × (ℕ → ℝ)) × (Stage × HField) => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact N1_1.ae_of_conditional h (hm hE.1) fun b J hJ => hJ.2.ae_le (hE.2 b.1 hJ.1)

theorem turnSeenT_of_parts (h1 : TurnLaw) (h2 : CutSample) (h3 : TubePartner) (h4 : LocalGo) (h5 : TubeExists) (h6 : TurnPlane) (h7 : TurnCone) (h8 : SeenReal)
    (h9 : LandMark) : TurnSeenT := by
  intro p hp w P hF S' hS'
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  have hfin := hF.fin
  obtain ⟨E₀, hE₀, k8⟩ := h8 h3 h4 h5 p hp S' hS'
  obtain ⟨ℋ, 𝒟, c1, c2, k7⟩ := h7 p hp
  obtain ⟨E, hE, k6⟩ := h6 h1 h3 h4 h5 _ hk E₀ hE₀ ℋ 𝒟 c1 c2
  refine ⟨cutTest E (dual p.K), h2 _ hk E hE, fun n => {y | (w n, ((heldS (dual p.K) (w n, 0) y.2).X, y.2)) ∈ E}, fun n => held_full hE (hF.held n), fun S hS hle => ?_⟩
  filter_upwards [k7 E hE S hS hle, k8 S hS, h9 p hp S hS] with x a7 a8 a9 hf hs d hd s t ht hr n g hg hc
  have hm := a9 hf hs d hd s t ht hr
  obtain ⟨w₁, X₁, h, m1, gp, g0, g1, g2, Γ, a, r, q, T₁, t₀, t₁, y₀, ν, hC, back⟩ := a7 hf hs d hd s t ht hr hm (w n) _ g hg 0 hc
  exact a8 hf hs d hd s t ht hr hm (back E₀ (k6 _ _ _ _ _ _ m1 hg gp g0 g1 g2 _ _ _ _ _ _ _ _ _ hC))

end IGBlueprint.Lib.N72_8Fin.Tsn
