import MoT.S16RBB
import MoT.Sk16Def

/-!
# 16.Rb: cutting commutes with the charts `z ↦ a z`
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint MoT.Anc MoT.Sk16

namespace MoT.S16RB

open scoped MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **16.Rb** (text 22-zip, lines 771 to 793): the conclusion of Lemma 16.1 and the ordered chain of the cut cone do not depend on the chart
`z ↦ a z` of the cone. Deterministic. -/
theorem slit_chart : ∀ {γ : ℝ} {q : Dec ⊤ 1} {a : ℂ} (ha : a ≠ 0),
    (SlitGood γ q → SlitGood γ (mulDec γ a q)) ∧
    (S13C0.OnceDense (q.2 0) → S13C0.OnceDense ((mulDec γ a q).2 0) ∧ coneCut γ (mulDec γ a q) = coneCut γ q) := by
  intro γ q a ha
  obtain ⟨τ, hτ⟩ := exists_time (inv_ne_zero ha) (q.2 0)
  have hτ' : Moved a⁻¹ τ (q.2 0) ((mulDec γ a q).2 0) := hτ
  have hback : mulDec γ a⁻¹ (mulDec γ a q) = q := by
    rw [mulDec_mul γ ha (inv_ne_zero ha) (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)), mul_inv_cancel₀ ha, mulDec_one]
  have hs : Moved (a⁻¹)⁻¹ τ.symm ((mulDec γ a q).2 0) ((mulDec γ a⁻¹ (mulDec γ a q)).2 0) := by rw [hback]; exact hτ'.symm
  refine ⟨fun ⟨⟨d, hd⟩, hq⟩ => ⟨⟨_, slitCut_move ha hτ' hd⟩, fun d hd => ?_⟩, fun ho => ?_⟩
  · have h1 := slitCut_move (inv_ne_zero ha) hs hd
    have h2 := hq _ (by rw [hback] at h1; exact h1)
    rw [hback] at hs
    exact matches_back hs hd h2
  · have ho' : S13C0.OnceDense ((mulDec γ a q).2 0) := onceDense_move hτ' ho
    refine ⟨ho', ?_⟩
    obtain ⟨⟨d, hd⟩, h1⟩ := S13C0.coneCut_chain (γ := γ) q ho
    rw [h1 d hd, (S13C0.coneCut_chain (γ := γ) _ ho').2 _ (slitCut_move ha hτ' hd)]
    rfl

end MoT.S16RB
