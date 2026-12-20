import IGBlueprint.Lib.N4_1AmbientEvolutionAnnounce

/-! Pointwise protection obtained from an integrated evolution persists
when the original and image protection sequences are intersected. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {q : ℝ} {w : Word} {W B : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {φ : ℂ → ℝ} {σ σ' : Ω → ℝ≥0} {δ R N : ℝ} {ω : Ω}

theorem ambient_evolution_good_of_le (hφ : tsupport φ⊆H)
    (hg : IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B ζ φ σ δ R N ω)
    (hle : σ' ω≤σ ω) :
    IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B ζ φ σ' δ R N ω := by
  obtain ⟨hPath,hB,hσ,hN,hR,hK⟩ := hg
  refine ⟨hPath,hB,(ENNReal.coe_le_coe.2 hle).trans_lt hσ,
    (NNReal.coe_le_coe.2 hle).trans hN,fun s hs => hR s (hs.trans hle),fun y hy => ?_⟩
  obtain ⟨v,hv⟩ := (hK y hy).1
  exact ⟨⟨v,isForwardSol_restrict hv (σ' ω).coe_nonneg (NNReal.coe_le_coe.2 hle)⟩,
    N2_2Act.le_im_fwdMap hφ ⟨hPath,hB,hσ,hN,hR,hK⟩ hy (σ' ω).coe_nonneg (NNReal.coe_le_coe.2 hle)⟩

end IGBlueprint.Lib.N4_1
