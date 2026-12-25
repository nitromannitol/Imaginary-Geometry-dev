import MoT.S15O3

/-!
# Statements of Section 16, third part: recovery, any embedding, area of the ray (rows 16.C6, 16.R, 16.J1)

Text: `paper/parts/22-zip.tex`, lines 771 to 793 and 863 to 878.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-- 15.O3 for the cone (from `S15O3.fields`): the cone field is in `H^{-1/8}_loc` of the plane, `0` included, and this class is kept by
`z ↦ a z`. -/
theorem s15_O3 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (∀ᵐ h ∂coneField γ W, NegSobolev (1 / 8) h) ∧
      ∀ (h : PlaneField) (a : ℂ), a ≠ 0 → NegSobolev (1 / 8) h → NegSobolev (1 / 8) (chg γ ⊤ (mulChart a) h) :=
  ⟨(MoT.S15O3.fields hγ).2.2.1 W hW, fun h _ ha hh => (MoT.S15O3.fields hγ).2.2.2.1 ⊤ ⊤ _ h (conf_mul_plane ha) hh⟩

end MoT.Sk16
