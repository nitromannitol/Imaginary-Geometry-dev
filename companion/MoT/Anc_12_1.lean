import MoT.Sk13Join

/-! # Statement 12.1 (text Lemma 12.1, `l:remove`, `paper/parts/16-inverse.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 12.1 (local removability, zero area).** Let `0 < k < 4`.
1. For all weights `l, r > -2`, almost surely the chord `SLE_k(l; r)` of the half-plane has area zero and is
   locally removable in the open half-plane.
2. For every `ρ > -2`, almost surely the trace of whole-plane `SLE_k(ρ)` from `0` to `∞` has area zero and is
   locally removable in the plane without the mark `0`.

`LocRem` is the strong form ("In fact, the comparison map need only be continuous on the patch and
holomorphic and injective on the complement of the trace there"), for all open patches at once: repair G11; the text's own definition follows (`LocRem.homeo`). -/
theorem anc_12_1 {k : ℝ} (hk : flowing k) :
    (∀ l r : ℝ, -2 < l → -2 < r → ∀ᵐ c ∂adjLaw k l r,
      volume c.finiteTrace = 0 ∧ LocRem H c.finiteTrace) ∧
    ∀ ρ : ℝ, -2 < ρ → ∀ᵐ c ∂wpTrace k ρ 0,
      volume c.finiteTrace = 0 ∧ LocRem {0}ᶜ c.finiteTrace :=
  MoT.Sk13.text_12_1 hk

/-- For the whole-plane curve the mark may be put back: it is an isolated point. -/
theorem LocRem.whole {c : Curve} (h : LocRem {0}ᶜ c.finiteTrace) : LocRem univ c.finiteTrace := by
  intro U _ ho S hS hd hi
  have hcl : IsClosed c.finiteTrace := Lib.ChartChoice.isClosed_finiteTrace c
  have ho' : IsOpen (U \ {0}) := ho.sdiff isClosed_singleton
  have hsub : (U \ {0}) \ c.finiteTrace ⊆ U \ c.finiteTrace := fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨h1, h2⟩ := h (U \ {0}) (fun z hz => hz.2) ho' S (hS.mono sdiff_subset) (hd.mono hsub)
    (hi.mono hsub)
  exact LocRem.point univ 0 U (subset_univ U) ho S hS h1 h2

end MoT.Anc
