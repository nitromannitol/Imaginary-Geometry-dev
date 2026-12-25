import MoT.S13VL

/-!
# 13.V2 and 13.V3: the beads are the components of `O_L ∪ O_R`, and the two sides determine the chain (`18-cyclic.tex` 210 to 240)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc

namespace MoT.S13V

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **13.V3, the beads are the components of `O_L ∪ O_R`** (`18-cyclic.tex` 222 to 234): `S13V.beads_comps`. -/
theorem beads_comps {γ a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) {ρ : Measure (RawChain HField)}
    (hρ : Represents γ (a + b) ρ) : ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → MoT.Sk13.BeadsAreComps γ r d :=
  ae_comps hγ ha hb hT hρ

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **13.V2, the two sides determine the chain** (`18-cyclic.tex` 212 to 240): `S13V.sides_determine`. -/
theorem sides_determine {γ a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) {ρ : Measure (RawChain HField)}
    (hρ : Represents γ (a + b) ρ) : ∃ G : Set (RawChain (Dec hWin 1)), (∀ᵐ r ∂cutAux γ a b ρ, r ∈ G) ∧
      ∀ r ∈ G, ∀ r' ∈ G, MoT.Sk13.sides γ r = MoT.Sk13.sides γ r' → beads γ r = beads γ r' :=
  determined_ae hγ ha hb hT hρ

end MoT.S13V
