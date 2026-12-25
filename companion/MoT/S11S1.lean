import MoT.S11S1C

/-!
#, pieces 11.S1 and 11.S3: the forced slit as a reverse flow, and the law of `H`

Text `10-reverse.tex` 56 to 66, `13-roots.tex` 128 to 162.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S11S1

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **11.S3**, `eq:prezip`. `H = f^* K₀ - C` has the law of `Ĝ + (2/γ) log|z| - α log|z+1|`, `Ĝ` pinned at `σ`; `C` and `J = K₀ - C` are
random variables. -/
theorem prezip_law : ∀ {γ w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → IGBlueprint.Stage} {G : Ω → IGBlueprint.HField} {σ : IGBlueprint.Test IGBlueprint.hWin} (hS : MoT.Anc.SlitSample γ w P S G σ),
    AEMeasurable (fun ω => MoT.Anc.pinC γ w σ (S ω) (G ω)) P ∧ AEMeasurable (fun ω => MoT.Anc.fieldJ γ w σ (S ω) (G ω)) P ∧
    IGBlueprint.HasLawOn P (fun ω => MoT.Anc.fieldS γ w σ (S ω) (G ω)) (MoT.Sk11.lawS γ w σ) := prezip_law_aux

end MoT.S11S1
