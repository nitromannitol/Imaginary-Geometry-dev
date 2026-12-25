import MoT.Anc6Def

/-! # Definitions and lemmas for `Anc_6_2` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc6

/-- The observed field: the restriction of `h` to the random open set `exterior D (F ω)`. -/
def seenPatch {Ω : Type} (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) (ω : Ω) : Patch :=
  ⟨exterior D (F ω), restrictField (exterior D (F ω)) (h ω)⟩

/-- The observations of Lemma 6.2: the geometric data `𝒟` and the field on the exterior. -/
abbrev seen {Ω : Type} (𝒟 : MeasurableSpace Ω) (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) :
    MeasurableSpace Ω :=
  𝒟 ⊔ MeasurableSpace.comap (seenPatch D F h) inferInstance

/-- The same, but the field on the exterior only modulo constants. -/
abbrev seenMod {Ω : Type} (𝒟 : MeasurableSpace Ω) (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) :
    MeasurableSpace Ω :=
  𝒟 ⊔ ⨆ φ : {φ : PlaneTest // ∫ z, φ z = 0},
    MeasurableSpace.comap (fun ω => (seenPatch D F h ω).read φ.1) inferInstance

end MoT.Anc6
