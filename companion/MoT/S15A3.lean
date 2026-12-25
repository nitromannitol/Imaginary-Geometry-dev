import MoT.S15A3B
import MoT.S15A3D

/-!
# 15.A3, the reversed arm at its launch (`20-incoming` 127-210)

Clause 1 is `law_image` (`S15A3B`, for every `x > 0`), clause 2 is `reversed_launch` (`S15A3D`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A3

open MoT.Anc MoT.Sk15

/-- **15.A3, the reversed arm at its launch** (`20-incoming` 127-210).
1. The image of `Q_x` under `z ↦ z/(x-z)` is the complete chord with the forces `w-2` at `0+` and `k-w` at `-1`: a law without `x`.
2. The reversed chord is locally absolutely continuous at its launch relative to `SLE_k(w-2; k-w)`. -/
theorem n15_A3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      HasLawOn (chordal (γ ^ 2) (pointWord w x)) (fun c => c.map (toContact x)) (chordal (γ ^ 2) (armWord γ w))) ∧
    LocAbsCont (reverseLaw (chordal (γ ^ 2) (armWord γ w))) (adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w)) :=
  ⟨(ae_restrict_mem measurableSet_Ioi).mono fun _ hx => law_image hγ hw hw' hx,
    reversed_launch hγ hw (by have := hγ.1; have : 0 < γ ^ 2 := by positivity
                              linarith)⟩

end MoT.S15A3
