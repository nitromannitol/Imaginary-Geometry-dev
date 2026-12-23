import IGBlueprint.Lib.N72_2FinAsm
import IGBlueprint.Lib.N72_2FinFuse
import IGBlueprint.Lib.N72_2FinSpa
import IGBlueprint.Lib.N72_2FinFrs
import IGBlueprint.Lib.N72_2FinChG
import IGBlueprint.Lib.N72_2FinFpB
import IGBlueprint.Lib.N72_2FinLeg

/-!
# Node 72.2: local comparison of the conical radial path

`n72_2_of`: the corrected text `Stm72_2` of `Lib/N72_2Rep.lean`, from 42.2 alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open IGBlueprint IGBlueprint.Lib

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N72_2Fin.Leg in
/-- The tip comparison for legal words at the target infinity, from 42.2 alone. This is the proof of `open42_2L`, which does not
use its second hypothesis 35.3. -/
theorem legal_of_42 (h42 : N47_2Fin.Open42_2) : Open42_2L := by
  intro K w U a y f x u hK hw hf hu
  by_cases hx : x = 0
  · exact h42 K w U a y pole f x u hK hw hf N17_2Far.pole_mem_frontier (OnePoint.infty_ne_coe _)
      (fun h => (h.elim (fun h => h rfl) fun h => h hx).elim) hu
  · refine (at_pole K w x u f).2 fun hc => ?_
    have he : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
    have hv := legal_retarget hK hw hx hc
    have h1 := h42 K _ U a _ pole _ 0 u hK hv (strip_target he hf) N17_2Far.pole_mem_frontier (OnePoint.infty_ne_coe _)
      (fun h => (h.elim (fun h => h rfl) fun h => h rfl).elim) hu
    exact at_root hK hw hx hc hu.1 hf.1.1.2 ((at_pole K _ 0 u _).1 h1 (Or.inl rfl))

/-- **72.2, corrected text, from 42.2.** -/
theorem n72_2_of (h42 : N47_2Fin.Open42_2) : Stm72_2 :=
  assembly lifeStep fuseStep spanStep Fo.followStep Ch.chordStep freshStep (legal_of_42 h42)

end IGBlueprint.Lib.N72_2Fin
