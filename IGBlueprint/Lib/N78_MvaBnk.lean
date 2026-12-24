import IGBlueprint.Lib.N78_MvaTxt
import IGBlueprint.Lib.N78_MwkTxt

/-! Node 78.1: `LinesValued'` over `Continued'` (`N78_MwkTxt`): the values on the sides of the lines, with the weaker clause at the merge point. `CutValued'` and
`Ties'` are not changed. -/

set_option autoImplicit false

open Set

namespace IGBlueprint.E3

/-- **`LinesValued'` with `Continued'`**: the text which is proved. -/
def LinesValuedBank : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutValued' p j σ zm zh Cn C

/-- The old words give the new ones. -/
theorem LinesValued'.weaken (h : LinesValued') : LinesValuedBank := fun p hp j σ zm zh hm hh => by
  obtain ⟨Cn, h1, h2⟩ := h p hp j σ zm zh hm hh
  exact ⟨Cn, h1.weaken, h2⟩

/-- It contains `LinesLocal'`, with the same continuation. -/
theorem linesLocal'_of_valued (h : LinesValuedBank) : LinesLocal' := fun p hp j σ zm zh hm hh => by
  obtain ⟨Cn, hC, hcut⟩ := h p hp j σ zm zh hm hh
  refine ⟨Cn, hC, fun C hCc => ?_⟩
  obtain ⟨g, hg, hv⟩ := hcut C hCc
  exact ⟨g, hg, hv.mono fun _ h => h.1⟩

end IGBlueprint.E3
