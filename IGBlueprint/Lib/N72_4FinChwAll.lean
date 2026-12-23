import IGBlueprint.Lib.N72_4FinChwOk
import IGBlueprint.Lib.N72_4FinLndLaw

/-!
# Node 72.4, part 3 (the chord world): the end

`chdStep : ChdStep`: for almost every sample `(c, F)` of the word `Word.one .left (-m) h`, `m = 0` or `m = 1`, the clauses `ChdOk` hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib

/-- **Part 3, the chord world**, with the mark at `-m`. -/
theorem chdStep' : ChdStep' := by
  intro k h hk hh U hU
  have h0 : h < 0 := by linarith [hh.2, hk.2]
  obtain ⟨T₀, a1, a2⟩ := Lnd.full_one (P := fun u => Wld k 0 h U u.1 u.2) (ae_wld hk le_rfl hh.1 hh.2 hU)
  obtain ⟨T₁, b1, b2⟩ := Lnd.full_one (P := fun u => Wld k 1 h U u.1 u.2) (ae_wld hk zero_le_one hh.1 hh.2 hU)
  refine ⟨T₀ ∩ T₁, a1.inter b1, ?_⟩
  rintro m (rfl | rfl) c F hu
  · exact chdOk hk.1 le_rfl hh.1 h0 (a2 (c, F) hu.1)
  · exact chdOk hk.1 zero_le_one hh.1 h0 (b2 (c, F) hu.2)

/-- **Part 3, the chord world**, as typed in `N72_4FinMrgPts` (the same text since the repair of the sign of the mark). -/
theorem chdStep : ChdStep := chdStep'

end IGBlueprint.Lib.N72_4Fin.Mg
