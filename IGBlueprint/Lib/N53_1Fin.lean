import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N53_1FinAsm
import IGBlueprint.Lib.N53_1FinInt
import IGBlueprint.Lib.N53_1FinMea
import IGBlueprint.Lib.N53_1FinLft
import IGBlueprint.Lib.N53_1FinEFil
import IGBlueprint.Lib.N53_1FinEEra
import IGBlueprint.Lib.N53_1FinCAsm
import IGBlueprint.Lib.N53_1FinCBds
import IGBlueprint.Lib.N53_1FinRMea
import IGBlueprint.Lib.N53_1FinHHit
import IGBlueprint.Lib.N53_1FinHOrd
import IGBlueprint.Lib.N53_1FinW
import IGBlueprint.Lib.N53_1FinSUse
import IGBlueprint.Lib.N53_1FinConTop
import IGBlueprint.Lib.N53_1FinConSds
import IGBlueprint.Lib.N48_3Fin
import IGBlueprint.Lib.N36_2FinEnd

/-!
# Node 53.1: target component in a paired conical cell

The frozen text asks for a remainder independent of the record itself, not up to null sets (`freshDomain`), and is not reached. Proved here are the two
corrected forms: `Corrected` (the test read up to null sets) and `Versioned` (the frozen test for a measurable version of the field).

Hypotheses: `Split` (the splitting lemma of 33.2, a theorem), 34.4, and 36.2.
`n53_1_corrected_end`: 36.2 replaced by its own inputs 34.2, 34.3, 35.3. `typed_iff`: the text as typed is equivalent to its clause `freshDomain`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

/-- **The side of the past at the arms**, from 34.4. -/
theorem sideStep (h4 : Open34_4) : SideStep := sideStep_two (sideTwo h4)

/-- **The two arms bound the past**, from 34.4. -/
theorem armStep (h4 : Open34_4) : ArmStep := armStep_of (sideStep h4) landStep

/-- **The statement for each filling** with the properties of 36.2 and 48.3. -/
theorem fix_of_fill (hs : N46_2Fin.Split) (h4 : Open34_4) {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList}
    (H : Inp K G) (hp : p.sector K) (hz : Labels z) : filledFix K G p z ∧ filledVer K G p z :=
  fix_of_steps hs pathStep' measStep' liftStep' fillStep eraseStep cutStep (armStep h4) boundStep (hitStep_of landStep)
    (orderStep_of landStep (sideStep h4)) readStep H hp hz

/-- What is used of the filling. -/
theorem inp_plain (h4 : Open34_4) (h36 : N36_2Fin.Repaired36_2) {K : ℝ} (hK : narrow K) : Inp K (N36_2Fin.plainFill K) :=
  ⟨hK, N48_3Fin.fill_dev hK.1 h36, N48_3Fin.dev48_3_of h4 h36 K hK⟩

/-- **Node 53.1, corrected.** -/
theorem n53_1_corrected_of (hs : N46_2Fin.Split) (h4 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Corrected :=
  fun _ _ _ hK hp hz h0 => (fix_of_fill hs h4 (inp_plain h4 h36 hK) hp ⟨hz, h0⟩).1

/-- **Node 53.1, corrected**, with the frozen test for a measurable version of the field. -/
theorem n53_1_versioned_of (hs : N46_2Fin.Split) (h4 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Versioned :=
  fun _ _ _ hK hp hz h0 => (fix_of_fill hs h4 (inp_plain h4 h36 hK) hp ⟨hz, h0⟩).2

/-- **Both forms**, with 36.2 from 34.2, 34.3, 34.4 and 35.3. -/
theorem n53_1_corrected_end (hs : N46_2Fin.Split) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : N36_2Fin.Open35_3) :
    Corrected ∧ Versioned :=
  have h36 := N36_2Fin.n36_2_end h2 h3 h4 h35
  ⟨n53_1_corrected_of hs h4 h36, n53_1_versioned_of hs h4 h36⟩

/-! ### The text as typed -/

/-- **What the text as typed asks beyond `Corrected`**: the clause `freshDomain` word for word. It is NOT proved (it contains exact measurability of
fields known up to null sets, and `outerPatch` in the record); it is not an input of the node. -/
def FreshTyped (F : ℝ → HGraph) : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  ∀ i, (lowVisits K (F K) p z).freshDomain (wpField p.r) i

/-- The text of the shared main is exactly this clause away from what is proved. -/
theorem typed_iff (hs : N46_2Fin.Split) (h4 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) :
    Typed ↔ FreshTyped N36_2Fin.plainFill :=
  ⟨fun h K p z a b c d => (h K p z a b c d).2.2.1, fun h K p z a b c d =>
    have H := (fix_of_fill hs h4 (inp_plain h4 h36 a) b ⟨c, d⟩).1
    ⟨H.1, H.2.1, h K p z a b c d, H.2.2.2⟩⟩

end IGBlueprint.Lib.N53_1Fin
