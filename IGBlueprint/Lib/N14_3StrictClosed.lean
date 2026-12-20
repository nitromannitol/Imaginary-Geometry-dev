import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Wire.T1415Asm2Thm15
import InteractingSLE.Spec.Supplement.OrdFstWord

/-!
# Node 14.3 strict route: closed `InteractingSLE` retained-pair providers

This module packages the closed (standard-axiom-only) universe-`0` `InteractingSLE` providers
used by the strict `κ = 2` bichord proof:

* `lemma75_closed`: `Theorem15.Lemma75Statement.{0}` (field determination for ordinary pairs);
* `retOrdMeanWord_closed`: `RLC.RetOrdMeanWordStatement.{0}` (exact retained-pair boundary word
  and local-set conditional mean identification at ordinary retained pairs);
* `retainedCanonCondDetHist_closed`: `RLC.RetainedCanonCondDetHistStatement.{0}` (full G7
  conditional law and determination given retained histories);
* `stays_right_of_lt_closed`: Theorem 1.5 (i) (`IsFlowLine.stays_right_of_lt`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N14_3Strict

open InteractingSLE InteractingSLE.Wire InteractingSLE.Sec5

private theorem partA_closed :
    Sec5.PartAInputsSixteenDivOfClearance :=
  Sec5.partAInputsSixteenDivOfClearance_of_inverseBoundary
    (T15Asm.stoppingInverseBoundary_sixteen_div_of_dirsC
      (fun κ _ _ => ZhanGT4.A1G3L2.g3RectLawSndC_holds κ)
      (fun κ _ _ => ZhanGT4.A1G3Lg.g3RectLawFstC_holds κ)
      (fun κ _ => ZhanGT4.A1ESRec.eightRectLawSndC κ))

/-- Closed `Lemma75Statement` at universe `0`, standard axioms only. -/
theorem lemma75_closed : Theorem15.Lemma75Statement.{0} := by
  have h13₀ : Exist.Theorem13Statement.{0} := Aux61Cpt.theorem13Statement_of_cptCover.{0}
  have hA := partA_closed
  have h411 : Cond44Ref.Prop411QStatement.{0} := prop411QStatement_of_partA_clearance_now hA
  have htgt := T15Asm.fwdNoEastSmallGap_of_thm13_dyCover h13₀ Aux61Cpt.cptFibreCover₀
  exact lemma75Statement_current h411 (prop51QStatement_of_partA_clearance_of_target_now hA htgt)

/-- Closed `RetOrdMeanWordStatement` at universe `0`, standard axioms only: for any two flow lines
with `x₂ ≤ x₁` and `θ₁ < θ₂` and any cutoffs `(u, r)`, gives a `retSigma76`-measurable word
identifying the physical local-set conditional mean in the retained chart at every ordinary
retained pair. -/
theorem retOrdMeanWord_closed : RLC.RetOrdMeanWordStatement.{0} :=
  RLC.retOrdMeanWordStatement_of_touch lemma75_closed
    (RLC.retTouchMeanWordStatement_of_zones_collar lemma75_closed
      RLC.Aux85.retTouchZonesStatement
      (RLC.retCollarMeanStatement_of_lemma75 lemma75_closed))

/-- Closed `RetOrdMeanWordFstStatement` at universe `0`, standard axioms only: strengthens
`retOrdMeanWord_closed` with the sided first-path height clause `IsRetainedWordFst` relative to
the first tip position `tipPos d η₁ ω`. -/
theorem retOrdMeanWordFst_closed : RLC.RetOrdMeanWordFstStatement.{0} :=
  RLC.retOrdMeanWordFstStatement_of_lemma75 lemma75_closed

/-- Closed `RetainedCanonCondDetHistStatement` at universe `0`, standard axioms only. -/
theorem retainedCanonCondDetHist_closed : RLC.RetainedCanonCondDetHistStatement.{0} :=
  T15Asm.retainedCanonCondDetHistStatement_of_lemma75 lemma75_closed
    Aux61Cpt.theorem13Statement_of_cptCover.{0}

end IGBlueprint.Lib.N14_3Strict
