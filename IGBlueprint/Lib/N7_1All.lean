import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_2S
import IGBlueprint.External.WangWuLevel

/-!
# Node 7.1: reversal of the chord at `κ = 4`

IG.tex 2691-2692. Let `w` be legal and `h` a field with the law `w.field 4`.

* The flow line of `h` from `0` (Leo's flow lines, `N7_1L.boundaryLine_of`) has the chordal law of
  the flow-line word of `w`, which is the chordal law of `w` (`N7_1N.norm_word`).
* The negated exchanged field `pullAdd hWin (z ↦ -z⁻¹) 0 (-h)` has the boundary data of `w.check`
  (`N7_1F.gff_check`); its flow line from `0` has the chordal law of `w.check`.
* By Wang–Wu's level-line reversal (External `WangWuLevel.level_line_reversal`), the two traces
  agree after `exchange`. Both curves are simple from `0` to `∞` (`N4_5I.C3a`), so the second is
  the exchanged reversal of the first (`N7_1C.changeEnds_eq`).

Hence `reverseLaw (chordal 4 w) = chordal 4 w.check` for every legal word (`reversal_four`). This
uses the External statement `WangWuLevel.level_line_reversal`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N7_1All

open IGBlueprint IGBlueprint.Lib

theorem legal_fw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) : (N7_1N.fw k w).legal := by
  obtain ⟨ho, hc, -⟩ := N7_1N.norm_word hk hw.1
  exact ⟨ho, fun s r hr => by rw [hc]; exact hw.2 s r hr⟩

/-- Almost every curve of a law equal to the chordal law of a legal word at `4` is simple, from `0`
to `∞`. -/
theorem ae_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Curve} {w : Word}
    (hw : w.legal) (hX : AEMeasurable X P) (hlaw : P.map X = chordal 4 w) :
    ∀ᵐ ω ∂P, N4_5I.Good (X ω) := by
  have h := N4_5I.C3a 4 w ⟨by norm_num, le_rfl⟩ (N5_2.ready_of_legal hw) hw
  rw [← hlaw] at h
  exact ae_of_ae_map hX h

/-- **Node 7.1, for every legal word: at `κ = 4` the chord of a legal word reverses to the chord
of its reversed word.** -/
theorem reversal_four (w : Word) (hw : w.legal) : reverseLaw (chordal 4 w) = chordal 4 w.check := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have hwc : w.check.legal := N7_1K.legal_check hw
  have hB := legal_fw hk hw
  have hB' := legal_fw hk hwc
  have hchB := (N7_1N.norm_word hk hw.1).2.2
  have hchB' := (N7_1N.norm_word hk hwc.1).2.2
  haveI : IsProbabilityMeasure (w.field 4) := N7_1F.isProb_word 4 w
  have hh : InteractingSLE.IsGFFWithBoundaryData (w.field 4) id (N7_1H.stepsOf 4 w).value
      ((N7_1H.stepsOf 4 w).changes : Set ℝ) := by
    show InteractingSLE.IsGFFWithBoundaryData (w.field 4) id (w.heights 4) (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_word 4 w
  have hh' : InteractingSLE.IsGFFWithBoundaryData (w.field 4) N7_1F.turn
      (N7_1H.stepsOf 4 w.check).value ((N7_1H.stepsOf 4 w.check).changes : Set ℝ) := by
    show InteractingSLE.IsGFFWithBoundaryData (w.field 4) N7_1F.turn (w.check.heights 4)
      (N7_1H.marksF w.check : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_check 4 w hw.1
  obtain ⟨X, hX, hXm, hXl⟩ := N7_1L.boundaryLine_of hk (N7_1H.stepsOf_valid 4 w) hB hh
  obtain ⟨Y, hY, hYm, hYl⟩ := N7_1L.boundaryLine_of hk (N7_1H.stepsOf_valid 4 w.check) hB' hh'
  have hrev := External.WangWuLevel.level_line_reversal (w.field 4) (N7_1H.stepsOf 4 w)
    (N7_1H.stepsOf 4 w.check) (N7_1H.stepsOf_valid 4 w) (N7_1H.stepsOf_valid 4 w.check) id X Y hX hY
  have hgX := ae_good hw hXm (hXl.trans hchB)
  have hgY := ae_good hwc hYm (hYl.trans hchB')
  have hce : ∀ᵐ ω ∂(w.field 4), changeEnds (X ω) = Y ω := by
    filter_upwards [hrev, hgX, hgY] with ω hE hx hy
    exact N7_1C.changeEnds_eq hx.1 hy.1 (hE hx.2.2.1 hy.2.2.1) hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1
  unfold reverseLaw
  rw [← hchB, ← hXl, ← hchB', ← hYl,
    AEMeasurable.map_map_of_aemeasurable N17_2Rev.measurable_changeEnds.aemeasurable hXm]
  exact Measure.map_congr hce

end IGBlueprint.Lib.N7_1All
