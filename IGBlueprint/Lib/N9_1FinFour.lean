import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_2S
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.ExtWangWuLevelFinal
import IGBlueprint.S04Local
import IGBlueprint.Lib.N9_1FinKit

/-!
# Node 9.1 at `κ = 4`: the joint end germ of every legal word

IG.tex 3534-3541: at four "use [WWlevel, Thm. 1.1.6] for the terminal law as in Corollary
levelendpoint, also in the slit chart. Reversal exchanges the legal final cumulatives at launch."

* `reversal_four`: the chord of a legal word at `4` reverses to the chord of the reversed word.
  The proof is that of `N7_1All.reversal_four`, with the proved level-line reversal
  `ExtWangWuLevel.level_line_reversal` in place of the open statement in `External`;
* `cum_check_zero`: the opening cumulatives of the reversed word are the exchanged final ones;
* `termIdent_of_reversal`: a reversal of this form gives the terminal identification;
* **`ends_four`**: the joint end germ of every legal word at `4`, with no open input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3

theorem legal_fw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) : (N7_1N.fw k w).legal := by
  obtain ⟨ho, hc, -⟩ := N7_1N.norm_word hk hw.1
  exact ⟨ho, fun s r hr => by rw [hc]; exact hw.2 s r hr⟩

theorem ae_good_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Curve} {w : Word}
    (hw : w.legal) (hX : AEMeasurable X P) (hlaw : P.map X = chordal 4 w) :
    ∀ᵐ ω ∂P, N4_5I.Good (X ω) := by
  have h := N4_5I.C3a 4 w ⟨by norm_num, le_rfl⟩ (N5_2.ready_of_legal hw) hw
  rw [← hlaw] at h
  exact ae_of_ae_map hX h

/-- **At `κ = 4` the chord of a legal word reverses to the chord of its reversed word.** -/
theorem reversal_four (w : Word) (hw : w.legal) : reverseLaw (chordal 4 w) = chordal 4 w.check := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have hwc : w.check.legal := N7_1K.legal_check hw
  have hB := legal_fw hk hw
  have hB' := legal_fw hk hwc
  have hchB := (N7_1N.norm_word hk hw.1).2.2
  have hchB' := (N7_1N.norm_word hk hwc.1).2.2
  have : IsProbabilityMeasure (w.field 4) := N7_1F.isProb_word 4 w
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
  have hrev := ExtWangWuLevel.level_line_reversal (w.field 4) (N7_1H.stepsOf 4 w)
    (N7_1H.stepsOf 4 w.check) (N7_1H.stepsOf_valid 4 w) (N7_1H.stepsOf_valid 4 w.check) id X Y hX hY
  have hgX := ae_good_four hw hXm (hXl.trans hchB)
  have hgY := ae_good_four hwc hYm (hYl.trans hchB')
  have hce : ∀ᵐ ω ∂(w.field 4), changeEnds (X ω) = Y ω := by
    filter_upwards [hrev, hgX, hgY] with ω hE hx hy
    exact N7_1C.changeEnds_eq hx.1 hy.1 (hE hx.2.2.1 hy.2.2.1) hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1
  unfold reverseLaw
  rw [← hchB, ← hXl, ← hchB', ← hYl,
    AEMeasurable.map_map_of_aemeasurable N17_2Rev.measurable_changeEnds.aemeasurable hXm]
  exact Measure.map_congr hce

/-- **Reversal exchanges the final cumulatives at launch.** -/
theorem cum_check_zero (w : Word) (t : Side) : w.check.cum t.opp 0 = w.total t := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide w t le_rfl, N7_1H.total_eq]
  refine congrArg List.sum (List.map_congr_left fun m _ => ite_eq_left ?_)
  by_cases h : m.1 = 0
  · exact Or.inl h
  · exact Or.inr (inv_pos.2 (abs_pos.2 h))

/-- **The terminal identification from the reversal of the word**: the terminal germ is the
initial germ of the reversed word, read in the exchange. -/
theorem termIdent_of_reversal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (hrev : reverseLaw (chordal k w) = chordal k w.check) : TermIdent k w := by
  intro G hG
  have hwc : w.check.legal := N7_1K.legal_check hw
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hrm : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hmx : Measurable fun c : Curve => c.map exchange :=
    N61_1.measurable_cmap iso_exchange.continuous
  have hG' : Germ stubSeq ((fun c : Curve => c.map exchange) ⁻¹' G) := germ_exchange hG
  have hmapmap : ∀ c : Curve, (c.map exchange).map exchange = c := fun c => by
    have h := N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ
      (subset_univ c.trace) iso_exchange.continuous.continuousOn (mapsTo_univ _ _)
      iso_exchange.continuous.continuousOn
    rw [h, show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
    exact N1_1.map_id c
  have e1 : reverseLaw (chordal k w) ((fun c : Curve => c.map exchange) ⁻¹' G) =
      chordal k w (Curve.rev ⁻¹' G) := by
    rw [N7_1.reverseLaw_eq]
    unfold inChart
    rw [Measure.map_apply hmx (hmx hGm), Measure.map_apply hrm (hmx (hmx hGm))]
    congr 1
    ext c
    simp only [mem_preimage, hmapmap]
  rw [← e1, hrev, init_germ k w.check hk hwc _ hG']
  have hL : w.check.cum .left 0 = w.total .right := cum_check_zero w .right
  have hR : w.check.cum .right 0 = w.total .left := cum_check_zero w .left
  rw [hL, hR]
  show _ = (adjLaw k (w.total .right) (w.total .left)).map (fun c : Curve => c.map exchange) G
  rw [Measure.map_apply hmx hGm]

/-- **The joint end germ of every legal word at `κ = 4`.** -/
theorem ends_four (w : Word) (hw : w.legal) :
    EndTrivial (chordal 4 w) ∧ CommonGerm (twoEnds (chordal 4 w)) (endReference 4 w) :=
  ends_of_hid (IGBlueprint.n4_1 4 (by norm_num)).1 w (by norm_num) hw fun w' hw' =>
    termIdent_of_reversal (by norm_num) hw' (reversal_four w' hw')

end IGBlueprint.Lib.N9_1Fin
