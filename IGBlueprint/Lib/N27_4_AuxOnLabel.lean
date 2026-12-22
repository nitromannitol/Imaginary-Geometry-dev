import IGBlueprint.Lib.N27_4_AuxAgreement
import IGBlueprint.Lib.N27_4_CountableLaunch
import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N27_4_RestartAgreement
import IGBlueprint.Lib.N27_4_SlotDefs

/-! Auxiliary readings on almost every label (Node 27.4, card 176). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def HasAuxRead (k : ℝ) (N : Nest) (X : Launch) (Q : Measure HField)
    (U : HField → Curve × HField) : Prop :=
  ∃ (M : Nest) (Y : Launch) (J : Fld M.middle.inside → Curve),
    M.valid ∧ Y.valid M ∧ Y.word = X.word ∧ Y.agreement M k J ∧
    Disjoint (X.embed '' closure (onSphere N.inner.inside)) (Y.embed '' M.inner.edge.trace) ∧
    localCoord Y.embed '' points M.middle.inside ⊆ localCoord X.embed '' points N.middle.inside ∧
    ∀ᵐ h ∂Q, (U h).1.start = pt 0 ∧ (U h).1.trace ⊆ closure half ∧
      J (Y.localField M k (U h).2) = Y.segment M (U h).1

theorem aux_on_label {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {P : Measure HField} [IsProbabilityMeasure P] {b : ℝ} {s : Side}
    {D : HField → Stage × HField} (hD : HasLawOn P D (coupled k (Word.one s 0 b)))
    {t : ℝ≥0} (ht : 0 < t)
    (hl : ∀ᵐ p ∂coupled k (Word.one s 0 b), (t : ℝ≥0∞) < p.1.life)
    {Z : Type} [MeasurableSpace Z] {R : HField → Z} (hr : Measurable R) :
    ∀ᵐ x ∂P, ∀ (n : MushroomNestSpec) (q : ℚ),
      let Q := condDistrib id R P (R x)
      (∀ᵐ h ∂Q, PlainWord k q ((D h).1.reword (Word.one s 0 b) t)) →
      ∀ X, ThinLaunch n.toNest q X →
        HasAuxRead k n.toNest X Q (cutFuture k t ∘ D) := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
  obtain ⟨M, C, hM, hC, hCt, hsel⟩ := countable_launch n q
  haveI := hC.to_subtype
  have hJ : ∀ Y : C, ∃ J : Fld M.middle.inside → Curve, Measurable J ∧ Y.1.agreement M k J ∧
      ∀ w, PlainWord k q w →
        ∀ᵐ p ∂paired k w, J (Y.1.localField M k p.2) = Y.1.segment M p.1 :=
    fun Y => aux_agreement hk h41 hM (hCt Y.1 Y.2)
  choose J hJm hJa hJp using hJ
  have h1 := ae_all_iff.2 fun Y : C =>
    restart_agreement hk hM (hCt Y.1 Y.2) (hJm Y) (hJp Y) hD ht hl
  have h2 := ae_of_ae_map hr.aemeasurable (ae_ae_condDistrib_id hr.aemeasurable h1)
  filter_upwards [h2] with x hx Q hp X hX
  obtain ⟨Y, hY, g1, g2⟩ := hsel X hX
  refine ⟨M, Y, J ⟨Y, hY⟩, hM, (hCt Y hY).1, (hCt Y hY).2.1.trans hX.2.1.symm,
    hJa ⟨Y, hY⟩, g1, g2, ?_⟩
  filter_upwards [hx, hp] with h h3 h4
  exact h3 ⟨Y, hY⟩ h4

end IGBlueprint.Lib.N27_4
