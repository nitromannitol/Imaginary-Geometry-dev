import IGBlueprint.Lib.N27_4_AuxOnLabel
import IGBlueprint.Lib.N27_4_LabelPath
import IGBlueprint.Lib.N27_4_PlainOnLabel

/-! Thin launches on almost every label (Node 27.4, card 202). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def LabelLaunch (k d : ℝ) (t : ℝ≥0) (A : HField → Stage) (a : Stage) (Q : Measure HField) : Prop :=
  (∀ᵐ h ∂Q, InnerStage (A h) ∧ (A h).track t = a.track t ∧ (A h).W t = a.W t) ∧
  ∃ r > 0, ∀ (n : MushroomNestSpec) (X : Launch), ThinLaunch n.toNest r X →
    HasAuxRead k n.toNest X Q (fun h => cutFuture k t (A h, shift h d))

theorem label_launch {k d : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {s : Side} {b : ℝ} {t : ℝ≥0} (ht : 0 < t) {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Stage} {U : HField → Window}
    (hD : HasLawOn P (fun h => (A h, shift h d)) (coupled k (Word.one s 0 b)))
    (ha : ∀ᵐ h ∂P, InnerStage (A h) ∧ points (U h) = H \ (A h).track t)
    {Z : Type} [MeasurableSpace Z] {R : HField → Z} (hr : Measurable R)
    (hu : ∀ᵐ x ∂P, ∀ᵐ h ∂condDistrib id R P (R x), U h = U x) :
    (∀ᵐ h ∂P, ((A h).reword (Word.one s 0 b) t).ready) ∧
      ∀ᵐ x ∂P, LabelLaunch k d t A (A x) (condDistrib id R P (R x)) := by
  have hms : MeasurableSet {p : Stage × HField | (t : ℝ≥0∞) < p.1.life} :=
    measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)
  have hl : ∀ᵐ p ∂coupled k (Word.one s 0 b), (t : ℝ≥0∞) < p.1.life := by
    rw [← hD.2]
    refine (ae_map_iff hD.1 hms).2 (ha.mono fun h hh => ?_)
    rw [hh.1.2.2.2.1]
    exact ENNReal.coe_lt_top
  have hw : (Word.one s 0 b).ordered :=
    (word_one_ordered_iff s 0 b).2 (by rw [mul_zero])
  have haux := aux_on_label hk h41 hD ht hl hr
  have hpath := label_path hk hw hD hr
  have haQ := ae_of_ae_map hr.aemeasurable (ae_ae_condDistrib_id hr.aemeasurable ha)
  constructor
  · filter_upwards [ha, hpath] with h h1 h2
    obtain ⟨B, hB⟩ := h2.1
    refine N15_1M.ready_reword_of_path hB ?_
    change (t : ℝ≥0∞) < (A h).life
    rw [h1.1.2.2.2.1]
    exact ENNReal.coe_lt_top
  · filter_upwards [ha, hu, hpath, haQ, haux] with x hx hux hpx hqx hauxx
    have hgd : ∀ᵐ h ∂condDistrib id R P (R x), InnerStage (A h) ∧
        SlitPath k (Word.one s 0 b) (A h) ∧ (A h).track t = (A x).track t ∧
        (A h).W t = (A x).W t := by
      filter_upwards [hux, hpx.2, hqx] with h e1 e2 e3
      have e4 : H \ (A h).track t = H \ (A x).track t := by rw [← e3.2, e1, hx.2]
      obtain ⟨c1, -, c3, -⟩ := window_tip e3.1 hx.1 ht e4
      exact ⟨e3.1, e2, c1, c3⟩
    refine ⟨hgd.mono fun h c => ⟨c.1, c.2.2.1, c.2.2.2⟩, ?_⟩
    obtain ⟨q, hq, hplain⟩ := plain_on_label ht hx.1 hpx.1
      (hgd.mono fun h c => ⟨c.1, c.2.1, c.2.2.1⟩)
    exact ⟨q, hq, fun n X hX => hauxx n q hplain X hX⟩

end IGBlueprint.Lib.N27_4
