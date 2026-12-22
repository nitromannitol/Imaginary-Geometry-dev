import IGBlueprint.Lib.N27_4_ClockFiber
import IGBlueprint.Lib.N27_4_ReturnEvent

/-! Late contacts at a determined clock are null (Node 27.4, card 107). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem no_late_clock {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side)
    {G : Set HField} (hG : MeasurableSet G) {a b : HField → Curve}
    (ha : Measurable a) (hb : Measurable b) {B : HField → Stage} (hB : Measurable B)
    (hg : ∀ x ∈ G, (a x).Simple ∧ halfChord (a x) ∧ MapsTo (a x).run (Ioo 0 1) half ∧
      InnerStage (B x) ∧ (B x).path = b x)
    (s : ℝ≥0) {T : HField → ℝ} (ht : Measurable T)
    (hdet : ∀ x ∈ G, ∀ y ∈ G, a x = a y → (B x).track s = (B y).track s → T x = T y)
    (he : ∀ᵐ x ∂(refWordL k d).field k, a x = heldCurve k d e x ∧ b x = incCurve k d e x) :
    ∀ᵐ x ∂(refWordL k d).field k, x ∉ lateContact G a b B s T := by
  haveI hP : IsProbabilityMeasure ((refWordL k d).field k) := (refPair_couplings hk hd).1
  obtain ⟨K, hK, hR⟩ := held_conditional hk hd e
  haveI : Nonempty (Curve × HField) := ⟨(incCurve k d e 0, incField d e 0)⟩
  let back : Curve × HField → HField := fun y => unIncField d e y.2
  have hback : Measurable back := (measurable_unIncField d e).comp measurable_snd
  have hN : MeasurableSet (lateContact G a b B s T) :=
    measurable_lateContact hG ha hb hB
      (fun x hx => N2_5.continuous_eta_of_generated (hg x hx).2.2.2.1.1) s ht
  have hE : MeasurableSet {p : Curve × (Curve × HField) |
      a (back p.2) = p.1 ∧ b (back p.2) = p.2.1} :=
    (measurableSet_eq_fun (ha.comp (hback.comp measurable_snd)) measurable_fst).inter
      (measurableSet_eq_fun (hb.comp (hback.comp measurable_snd))
        (measurable_fst.comp measurable_snd))
  have hp := ae_ae_pair_of_given hK hE (he.mono fun x hx => by
    change a (unIncField d e (incField d e x)) = heldCurve k d e x ∧
      b (unIncField d e (incField d e x)) = incCurve k d e x
    rw [unIncField_incField]
    exact hx)
  refine ae_notMem_of_fibers hK hback (fun x => unIncField_incField d e x) hN.nullMeasurableSet ?_
  filter_upwards [hR, hK.2.2.2.1, hp] with c h1 h2 h3
  haveI : IsProbabilityMeasure (K c) := h2
  exact no_late_in_fiber hk hd e h1 hG ha hb hB hg s ht hdet h3

end IGBlueprint.Lib.N27_4
