import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N27_4_SlotDefs

/-! The graph of a thin launch reads the restarted experiment (Node 27.4, card 175). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem restart_agreement {k r : ℝ} (hk : 0 < k) {M : Nest} (hM : M.valid)
    {Y : Launch} (hy : ThinLaunch M r Y) {J : Fld M.middle.inside → Curve} (hm : Measurable J)
    (hJ : ∀ w, PlainWord k r w →
      ∀ᵐ p ∂paired k w, J (Y.localField M k p.2) = Y.segment M p.1)
    {P : Measure HField} [IsProbabilityMeasure P] {b : ℝ} {s : Side}
    {D : HField → Stage × HField} (hD : HasLawOn P D (coupled k (Word.one s 0 b)))
    {t : ℝ≥0} (ht : 0 < t)
    (hl : ∀ᵐ p ∂coupled k (Word.one s 0 b), (t : ℝ≥0∞) < p.1.life) :
    ∀ᵐ h ∂P, PlainWord k r ((D h).1.reword (Word.one s 0 b) t) →
      let p := cutFuture k t (D h)
      p.1.start = pt 0 ∧ p.1.trace ⊆ closure half ∧
        J (Y.localField M k p.2) = Y.segment M p.1 := by
  have h1 := given_cut hk s b ht hl
  rw [← hD.2] at h1
  have hG := (given_map_iff hD.1 h1.1 h1.2.1).1 h1
  obtain ⟨S, hS, hSe⟩ := N4_6SegmentCode.exists_segment_code hM
  let f : C(closure (onSphere M.outer.inside), Sph) :=
    ⟨fun z => Y.embed z, hy.1.2.2.1.comp_continuous continuous_subtype_val fun z => z.2⟩
  have hf : ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      S (f, c) = Y.segment M c := hSe f Y hy.1 fun z => rfl
  let Good : Set (Curve × HField) := {p | p.1.start = pt 0 ∧ p.1.trace ⊆ closure half ∧
    J (Y.localField M k p.2) = S (f, p.1)}
  have hGood : MeasurableSet Good :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      (((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst).inter
        (measurableSet_eq_fun
          (hm.comp ((N4_1.measurable_localField hM hy.1 k).comp measurable_snd))
          (hS.comp (measurable_const.prodMk measurable_fst))))
  have h2 := ae_not_of_given hG (g := id) measurable_id Function.injective_id
    (hG.2.1.nullMeasurableSet_preimage hGood.compl)
    (Γ := fun x => PlainWord k r (Word.one s x.2 b)) (fun x hx => ⟨Goodᶜ, by
      have h3 : ∀ᵐ p ∂paired k (Word.one s x.2 b), p ∈ Good := by
        filter_upwards [hJ _ hx, N4_1.ae_paired_geom hk hx.1.1] with p g1 g2
        exact ⟨g2.1, g2.2, g1.trans (hf p.1 g2.1 g2.2).symm⟩
      exact ae_iff.1 h3, fun ω hω _ => hω⟩)
  filter_upwards [h2] with h h3 hp
  intro p
  have h4 : p ∈ Good := by_contra fun hc => h3 hc (by
    rw [reword_one] at hp
    exact hp)
  exact ⟨h4.1, h4.2.1, h4.2.2.trans (hf _ h4.1 h4.2.1)⟩

end IGBlueprint.Lib.N27_4
