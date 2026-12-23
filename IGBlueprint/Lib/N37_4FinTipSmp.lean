import IGBlueprint.Lib.N37_4FinTipOne
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N12_1FinRef

/-!
# Node 37.4: a good chord for almost every reply

`exists_grd`: a graph of the chord without forces, for all fields. `view_sample`: if the heights of the mean are as they should be, then almost every
field under the law given the stopped part agrees in the view, on the middle cap of a nest, with the field of a good chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin

variable {p : Seed} {C B : Window} {v : SlitView} {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} {M : Fld C} {N : Nest}

/-- **A graph of the chord without forces.** -/
theorem exists_grd {q : ℝ} (hq : flowing q) : ∃ G, Grd q G := by
  obtain ⟨h1, h2⟩ := N15_6.fieldGraph_graphPath hq.1 legal_bare.1
  have hS : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N12_1Fin.measurableSet_sub
  refine ⟨fun k => if (graphPath q .bare k).trace ⊆ closure half then graphPath q .bare k else Curve.const (pt 0),
    Measurable.ite (h1 hS) h1 measurable_const, fun k => ?_, ?_⟩
  · split_ifs with h
    · exact h
    · rw [DefectA06.trace_const, singleton_subset_iff]; exact frontier_subset_closure (N17_2Far.pt_real_mem 0)
  · filter_upwards [h2, ae_core hq] with x k1 k2
    rw [k1, ite_eq_left k2.chord.2.2]

/-- **A good chord for almost every reply.** -/
theorem view_sample (hq : flowing p.q) (hC : LQGMetric.ZBAdmissible C) (hBC : B ≤ C) (hB : Greenian B) (hv : v.valid B)
    (hb : bankHeights v p φ 0 0 L α M) (hM : HarmonicDist M (points B)) {κ : Measure (Reply C)} [IsProbabilityMeasure κ]
    (hg : GreenGiven κ ⊥ Prod.snd (fun _ => M) fun _ => points B) (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) {P : Curve × HField → Prop}
    (hP : ∀ᵐ x ∂paired p.q Word.bare, P x) :
    ∀ᵐ x ∂κ, ∃ w, P w ∧ restrictField N.middle.inside (v.field p φ L α x.2) = restrictField N.middle.inside w.2 := by
  have hpr := N4_1.isProbabilityMeasure_paired hq.1 N1_3.ordered_bare
  have hκ : IsProbabilityMeasure (κ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld N.middle.inside) := LQGMetric.standardBorelSpace_distOn N.middle.inside
  have hr : Measurable fun w : Curve × HField => restrictField N.middle.inside w.2 := (N37_3.measurable_restrict_middle hN).comp measurable_snd
  have h1 : ∀ᵐ r ∂(paired p.q Word.bare).map fun w => restrictField N.middle.inside w.2, ∃ w, P w ∧ r = restrictField N.middle.inside w.2 :=
    N22_1Fin.ae_map_of_ae' hr (stdAe_std _) (stdAe_std _) (hP.mono fun w hw => ⟨w, hw, rfl⟩)
  have h2 := view_ac (l := 0) (r := 0) (κ := κ.map Prod.snd) hC hBC hB hv hb.1 hM (fun ψ => by
    have h3 := hg.2.2 ψ
    obtain ⟨x, hx⟩ := h3.exists
    rw [condExp_bot] at hx
    refine Eq.trans ?_ hx
    exact integral_map measurable_snd.aemeasurable (N25_6Fin.measurable_cis_apply ψ).aestronglyMeasurable) hb.2 hN hNI
  rw [adj_paired hq] at h2
  have hm : Measurable fun k : Fld C => restrictField N.middle.inside (v.field p φ L α k) :=
    (N37_3.measurable_restrict_middle hN).comp (by
      have e : (v.field p φ L α : Fld C → HField) = fun k => viewField v p φ L α (restrictField B k) := funext fun k => viewField_restrict hBC hv hb.1 k
      rw [e]; exact (measurable_viewField hv hb.1).comp (N2_3R.measurable_restrictField hBC))
  exact ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map hm.aemeasurable (h2.ae_le h1))

end IGBlueprint.Lib.N37_4Fin
