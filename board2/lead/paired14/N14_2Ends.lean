import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N14_2NoReturn
import IGBlueprint.Lib.N1_1First
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N4_3Start

/-! Reading the endpoint condition on each coordinate of the plane pair. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

private theorem ends_set_eq :
    {c : Curve | c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace} =
      {c | c.start = pt 0} ∩ ({c | c.finish = pole} ∩ {c | 1 ≤ c.firstTime {pole}}) := by
  ext c
  constructor
  · rintro ⟨h₀,h₁,h⟩
    refine ⟨h₀,h₁,N1_1.ft_ge le_rfl fun t ht => ?_⟩
    by_contra! ht1
    have ht0 : 0 < t := lt_of_le_of_ne bot_le fun e => by
      rw [← e,N7_1C.rep_zero,← Curve.start,h₀] at ht
      exact OnePoint.coe_ne_infty _ ht
    exact rep_avoids h ⟨ht0,ht1⟩ ht
  · rintro ⟨h₀,h₁,h⟩
    refine ⟨h₀,h₁,?_⟩
    rintro ⟨s,hs,hp⟩
    let t : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
    exact N1_1.rep_ne_before (c := c) (w := t) (hs.2.trans_le h)
      ((N1_2.run_eq_rep _ _).symm.trans hp)

private theorem measurable_pole_time : Measurable (fun c : Curve => c.firstTime {pole}) :=
  N37_3.measurable_firstTime (A := {pole}) isClosed_singleton

theorem measurable_ends :
    MeasurableSet {c : Curve | c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace} := by
  rw [ends_set_eq]
  exact (N4_3Start.continuous_start.measurable (measurableSet_singleton _)).inter
    ((N17_2Ends.continuous_finish.measurable (measurableSet_singleton _)).inter
      (measurable_pole_time measurableSet_Ici))

theorem both_ends {P : Measure (Curve × Curve)}
    (he : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    (∀ᵐ c ∂P.map Prod.fst, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
    (∀ᵐ c ∂P.map Prod.snd, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) := by
  constructor
  · exact (ae_map_iff measurable_fst.aemeasurable measurable_ends).2
      (he.mono fun z h => h z.1 (by simp))
  · exact (ae_map_iff measurable_snd.aemeasurable measurable_ends).2
      (he.mono fun z h => h z.2 (by simp))

theorem transformed_ends {P : Measure (Curve × Curve)} [IsProbabilityMeasure P]
    (he : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (Prod.map (dilate ha) (dilate ha)) = P) :
    ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      (reverseInversion c).start = pt 0 ∧ (reverseInversion c).finish = pole ∧
        pole ∉ (reverseInversion c).openTrace := by
  obtain ⟨hL,hR⟩ := both_ends he
  have hL' := no_return hL (fun a ha => by
    let d := dilate ha
    let E := d.prodCongr d
    calc
      (P.map Prod.fst).map d = P.map (d ∘ Prod.fst) := Measure.map_map d.measurable measurable_fst
      _ = (P.map E).map Prod.fst := (Measure.map_map measurable_fst E.measurable).symm
      _ = _ := congrArg (fun Q : Measure (Curve × Curve) => Q.map Prod.fst) (hs a ha))
  have hR' := no_return hR (fun a ha => by
    let d := dilate ha
    let E := d.prodCongr d
    calc
      (P.map Prod.snd).map d = P.map (d ∘ Prod.snd) := Measure.map_map d.measurable measurable_snd
      _ = (P.map E).map Prod.snd := (Measure.map_map measurable_snd E.measurable).symm
      _ = _ := congrArg (fun Q : Measure (Curve × Curve) => Q.map Prod.snd) (hs a ha))
  filter_upwards [he,ae_of_ae_map measurable_fst.aemeasurable hL',
      ae_of_ae_map measurable_snd.aemeasurable hR'] with z hz hl hr c hc
  obtain ⟨h₀,h₁,_⟩ := hz c hc
  apply inverted_endpoints h₀ h₁
  simp only [mem_insert_iff,mem_singleton_iff] at hc
  rcases hc with rfl|rfl
  · exact hl
  · exact hr

end IGBlueprint.Lib.N14_2
