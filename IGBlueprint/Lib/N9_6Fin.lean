import IGBlueprint.Lib.N9_6FinNeg
import IGBlueprint.Lib.N9_6FinDcn
import IGBlueprint.Lib.N6_5Closed

/-!
# Node 9.6: conditioning on one side

`n9_6`: the frozen statement of node 9.6. A profile with one required wall `u` on the left and the weight `r`
on the right has a finite signed law; ordinary conditioning on avoidance of the left shore is possible exactly
when both ends of `u` are nonnegative, and then gives the signed law; the signed law is always the setwise
limit of ordinary conditioning with repaired ends; it is transported by reversal and by charts.
All negative ends are changed at once; the tightness comes from the balance identity of node 7.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_6Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {s : Side}

/-- **The limit of ordinary conditioning with repaired ends**, and finiteness of the signed law. -/
theorem limit_one (hk : ordinary k) (hp : p.valid) (h1 : p.one = some s) :
    p.weighted k univ < ⊤ ∧ p.limitOrdinary k := by
  have key : ∀ a b, p.shrinking a b → p.weighted k univ < ⊤ ∧ (∀ n, 0 < (p.cutoff (a n) (b n)).mass k) ∧
      Setwise atTop (fun n => (p.cutoff (a n) (b n)).ordinaryLaw k) (p.Q k) := by
    intro a b hs
    have hv : ∀ n, (p.cutoff (a n) (b n)).valid := fun n => by rw [cutoff_eq]; exact pmend_valid hp (hs.1 n)
    have he : ∀ n, (p.cutoff (a n) (b n)).endsOK := fun n s _ => repair_ends _ _
    have h2 := fun n => ok1 hk (hv n) (he n)
    have e : (fun n => (p.cutoff (a n) (b n)).ordinaryLaw k) = fun n => (p.cutoff (a n) (b n)).Q k :=
      funext fun n => (h2 n).2.1
    rw [e]
    simp only [cutoff_eq] at h2 he ⊢
    obtain ⟨h3, h4⟩ := change_lim hk hp h1 hs _ _ he
    exact ⟨h3, fun n => (h2 n).2.2, h4⟩
  obtain ⟨a, b, hs⟩ := exists_shrink hp
  exact ⟨(key a b hs).1, fun a b hs => (key a b hs).2⟩

/-- **The criterion of ordinary conditioning.** -/
theorem crit_one (hk : ordinary k) (hp : p.valid) (h1 : p.one = some s) : p.ordinaryCriterion k := by
  have h2 : 0 < p.mass k ↔ p.endsOK :=
    ⟨fun h => by by_contra hc; exact h.ne' (mass_zero_one hk hp h1 hc), fun h => (ok1 hk hp h).2.2⟩
  refine ⟨h2, fun h => (ok1 hk hp (h2.1 h)).2.1, fun h => ?_⟩
  have h3 : 0 < p.mass k := by rw [h]; exact one_pos
  rw [← (ok1 hk hp (h2.1 h3)).2.1]
  have ho : (p.actual k).ordered := by
    unfold Profile.actual; rw [wordFor_eq hp]; exact Shp.ordered _ _
  have := StageLaw.isProbabilityMeasure_chordal hk.1 ho
  have hm : MeasurableSet {c | p.avoids c} := measurableSet_avS p.required
  have h4 : p.restricted k = chordal k (p.actual k) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have h5 : chordal k (p.actual k) {c | p.avoids c} = 1 := by
      have h6 : p.restricted k univ = 1 := h
      rwa [Profile.restricted, Measure.restrict_apply_univ] at h6
    exact (prob_compl_eq_zero_iff hm).2 h5
  show _ = (p.restricted k univ)⁻¹ • p.restricted k
  rw [show p.restricted k univ = 1 from h, inv_one, one_smul, h4]

/-- **The transport of the signed law** by reversal and in every chart. -/
theorem transports_one (hk : ordinary k) (hp : p.valid) (hf : p.weighted k univ < ⊤) : p.transports k := by
  have h1 := rev_Q N6_5Fin.Closed.n6_5 hk hp
  refine ⟨h1, fun U x y f hf' => ?_⟩
  have hfc : ContinuousOn f (closure half) := hf'.1.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr : ∀ᵐ c ∂p.Q k, c.trace ⊆ closure half :=
    (Q_facts hk hp hf).2.1.ae_le ((part_mid hk hp).mono fun c hc => hc.1.1.2.2)
  have hg : ContinuousOn (f ∘ exchange) (closure half) :=
    hfc.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have htr' : ∀ᵐ c ∂(p.Q k).map changeEnds, c.trace ⊆ closure half :=
    (ae_map_iff N17_2Rev.measurable_changeEnds.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
      (htr.mono fun c hc => N17_2Ends.trace_changeEnds_subset hc)
  rw [← h1]
  unfold backwards inChart reverseLaw
  rw [AEMeasurable.map_map_of_aemeasurable N17_2Rev.continuous_rev.measurable.aemeasurable
      (N17_2Chart.aemeasurable_map hK hfc htr),
    AEMeasurable.map_map_of_aemeasurable (N17_2Chart.aemeasurable_map hK hg htr')
      N17_2Rev.measurable_changeEnds.aemeasurable]
  exact Measure.map_congr (htr.mono fun c hc => (changeEnds_map hc hfc).symm)

/-- Node 9.6 for every profile with one required wall, on either side. -/
theorem one_side (hk : ordinary k) (hp : p.valid) (h1 : p.one = some s) :
    p.finiteTilt k ∧ p.ordinaryCriterion k ∧ p.limitOrdinary k ∧ p.transports k := by
  obtain ⟨hf, hl⟩ := limit_one hk hp h1
  exact ⟨tilt hk hp hf, crit_one hk hp h1, hl, transports_one hk hp hf⟩

/-- **Node 9.6.** -/
theorem n9_6 (k : ℝ) (u : Wall) (r : ℝ) (hk : ordinary k) (hu : u.valid) (hr : -2 < r) :
    let p := oneWall .left u r
    p.finiteTilt k ∧ p.ordinaryCriterion k ∧ p.limitOrdinary k ∧ p.transports k := by
  refine one_side (s := .left) hk ⟨fun d => ?_, fun _ => hr⟩ rfl
  cases d
  · exact hu
  · exact zero_valid

end IGBlueprint.Lib.N9_6Fin
