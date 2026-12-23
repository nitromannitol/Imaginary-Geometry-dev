import IGBlueprint.Lib.N9_4FinInd
import IGBlueprint.Lib.N7_2Fin
import IGBlueprint.Lib.N3_2Closed

/-!
# Node 9.4: reversal of the signed law, and the limit of ordinary conditioning

`rev_Q`, `transports_of`: the signed law of the turned profile. `limit_of`: conditioning the cut-off
profiles converges setwise to the signed law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The statement of 6.5. -/
abbrev H65 : Prop := ∀ (k : ℝ) (w : Word), flowing k → w.legal → w.atMostOne → ReversalByPowers k w

/-- **The reversed signed law.** -/
theorem rev_Q (h65 : H65) (hk : ordinary k) (hp : p.valid) : reverseLaw (p.Q k) = p.turned.Q k := by
  have h := (n7_2_of h65 k p hk hp).2.2.2.1
  have e : reverseLaw (normalize (p.weighted k)) = normalize (reverseLaw (p.weighted k)) := by
    unfold reverseLaw normalize
    rw [Measure.map_smul (hf := N17_2Rev.measurable_changeEnds.aemeasurable),
      Measure.map_apply N17_2Rev.measurable_changeEnds MeasurableSet.univ, preimage_univ]
  exact e.trans (norm_prop h)

/-- Reading the exchanged reversal through the exchange is the reversal. -/
theorem changeEnds_map {c : Curve} (hc : c.trace ⊆ closure half) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) : (changeEnds c).map (f ∘ exchange) = (c.map f).rev := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hr : c.rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact hc
  have hx : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  unfold changeEnds
  rw [N17_2Chart.map_map hK hK hr hx N17_2Raw.mapsTo_exchange (hf.comp hx N17_2Raw.mapsTo_exchange),
    N3_2.rev_map hK hc hf]
  exact N17_2Chart.map_congr hr fun x _ => congrArg f (N3_2.exchange_exchange x)

/-- **The transport of the signed law in every chart.** -/
theorem transports_of (h65 : H65) (hk : ordinary k) (hp : p.valid) (hQ : ∀ᵐ M ∂p.Q k, Middle M) :
    p.transports k := by
  have h1 := rev_Q h65 hk hp
  refine ⟨h1, fun U x y f hf => ?_⟩
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr : ∀ᵐ c ∂p.Q k, c.trace ⊆ closure half := hQ.mono fun M hM => hM.1.2.2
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

/-! ### The limit of ordinary conditioning -/

theorem repair_ends {u : Wall} (a b : ℝ) : (u.repair a b).endsOK := by
  unfold Wall.repair
  have e1 : ∀ a, (u.changeBottom a).bottom = -u.bottom := fun a => rfl
  have e2 : ∀ (v : Wall) b, (v.changeTop b).bottom = v.bottom := fun v b => rfl
  constructor <;> by_cases h1 : u.bottom < 0 <;> by_cases h2 : u.top < 0 <;>
    simp only [h1, h2, ite_true, ite_false, e1, e2, changeTop_top, changeBottom_top] <;> linarith

/-- **The signed law is the limit of ordinary conditioning.** -/
theorem limit_of (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : p.limitOrdinary k := by
  intro a b hs
  have hv : ∀ n, (p.cutoff (a n) (b n)).valid := fun n => by rw [cutoff_eq]; exact pmend_valid hp (hs.1 n)
  have he : ∀ n, (p.cutoff (a n) (b n)).endsOK := fun n s _ => repair_ends _ _
  have h2 := fun n => ok_ends h74 hk (hv n) h1 (he n)
  refine ⟨fun n => (h2 n).2.2, ?_⟩
  have e : (fun n => (p.cutoff (a n) (b n)).ordinaryLaw k) = fun n => (p.cutoff (a n) (b n)).Q k :=
    funext fun n => (h2 n).2.1
  rw [e]
  simp only [cutoff_eq] at h2 ⊢
  exact (change_lim h74 hk hp h1 hs _ _ (fun n => (h2 n).1.fin) fun n => (h2 n).1.stat).2

/-! ### The criterion of ordinary conditioning -/

/-- **The criterion**, given that a negative end excludes avoidance. -/
theorem crit_of (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none)
    (hneg : ¬ p.endsOK → p.mass k = 0) : p.ordinaryCriterion k := by
  have h2 : 0 < p.mass k ↔ p.endsOK :=
    ⟨fun h => by by_contra hc; exact h.ne' (hneg hc), fun h => (ok_ends h74 hk hp h1 h).2.2⟩
  refine ⟨h2, fun h => (ok_ends h74 hk hp h1 (h2.1 h)).2.1, fun h => ?_⟩
  have h3 : 0 < p.mass k := by rw [h]; exact one_pos
  rw [← (ok_ends h74 hk hp h1 (h2.1 h3)).2.1]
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

end IGBlueprint.Lib.N9_4Fin
