import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.Lib.N7_2
import IGBlueprint.Lib.N7_2Root
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Raw

/-!
# Node 9.4, piece `turn`

A two wall law `Q` is sent by the reversal to the law of the turned profile: the weighted laws are
proportional by node 7.2, so their normalizations agree.  In a strip chart the same identity
reads backwards, because reversing and exchanging the curve cancels the exchange in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

theorem turn_normalize_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    {f : X → Y} (hf : Measurable f) : (normalize μ).map f = normalize (μ.map f) := by
  unfold normalize
  rw [Measure.map_smul, Measure.map_apply hf MeasurableSet.univ, preimage_univ]
  exact hf.aemeasurable

theorem turn_normalize_smul {X : Type} [MeasurableSpace X] (ν : Measure X) {a : ℝ≥0}
    (ha : 0 < a) : normalize (a • ν) = normalize ν := by
  unfold normalize
  have h0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have e : a • ν = (a : ℝ≥0∞) • ν := rfl
  rw [e, Measure.smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.coe_ne_top), smul_smul]
  congr 1
  rw [mul_comm ((a : ℝ≥0∞))⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, mul_one]

/-- Piece `turn` of node 9.4. -/
theorem turn {k : ℝ} (hk : ordinary k) (hg : AllGood k) : Turn k := by
  intro p hp hn
  have h72 := N7_2.n7_2_of_reversal k p hk hp
    (N7_2Root.reversal_of_four k hk
      (fun w hw h => ((N7_1.n7_1_of N7_1R.core_reversal_four).2.1 w hw h).1))
  have hrev : reverseLaw (p.Q k) = p.turned.Q k := by
    obtain ⟨a, ha, e⟩ := h72.2.2.2.1
    have hm : Measurable changeEnds := N17_2Rev.measurable_changeEnds
    unfold Profile.Q reverseLaw
    rw [turn_normalize_map _ hm]
    change normalize (reverseLaw (p.weighted k)) = _
    rw [e, turn_normalize_smul _ ha]
  refine ⟨hrev, fun U x y f hf => ?_⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hac : p.Q k ≪ p.reference k := by
    unfold Profile.Q normalize Profile.weighted weight
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have htr : ∀ᵐ c ∂p.Q k, c.trace ⊆ closure half :=
    hac.ae_le (h72.2.1.mono fun c h => h.1.1.2.2)
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hgc : ContinuousOn (f ∘ exchange) (closure half) :=
    hfc.comp hex N17_2Raw.mapsTo_exchange
  have hce : Measurable changeEnds := N17_2Rev.measurable_changeEnds
  have hrv : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have h1 : AEMeasurable (fun c : Curve => c.map f) (p.Q k) :=
    N17_2Chart.aemeasurable_map hK hfc htr
  have htr' : ∀ᵐ c ∂p.turned.Q k, c.trace ⊆ closure half := by
    rw [← hrev]
    refine (ae_map_iff hce.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [htr] with c hc
    intro z hz
    have h2 : (changeEnds c).trace ⊆ closure half := by
      unfold changeEnds
      have h3 := N17_2Raw.trace_rev_subset isClosed_closure hc
      rw [N17_2Chart.map_eq hK h3 hex, N19_2.trace_ofRaw]
      rintro _ ⟨v, rfl⟩
      exact N17_2Raw.mapsTo_exchange (h3 (N17_2Chart.rep_mem_trace _ v))
    exact h2 hz
  have h4 : AEMeasurable (fun c : Curve => c.map (f ∘ exchange)) ((p.Q k).map changeEnds) := by
    have h := N17_2Chart.aemeasurable_map hK hgc htr'
    rw [← hrev] at h
    exact h
  unfold backwards inChart
  rw [← hrev]
  unfold reverseLaw
  rw [AEMeasurable.map_map_of_aemeasurable hrv.aemeasurable h1,
    AEMeasurable.map_map_of_aemeasurable h4 hce.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [htr] with c hc
  change (c.map f).rev = (changeEnds c).map (f ∘ exchange)
  have h3 := N17_2Raw.trace_rev_subset isClosed_closure hc
  unfold changeEnds
  rw [N17_2Chart.map_map hK hK h3 hex N17_2Raw.mapsTo_exchange hgc,
    N3_2.rev_map hK hc hfc]
  refine N17_2Chart.map_congr h3 fun z _ => ?_
  simp [N3_2.exchange_exchange]

end IGBlueprint.Lib.N9_4
