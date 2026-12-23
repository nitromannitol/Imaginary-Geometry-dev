import IGBlueprint.Lib.N11_3FinArc
import IGBlueprint.Lib.N11_3FinVer
import IGBlueprint.Lib.N11_2Fin
import IGBlueprint.Lib.N11_2FinRestA
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.S11BoxData

/-! # Node 11.3: arrivals -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N11_1FinDefs (Fine)

local notation "I" => unitInterval

section meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem meas_finish {A : Set Sph} (hA : IsClosed A) : MeasurableSet {c : Curve | c.finish ∈ A} :=
  N1_1.measurable_finish hA.measurableSet

theorem meas_start {A : Set Sph} (hA : IsClosed A) : MeasurableSet {c : Curve | c.start ∈ A} :=
  N1_1.measurable_start hA.measurableSet

theorem meas_follows {T : Tube} (hT : T.valid) : MeasurableSet {c : Curve | T.follows c} :=
  (N11_2FinRest.isOpen_follows hT).measurableSet

theorem meas_first {A : Set Sph} (hA : IsClosed A) : MeasurableSet {c : Curve | c.through A = c} :=
  measurableSet_eq_fun (N37_3.measurable_through hA) measurable_id

end meas

instance : MeasurableSpace.CountablyGenerated Curve := inferInstance

variable {n N : ℕ} {k δ B : ℝ}

/-- The arcs which end at the point `q`. -/
def ArA (T : Tube) (q : Sph) : Set Curve :=
  {x | x.through {q} = x ∧ x.finish = q ∧ T.follows x ∧ x.start ≠ q}

theorem arA_arcs {T : Tube} (hT : T.valid) (q : Sph) : Arcs {q} (ArA T q) where
  closed := isClosed_singleton
  meas := (meas_first isClosed_singleton).inter ((meas_finish isClosed_singleton).inter
    ((meas_follows hT).inter (meas_start (A := {q}) isClosed_singleton).compl))
  first _ h := h.1
  fin _ h := h.2.1
  st _ h := h.2.2.2

/-- **The completed law is the law of the arcs.** -/
theorem complete_arcs (hk : ordinary k) {d : ChordData} (hd : d.good) {T : Tube} (hT : T.valid) {q : Sph}
    (hq : d.goal = q) (hu : ∀ u ∈ closure half, d.f u = q → u = pole) : T.complete d k = arcs k d {q} (ArA T q) := by
  have hw : d.w.ready := hd.1
  have hfc : ContinuousOn d.f (closure half) := hd.2.1.2
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map half_compact hfc (ae_trace_half hk hw)
  have hthr : Measurable fun c : Curve => c.through {q} := N37_3.measurable_through isClosed_singleton
  have hΦ := arA_arcs hT q
  have hg : AEMeasurable (fun c : Curve => (c.map d.f).through {q}) (chordal k d.w) := hthr.comp_aemeasurable hfm
  have e2 : (d.law k).map (fun c => c.through {q}) = (chordal k d.w).map fun c => (c.map d.f).through {q} := by
    show ((chordal k d.w).map fun c => c.map d.f).map _ = _
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable hfm]; rfl
  have hE : NullMeasurableSet {c : Curve | c.finish = pole ∧ T.follows (c.map d.f)} (chordal k d.w) :=
    N15_3.measurableSet_finish_pole.nullMeasurableSet.inter (hfm.nullMeasurableSet_preimage (meas_follows hT))
  rw [arcs, e2]
  unfold Tube.complete inChart
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hfm.mono_measure Measure.restrict_le_self) hA, Measure.restrict_apply₀' hE,
    Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hg (hA.inter hΦ.meas)]
  refine measure_congr ?_
  filter_upwards [ae_fine_path hk hw] with c ⟨a, ha, e, _⟩
  obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.reg.gen ha.reg.pos
  have hγ := p.cont
  have hfγ : ContinuousOn (d.f ∘ γ) I := hfc.comp hγ p.shut
  have hc : c = Curve.ofFun γ := e.symm.trans p.path
  have hmp : c.map d.f = Curve.ofFun (d.f ∘ γ) := by
    rw [hc]; exact map_path hγ (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv))
  obtain ⟨b1, b2⟩ := ends_ofFun hfγ
  have h0 : (c.map d.f).start ≠ q := by
    rw [hmp, b1]
    intro h
    have := hu _ (p.shut 0 ⟨le_rfl, zero_le_one⟩) h
    exact p.ne_pole 0 ⟨le_rfl, one_pos⟩ this
  have hI1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hf1 : c.finish = pole ↔ (c.map d.f).finish = q := by
    rw [hc, ← hc, hmp, b2, hc, (ends_ofFun hγ).2]
    exact ⟨fun h => by show d.f (γ 1) = q; rw [h]; exact hq, fun h => hu _ (p.shut 1 hI1) h⟩
  have hth : (c.map d.f).through {q} = c.map d.f := by
    obtain ⟨τ, hτ, a1, a2, a3⟩ := through_spec hfγ (isClosed_singleton (x := q))
    have h1 : τ = 1 := by
      by_contra h
      have h2 := lt_of_le_of_ne hτ.2 h
      exact p.ne_pole τ ⟨hτ.1, h2⟩ (hu _ (p.shut τ hτ) (a2 h2))
    rw [hmp, a3, h1, upTo_one]
  refine propext ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · show (c.map d.f).through {q} ∈ A ∩ ArA T q
    rw [hth]
    exact ⟨h1, hth, hf1.1 h2, h3, h0⟩
  · change (c.map d.f).through {q} ∈ A at h1
    change ((c.map d.f).through {q}).finish = q at h3
    change T.follows ((c.map d.f).through {q}) at h4
    rw [hth] at h1 h3 h4
    exact ⟨h1, hf1.2 h3, h4⟩

theorem complete_le (hk : ordinary k) {d : ChordData} (hd : d.good) (T : Tube) : T.complete d k univ ≤ 1 := by
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  have h1 : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  unfold Tube.complete inChart
  rw [Measure.map_apply_of_aemeasurable (h1.mono_measure Measure.restrict_le_self) MeasurableSet.univ]
  exact (Measure.restrict_apply_le _ _).trans prob_le_one

end IGBlueprint.Lib.N11_3Fin
