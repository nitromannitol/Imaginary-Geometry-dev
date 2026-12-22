import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_GivenBound
import IGBlueprint.Lib.N9_3_CursorFacts
import IGBlueprint.Lib.N9_3_OuterCum
import IGBlueprint.Lib.N9_3_OpenImage
import IGBlueprint.Lib.N9_3_ComposeImage
import IGBlueprint.Lib.N9_3_HitSet
import IGBlueprint.Lib.N9_3_ReadImage
import IGBlueprint.Lib.N9_3_ReadComposite
import IGBlueprint.Lib.N8_2Chain
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N2_6Core

/-! 9.3/30. One launch of a pass hits the ball with small probability. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem map_congr_on {c : Curve} {f g : SphereMap} (h : EqOn f g c.trace) :
    c.map f = c.map g := by
  show Curve.ofFun (f ∘ c.run) = Curve.ofFun (g ∘ c.run)
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by
    rw [show (f ∘ c.run) u = (g ∘ c.run) u from h (mem_image_of_mem _ u.2)])

/-- A bound on the path transfers from `chordal` to `stageLaw`. -/
theorem stageLaw_le_chordal {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) {S : Set Stage}
    (hS : MeasurableSet S) (T : Set Curve) (h : ∀ a : Stage, a.generated → a ∈ S → a.path ∈ T) :
    stageLaw k w S ≤ chordal k w T := by
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := N2_6.isStageLaw_stageLaw hk hw
  have h1 : stageLaw k w S = e.law (X ⁻¹' S) := by
    rw [← hlaw, Measure.map_apply_of_aemeasurable hXa hS]
  have h2 : e.law (X ⁻¹' S) ≤ e.law (X ⁻¹' (Stage.path ⁻¹' T)) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω
    exact fun hm => h _ hω.2 hm
  refine h1.trans_le (h2.trans ((Measure.le_map_apply hXa _).trans ?_))
  rw [hlaw]
  exact Measure.le_map_apply (PathMeasurable.aemeasurable_path hk hw) _

theorem OneLaunch {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hu : ∀ᵐ ω ∂P, (F ω).data.valid) (hf : Pass.fresh P k prior F)
    {n : ℕ} {B C a : ℝ} (hb : ∀ᵐ ω ∂P, (F ω).data.bounded n B)
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {v r : ℝ} {x : ℂ} (hv : 0 < v) (hvr : v < r/4)
    {D : Set X} (hD : MeasurableSet D) {f : X → SphereMap} (hm : Measurable f)
    (hchart : ∀ᵐ ω ∂P, prior ω ∈ D → ∃ U : Region,
      Extended (f (prior ω)) half U ∧ U ⊆ half ∧ pt x ∉ U ∧
      Disjoint (pt '' Metric.ball x r) (f (prior ω) '' closure s.physicalRay)) (j : ℕ) :
    P {ω | prior ω ∈ D ∧ ((F ω).cursor j).done = false ∧ ((F ω).cursor j).w.ready ∧
      ((((sampleStage (k,((F ω).cursor j).w,((F ω).cursor j).h)).path.map
        (f (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty)}
      ≤ ENNReal.ofReal (C * (v/r)^a) := by
  obtain ⟨R, hRm, hR⟩ := ReadImage
  obtain ⟨G, hGm, hG⟩ := ReadComposite hm
  have hfacts := CursorFacts hk s hFk hFs hu hf
  have hHm := HitSet x v
  set H : Set Curve := {c : Curve | (c.finiteTrace ∩ Metric.ball x v).Nonempty} with hHd
  set E : Set Ω := {ω | prior ω ∈ D ∧ ((F ω).cursor j).done = false ∧ ((F ω).cursor j).w.ready ∧
      ((((sampleStage (k,((F ω).cursor j).w,((F ω).cursor j).h)).path.map
        (f (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty)} with hEd
  set S1 : Set Ω := {ω | ((F ω).cursor j).done = false}
  set S2 : Set Ω := {ω | ((F ω).cursor j).w.ready}
  set Q := (P.restrict S1).restrict S2 with hQd
  have hQP : Q ≤ P := Measure.restrict_le_self.trans Measure.restrict_le_self
  set obs := fun ω => (prior ω, (F ω).history j, ((F ω).cursor j).w)
  set stage := fun ω => sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
  have hgiven : Given Q obs stage (fun z => stageLaw k z.2.2) := N8_2Chain.stage_given hk hf j
  have hrec : ∀ ω, (F ω).history j j = ((F ω).cursor j).record := fun ω => by
    show ((F ω).cursor (min j j)).record = _
    rw [min_self]
  set A : Set ((X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage) :=
    {p | p.1.1 ∈ D ∧ (p.1.2.1 j).2.2.1 = false ∧ p.1.2.2.ready ∧
      R (G (p.1.1, (p.1.2.1 j).2.2.2), p.2) ∈ H} with hAd
  have hAm : MeasurableSet A := by
    have h1 : Measurable fun p : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage =>
        p.1.1 := measurable_fst.comp measurable_fst
    have hr : Measurable fun p : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage =>
        p.1.2.1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hd : Measurable fun p : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage =>
        (p.1.2.1 j).2.2.1 := hr.snd.snd.fst
    have hg : Measurable fun p : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage =>
        (p.1.2.1 j).2.2.2 := hr.snd.snd.snd
    have hw : Measurable fun p : (X × (ℕ → Curve × Word × Bool × SphereMap) × Word) × Stage =>
        p.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
    exact (hD.preimage h1).inter ((hd (measurableSet_singleton false)).inter
      ((N62_4.measurableSet_ready_word.preimage hw).inter
      (hHm.preimage (hRm.comp ((hGm.comp (h1.prodMk hg)).prodMk measurable_snd)))))
  have key : ∀ ω, N7_3Geometry.CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j) →
      ((F ω).cursor j).done = false → ContinuousOn (f (prior ω)) (closure half) →
      ContinuousOn (G (prior ω, ((F ω).history j j).2.2.2)) (closure half) ∧
      EqOn (G (prior ω, ((F ω).history j j).2.2.2))
        (f (prior ω) ∘ ((F ω).cursor j).chart) (closure half) := by
    intro ω hg hd hfc
    have hmap := (OpenImage hg hd).2.1
    obtain ⟨y, α, _, hc, _⟩ := hg.chart_spec hd
    have hgc : EqOn ((F ω).history j j).2.2.2 ((F ω).cursor j).chart (closure half) :=
      fun z hz => N7_3OnePass.history_chart ⟨z, hz⟩
    have hgm : MapsTo ((F ω).history j j).2.2.2 (closure half) (closure half) := fun z hz => by
      rw [hgc hz]; exact hmap hz
    have h1 := hG (prior ω) hfc _ hgm
    have h2 : EqOn (G (prior ω, ((F ω).history j j).2.2.2))
        (f (prior ω) ∘ ((F ω).cursor j).chart) (closure half) := fun z hz =>
      (h1 hz).trans (congrArg (f (prior ω)) (hgc hz))
    exact ⟨(hfc.comp hc hmap).congr h2, h2⟩
  have hfib : ∀ᵐ ω ∂Q, stageLaw k (obs ω).2.2 {y | (obs ω, y) ∈ A}
      ≤ ENNReal.ofReal (C * (v/r)^a) := by
    filter_upwards [ae_mono hQP hfacts, ae_mono hQP hb, ae_mono hQP hchart] with ω hω hbω hch
    by_cases hA : prior ω ∈ D ∧ ((F ω).cursor j).done = false ∧ ((F ω).cursor j).w.ready
    swap
    · have e : {y | (obs ω, y) ∈ A} = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hA ⟨hy.1, ?_, hy.2.2.1⟩
        have h := hy.2.1
        change ((F ω).history j j).2.2.1 = false at h
        rw [hrec] at h
        exact h
      rw [e, measure_empty]; exact zero_le
    obtain ⟨hD', hd, hr⟩ := hA
    have hg := (hω j).1
    obtain ⟨⟨V, hV, hVs⟩, hmap, hray⟩ := OpenImage hg hd
    obtain ⟨U, hU, hUs, hxU, hdisj⟩ := hch hD'
    obtain ⟨hcomp, hsub⟩ := ComposeImage hU hUs hV hVs hmap
    obtain ⟨hGc, hGφ⟩ := key ω hg hd hU.2
    have hss : s.opp.opp = s := by cases s <;> rfl
    have h1 := hstrip ((F ω).cursor j).w s.opp hr hg.word_ok.2
      (by rw [hss]; exact OuterCum hg hd hbω.2)
      (f (prior ω) ∘ ((F ω).cursor j).chart) (f (prior ω) '' V) hcomp hsub x v r hv hvr
      (fun h => hxU (by
        obtain ⟨p, hp, hpe⟩ := h
        exact hpe ▸ hU.1.2.2.1.mapsTo (hVs hp)))
      (by
        rw [hss]
        refine hdisj.mono_right ?_
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, hray hp, rfl⟩)
    have hprob : IsProbabilityMeasure (chordal k ((F ω).cursor j).w) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
    have hSm : MeasurableSet {y : Stage | R (G (prior ω, ((F ω).history j j).2.2.2), y) ∈ H} :=
      hHm.preimage (hRm.comp (measurable_const.prodMk measurable_id))
    refine (measure_mono (show {y | (obs ω, y) ∈ A}
      ⊆ {y : Stage | R (G (prior ω, ((F ω).history j j).2.2.2), y) ∈ H} from
        fun y hy => hy.2.2.2)).trans ?_
    refine (stageLaw_le_chordal hk.1 hr.1 hSm
      {c | ((c.map (f (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty}
      (fun b hbg hbS => ?_)).trans ?_
    · change R (G (prior ω, ((F ω).history j j).2.2.2), b) ∈ H at hbS
      rw [hR _ hGc b hbg, map_congr_on (hGφ.mono (N7_3Geometry.path_in_closure_half hbg))] at hbS
      exact hbS
    · rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k ((F ω).cursor j).w) _)]
      exact ENNReal.ofReal_le_ofReal h1
  have hbound := GivenBound hgiven hAm hfib
  have h1 : E = E ∩ S1 := (inter_eq_left.2 fun ω h => h.2.1).symm
  have h2 : E = E ∩ S2 := (inter_eq_left.2 fun ω h => h.2.2.1).symm
  have hPQ : P E ≤ Q E :=
    calc P E = P (E ∩ S1) := congrArg P h1
      _ ≤ (P.restrict S1) E := Measure.le_restrict_apply _ _
      _ = (P.restrict S1) (E ∩ S2) := congrArg _ h2
      _ ≤ Q E := Measure.le_restrict_apply _ _
  have hEA : Q E ≤ Q {ω | (obs ω, stage ω) ∈ A} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_mono hQP hfacts, ae_mono hQP hchart] with ω hω hch
    intro hE
    obtain ⟨hD', hd, hr, hit⟩ := hE
    obtain ⟨U, hU, _⟩ := hch hD'
    obtain ⟨hGc, hGφ⟩ := key ω (hω j).1 hd hU.2
    have hgen : (stage ω).generated := ((hω j).2.2 hd hr).1
    refine ⟨hD', ?_, hr, ?_⟩
    · show ((F ω).history j j).2.2.1 = false
      rw [hrec]; exact hd
    · show R (G (prior ω, ((F ω).history j j).2.2.2), stage ω) ∈ H
      rw [hR _ hGc _ hgen, map_congr_on (hGφ.mono (N7_3Geometry.path_in_closure_half hgen))]
      exact hit
  refine hPQ.trans (hEA.trans (hbound.trans ?_))
  exact mul_le_of_le_one_right (zero_le) ((hQP _).trans prob_le_one)

end IGBlueprint.Lib.N9_3
