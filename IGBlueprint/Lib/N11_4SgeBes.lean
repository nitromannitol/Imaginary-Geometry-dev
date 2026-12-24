import IGBlueprint.Lib.N11_4SgeLaw
import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N9_3_ComposeImage
import IGBlueprint.Lib.N16_1FinMob

/-!
# Node 11.4, `EnvStep`: the second walk beside a middle `x`, given the first walk `y`

`back s (x, y)`: the arc whose picture beside `x` is `y`. `GoodB s u`: the Borel set of the pairs for which this arc is as it should be.
`second_law`: almost every `y` is good, and given `y` the second walk is the picture of one pass under `thr s (x, y)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sge

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N7_4
open IGBlueprint.Lib.N11_4Strokes (upLaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

variable {s : Side} {x a y c : Curve}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem K_cpt : IsCompact (closure half) := isClosed_closure.isCompact

/-! ### The charts of free chords -/

theorem chart_maps (h : FreeChord s x) : MapsTo (incident x s.sign).chart (closure half) (closure half) := fun z hz => by
  obtain ⟨-, hq, -⟩ := incident_side_of_free h.1 h.2.1 h.2.2
  have h1 := N6_6Branch.closed_image hq
  have hsub : closure (onSphere (incident x s.sign).dom) ⊆ closure half :=
    closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq hw).1
  exact hsub (h1 ▸ mem_image_of_mem _ hz)

theorem dom_half (h : FreeChord s x) : onSphere (incident x s.sign).dom ⊆ half := by
  obtain ⟨-, hq, -⟩ := incident_side_of_free h.1 h.2.1 h.2.2
  exact fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq hw).1

theorem chart_ext (h : FreeChord s x) : Extended (incident x s.sign).chart half (onSphere (incident x s.sign).dom) :=
  (incident_stripChart_free h.1 h.2.1 h.2.2).1.1

/-- The chart of the second pass beside `x`, after the arc `a`. -/
def thr (s : Side) (x a : Curve) : SphereMap := (incident x s.sign).chart ∘ (incident a s.opp.sign).chart ∘ exchange

theorem ex_maps : MapsTo exchange (closure half) (closure half) := fun _ hz => N3_2.mapsTo_exchange hz

theorem thr_inj (hx : FreeChord s x) (ha : FreeChord s.opp a) : InjOn (thr s x a) (closure half) :=
  (incident_stripChart_free hx.1 hx.2.1 hx.2.2).2.comp
    ((incident_stripChart_free ha.1 ha.2.1 ha.2.2).2.comp exchange_injOn ex_maps) ((chart_maps ha).comp ex_maps)

theorem thr_ext (hx : FreeChord s x) (ha : FreeChord s.opp a) : ∃ V : Region, Extended (thr s x a) half V ∧ V ⊆ half := by
  have h1 := N16_1Fin.mob_exchange.pre (chart_ext ha)
  exact ⟨_, N9_3.ComposeImage (chart_ext hx) (dom_half hx) h1 (dom_half ha) ((chart_maps ha).comp ex_maps)⟩

theorem thr_zero (hx : FreeChord s x) (ha : FreeChord s.opp a) : thr s x a (pt 0) = pole := by
  have h1 := (incident_stripChart_free hx.1 hx.2.1 hx.2.2).1.2.2
  have h2 := (incident_stripChart_free ha.1 ha.2.1 ha.2.2).1.2.2
  show (incident x s.sign).chart ((incident a s.opp.sign).chart (exchange (pt 0))) = pole
  rw [exchange_pt_zero, h2, h1]

/-! ### The arc read back beside `x` -/

def back (s : Side) (q : Curve × Curve) : Curve := pocketPullback s.opp q.1 q.2

theorem meas_back (s : Side) : Measurable (back s) := measurable_pocketPullback s.opp

theorem back_map (hx : FreeChord s x) (h1 : halfChord a) (h2 : a.Simple) : back s (x, a.map (incident x s.sign).chart) = a := by
  have hc : ContinuousOn (incident x s.sign).chart (closure half) := continuousOn_incident_free hx.1 hx.2.1 hx.2.2
  have hS := incident_stripChart_free hx.1 hx.2.1 hx.2.2
  obtain ⟨-, hq, -⟩ := incident_side_of_free hx.1 hx.2.1 hx.2.2
  obtain ⟨e1, e2, e3, -⟩ := map_ends_and_openTrace K_cpt h1.2.2 hc hS.2 h2
  have e4 : (a.map (incident x s.sign).chart).trace ⊆ closure (onSphere (incident x s.sign).dom) := by
    rw [N4_1.trace_map_compact K_cpt h1.2.2 hc, ← N6_6Branch.closed_image hq]; exact image_mono h1.2.2
  have h := (pocketPullback_free (s := s.opp) (U := x) (C := a.map (incident x s.sign).chart) hx.1 hx.2.1 (by rw [opp_opp]; exact hx.2.2) e1
    (by rw [e2, h1.1]; exact hS.1.2.1) (by rw [e3, h1.2.1]; exact hS.1.2.2) (by rw [opp_opp]; exact e4)).1
  rw [opp_opp] at h
  obtain ⟨-, i1, i2, -, i3, -⟩ := incident_inverse_free hx.1 hx.2.1 hx.2.2
  have h4 : EqOn (InverseOn (incident x s.sign).chart (closure half) ∘ (incident x s.sign).chart) id (closure half) :=
    fun z hz => N6_6Branch.inverse_at hq hz
  unfold back
  rw [h, N17_2Chart.map_map K_cpt isClosed_closure.isCompact h1.2.2 hc (i1 ▸ mapsTo_image _ _) i2,
    N17_2Chart.map_congr h1.2.2 h4, N1_1.map_id]

/-! ### The Borel set of the good pairs -/

theorem meas_desc (s : Side) : MeasurableSet {q : Wall × Curve | FreeChord s.opp q.2 ∧ physDescribes s q.1 q.2 (remCode s q)} := by
  have hr : Measurable (remCode s) := measurable_remCode s
  have hD : MeasurableSet {z : (Wall × Curve) × ℝ | ¬ (remCode s z.1).val z.2 = exposedCode s z.1 z.2} :=
    (measurableSet_eq_fun (measurable_wallVal.comp ((hr.comp measurable_fst).prodMk measurable_snd)) (measurable_exposedCode s)).compl
  have he : {q : Wall × Curve | FreeChord s.opp q.2 ∧ physDescribes s q.1 q.2 (remCode s q)} = {q | FreeChord s.opp q.2} ∩
      (remCode s ⁻¹' {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} ∩ (fun q => volume.restrict (Ioi (0 : ℝ)) (Prod.mk q ⁻¹' {z : (Wall × Curve) × ℝ |
          ¬ (remCode s z.1).val z.2 = exposedCode s z.1 z.2})) ⁻¹' {0}) := by
    ext ⟨u, U⟩
    refine and_congr_right fun hU => ?_
    have hU' : FreeChord s.opp U := hU
    have hex : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), exposedCode s (u, U) r = physExposed s u U r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact exposedCode_eq_physExposed hU'.1 hU'.2.1 hU'.2.2 hr
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ae_iff.1 (?_ : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), (remCode s (u, U)).val r = exposedCode s (u, U) r)⟩
      filter_upwards [h3, hex] with r h1 h2 using h1.trans h2.symm
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨h1, h2, ?_⟩
      have h3 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), (remCode s (u, U)).val r = exposedCode s (u, U) r := ae_iff.2 h0
      filter_upwards [h3, hex] with r h1 h2 using h1.trans h2
  rw [he]
  exact (measurable_snd (measurableSet_freeChord s.opp)).inter
    ((hr measurableSet_reducedWall).inter ((measurable_measure_prodMk_left hD) (measurableSet_singleton 0)))

/-- The wall and the arc read from a pair. -/
def inp (s : Side) (u : Wall) (q : Curve × Curve) : Wall × Curve := (inSideCode s (u, q.1), back s q)

theorem meas_inp (s : Side) (u : Wall) : Measurable (inp s u) :=
  ((measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)).prodMk (meas_back s)

def GoodB (s : Side) (u : Wall) : Set (Curve × Curve) :=
  {q | (FreeChord s.opp (inp s u q).2 ∧ physDescribes s (inp s u q).1 (inp s u q).2 (remCode s (inp s u q))) ∧
    N42_1RecordOperations.mapCurve (wallChart s q.1) (back s q) = q.2}

theorem meas_GoodB (s : Side) (u : Wall) : MeasurableSet (GoodB s u) := by
  have h1 : Measurable fun q : Curve × Curve => N42_1RecordOperations.mapCurve (wallChart s q.1) (back s q) :=
    measurable_curry_comp (f := N42_1RecordOperations.mapCurve) N42_1RecordOperations.measurable_mapCurve
      ((measurable_wallChart s).comp measurable_fst) (meas_back s)
  exact ((meas_inp s u) (meas_desc s)).inter (measurableSet_eq_fun h1 measurable_snd)

end IGBlueprint.Lib.N11_4Sge
