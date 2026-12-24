import IGBlueprint.Lib.N11_4SriSta
import IGBlueprint.Lib.N11_4SqfTxt
import IGBlueprint.Lib.N11_4SchCnd
import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N11_4CardM

/-! # Node 11.4, the middle of a walk, `CodeStep`: the states are a Borel family over an analytic set

`ana_cde`: the codes of the states are an analytic set. `codeAt`: **the states which are about to draw a stroke are a Borel family over an analytic set, up to what the
reference sees.** -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Shk (wc meas_wc meas_sofar)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem meas_around (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Cds | Around Φ q.1.1.1 q.1.1.2} := by
  have h1 : MeasurableSet {q : Cds | q.1.1.1 ∈ Φ.mids false} := meas_x (measurableSet_mTest T.geo.val Φ.C false false)
  have h2 : MeasurableSet {q : Cds | Φ.i = true → q.1.1.2 = default} := (MeasurableSet.const _).imp (measurableSet_curve_eq meas_y measurable_const)
  have h3 : MeasurableSet {q : Cds | Φ.i = false → q.1.1.2 ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s} :=
    (MeasurableSet.const _).imp (meas_y (measurableSet_firstTest T.geo.val Φ.C Φ.s))
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (h1.inter (h2.inter h3))
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.mid, h.dummy, h.first⟩⟩

theorem meas_wayC (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Cds | Way Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2} := by
  have h1 : MeasurableSet {q : Cds | (wy q).Simple} := meas_wy N4_5I.measurableSet_simple
  have h2 : MeasurableSet {q : Cds | (wy q).start = Φ.a.turn (pt 0)} := measurableSet_eq_fun (N1_1.measurable_start.comp meas_wy) measurable_const
  have h3 : MeasurableSet {q : Cds | Disjoint q.1.1.1.openTrace (wy q).trace} := (meas_x.prodMk meas_wy) N14_1.measurableSet_disjoint_openTrace
  have h4 : MeasurableSet {q : Cds | Φ.Dep q.1.1.2 (wy q)} := (meas_y.prodMk meas_wy) (N11_4Sch.meas_dep T)
  have h5 : MeasurableSet {q : Cds | Φ.front (wy q) = q.1.2.1} :=
    measurableSet_eq_fun (((N11_4Sdj.meas_cross T.geo).prodMk (N11_4Sdj.meas_out T.geo)).comp meas_wy) meas_u
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (h1.inter (h2.inter (h3.inter (h4.inter h5))))
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, (show Disjoint _ _ from c).symm, d, e⟩, fun h => ⟨h.simple, h.start, h.off.symm, h.dep, h.front⟩⟩

theorem meas_at0 : Measurable fun q : Cds => fillChart q.2.2.1 (pt 0) := (meas_ev _).comp meas_F
theorem meas_uf : Measurable fun q : Cds => q.1.2.1.1.finish := N1_1.measurable_finish.comp meas_u.fst
theorem meas_mf : Measurable fun q : Cds => q.1.2.2.finish := N1_1.measurable_finish.comp meas_m

theorem meas_fresh : MeasurableSet {q : Cds | q.2.2.2 = true → Boxed Φ.i Φ.a Φ.u ∧ q.1.2.2 = Curve.const q.1.2.1.1.finish ∧
    fillChart q.2.2.1 (pt 0) = q.1.2.1.1.finish} := by
  have hb : MeasurableSet {q : Cds | q.2.2.2 = true} := measurable_snd.snd.snd (measurableSet_singleton true)
  exact hb.imp ((MeasurableSet.const _).inter ((measurableSet_curve_eq meas_m (N11_4Sch.meas_const.comp meas_u.fst)).inter
    (measurableSet_eq_fun meas_at0 meas_uf)))

theorem meas_launch (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Cds | q.2.2.2 = false → fillChart q.2.2.1 (pt 0) = q.1.2.2.finish ∧
    q.1.2.2.finish ∈ (wc Φ q.1.1.2).trace ∧ q.1.2.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Sofar Φ q.1.1.2 q.1.2.1 q.1.2.2 ∧ Disjoint q.1.2.2.trace (core Φ Φ.b)} := by
  have hb : MeasurableSet {q : Cds | q.2.2.2 = false} := measurable_snd.snd.snd (measurableSet_singleton false)
  have h2 : MeasurableSet {q : Cds | q.1.2.2.finish ∈ (wc Φ q.1.1.2).trace} := ((meas_wc.comp meas_y).prodMk meas_mf) N11_4Sgc.meas_mem
  have h3 : MeasurableSet {q : Cds | q.1.2.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b} := (meas_mf ((wnd_open Φ.a).union (wnd_open Φ.b)).measurableSet).compl
  have h4 : MeasurableSet {q : Cds | Sofar Φ q.1.1.2 q.1.2.1 q.1.2.2} := (meas_y.prodMk (meas_u.prodMk meas_m)) (meas_sofar T)
  have h5 : MeasurableSet {q : Cds | Disjoint q.1.2.2.trace (core Φ Φ.b)} := meas_m (N11_4Sch.meas_off (core_open Φ.b))
  exact hb.imp ((measurableSet_eq_fun meas_at0 meas_mf).inter (h2.inter (h3.inter (h4.inter h5))))

theorem meas_ln : Measurable (ln Φ) := ((meas_wc.comp meas_y).prodMk meas_x).prodMk (meas_wy.prodMk meas_F)

/-- **The codes of the states are an analytic set.** -/
theorem ana_cde (T : N11_4Sch.Site Φ Dm) : Ana {q : Cds | Cde Φ N₀ B₀ q} := by
  have a1 : Ana {q : Cds | ∃ F, Wit Φ.a (N11_4Sdp.chartSide Φ.i Φ.s) (ln Φ q) F} := (ana_ln _ _).preimage meas_ln
  have a2 : Ana {q : Cds | Extended (fillChart q.2.2.1) half (fillChart q.2.2.1 '' half) ∧ fillChart q.2.2.1 '' half ⊆ half} := ana_ext.preimage meas_F
  have b1 : MeasurableSet {q : Cds | Disjoint (wc Φ q.1.1.2).trace q.1.1.1.openTrace} := by
    have h : MeasurableSet {q : Cds | Disjoint q.1.1.1.openTrace (wc Φ q.1.1.2).trace} := (meas_x.prodMk (meas_wc.comp meas_y)) N14_1.measurableSet_disjoint_openTrace
    exact (congrArg MeasurableSet (Set.ext fun q => disjoint_comm)).mp h
  have b2 : MeasurableSet {q : Cds | q.2.1.ready} := N42_1Fin.measurableSet_ready meas_w
  have b3 : MeasurableSet {q : Cds | ∀ s, (q.2.1.atSide s).length ≤ N₀ ∧ ∀ r : ℝ, 0 ≤ r → |q.2.1.cum s r| ≤ B₀} := meas_w (meas_bdd N₀ B₀)
  have b4 : MeasurableSet {q : Cds | fillChart q.2.2.1 pole = Φ.b.turn (pt 0)} := measurableSet_eq_fun ((meas_ev _).comp meas_F) measurable_const
  have b5 : MeasurableSet {q : Cds | (wy q).finish = fillChart q.2.2.1 (pt 0)} := measurableSet_eq_fun (N1_1.measurable_finish.comp meas_wy) meas_at0
  have b6 : MeasurableSet {q : Cds | q.1.2.2.start = q.1.2.1.1.finish} := measurableSet_eq_fun (N1_1.measurable_start.comp meas_m) meas_uf
  have b7 : MeasurableSet {q : Cds | Boxed Φ.i Φ.a Φ.u → Thin Φ q} := (MeasurableSet.const _).imp meas_thin
  refine (congrArg Ana (Set.ext fun q => ?_)).mp (a1.inter (a2.inter ((meas_around T).inter ((meas_wayC T).inter (b1.inter (b2.inter (b3.inter (b4.inter (b5.inter
    (b6.inter (b7.inter ((meas_mis (Φ := Φ)).inter ((meas_banks (Φ := Φ)).inter ((meas_readings Φ).inter ((meas_clean (Φ := Φ)).inter ((meas_fresh (Φ := Φ)).inter (meas_launch T))))))))))))))).ana))
  constructor
  · rintro ⟨a1, a2, c1, c2, b1, b2, b3, b4, b5, b6, b7, c3, c4, c5, c6, c7, c8⟩
    exact ⟨c1, c2, b1, a1, b2, a2, b3, b4, b5, c3, c4, c5, c6, b6, b7, c7, c8⟩
  · rintro ⟨c1, c2, b1, a1, b2, a2, b3, b4, b5, c3, c4, c5, c6, b6, b7, c7, c8⟩
    exact ⟨a1, a2, c1, c2, b1, b2, b3, b4, b5, b6, b7, c3, c4, c5, c6, c7, c8⟩

/-- **`CodeAt`**: the states are a Borel family over an analytic set, up to what the reference sees. -/
theorem codeAt (T : N11_4Sch.Site Φ Dm) {N : ℕ} {B δ H : ℝ} : N11_4Sqf.CodeAt Φ N₀ B₀ N B δ H := by
  refine ⟨Cds, inferInstance, inferInstance, {q | Cde Φ N₀ B₀ q}, dec, ana_cde T, ⟨⟨fun q => q.1, measurable_fst, fun q _ => rfl⟩, ⟨fun q => q.2.1, meas_w, fun q _ => rfl⟩,
    ⟨fun x => fillChart x.1.2.2.1 x.2, N11_4Rgd.meas_fill.comp ((meas_F.comp measurable_fst).prodMk measurable_snd), fun q _ p _ => rfl⟩⟩,
    fun q hq => ⟨rdy_iff.2 hq, dec_mode q⟩, fun z hz hi => ?_⟩
  obtain ⟨q, h1, h2⟩ := code_of hz hi
  exact ⟨q, rdy_iff.1 h1, h2⟩

end IGBlueprint.Lib.N11_4Sri
