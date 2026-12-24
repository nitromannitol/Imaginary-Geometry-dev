import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4SgsSee
import IGBlueprint.Lib.N11_4ShwPfx

/-! # Node 11.4, the middle of a walk: the conditions on the path are analytic

`ana_way`: `Way`; `ana_far`: `Far`; `ana_union`; all for the environment `q.1` and the path `q.2`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Env Way Sofar wnd core)
open IGBlueprint.Lib.N11_4Sdj (Geo ThinAt meas_path meas_cross meas_out meas_arc meas_after)
open IGBlueprint.Lib.N11_3Fin (meas_finish)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY meas_resX meas_resY)
open IGBlueprint.Lib.N11_4Sgs (meas_way meas_front ana_begin₂)
open Strand (Based)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem ana_union {X : Type} [MeasurableSpace X] {S T : Set X} (hS : Ana S) (hT : Ana T) : Ana (S ∪ T) := by
  by_cases h1 : S.Nonempty
  · by_cases h2 : T.Nonempty
    · obtain ⟨Y, i, j, M, hM, rfl⟩ := hS
      obtain ⟨Y', i', j', M', hM', rfl⟩ := hT
      obtain ⟨-, y₀, -⟩ := h1
      obtain ⟨-, y₁, -⟩ := h2
      refine ⟨Y × Y', inferInstance, inferInstance, (fun z : X × (Y × Y') => (z.1, z.2.1)) ⁻¹' M ∪ (fun z : X × (Y × Y') => (z.1, z.2.2)) ⁻¹' M',
        ((measurable_fst.prodMk measurable_snd.fst) hM).union ((measurable_fst.prodMk measurable_snd.snd) hM'), ?_⟩
      ext x
      constructor
      · rintro (⟨y, h⟩ | ⟨y, h⟩)
        exacts [⟨(y, y₁), Or.inl h⟩, ⟨(y₀, y), Or.inr h⟩]
      · rintro ⟨⟨y, y'⟩, h | h⟩
        exacts [Or.inl ⟨y, h⟩, Or.inr ⟨y', h⟩]
    · rw [not_nonempty_iff_eq_empty.1 h2, union_empty]; exact hS
  · rw [not_nonempty_iff_eq_empty.1 h1, empty_union]; exact hT

/-- A point as a curve is a part of a curve. -/
theorem const_part (c : Curve) : Curve.const c.finish = c.part 1 1 := by
  show Curve.ofFun _ = Curve.ofFun _
  refine N1_2.ofFun_congr fun u _ => ?_
  show c.run 1 = c.run (1 + (1 - 1) * u)
  rw [sub_self, zero_mul, add_zero]

theorem meas_const : Measurable fun c : Curve => Curve.const c.finish := by
  simp_rw [const_part]
  exact CurveMeas.measurable_part.comp (f := fun c : Curve => (c, (1 : ℝ), (1 : ℝ))) (measurable_id.prodMk measurable_const)

theorem disj_iff {c : Curve} {Z : Set Sph} : c.trace ⊆ Zᶜ ↔ Disjoint c.trace Z := subset_compl_iff_disjoint_right

theorem meas_off {Z : Set Sph} (hZ : IsOpen Z) : MeasurableSet {c : Curve | Disjoint c.trace Z} := by
  refine (congrArg MeasurableSet (Set.ext fun c => ?_)).mp (measurableSet_trace_sub hZ.isClosed_compl)
  exact disj_iff

/-- **The departure.** -/
theorem meas_dep (T : Site Φ Dm) : MeasurableSet {z : Curve × Curve | Φ.Dep z.1 z.2} := by
  have G := T.geo
  have mp := meas_path G
  have d1 : MeasurableSet {c | (Φ.path c).finish ∈ Φ.W Φ.a} := mp (meas_finish (G.W_closed _))
  have d3 : MeasurableSet {c | Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay} :=
    measurableSet_imp _ (mp (measurableSet_trace_sub isClosed_closure))
  have d4 : MeasurableSet {z : Curve × Curve | Twin Φ.i Φ.a Φ.u → Φ.path z.2 = Φ.path (Φ.a.outward z.1)} :=
    measurableSet_imp _ (measurableSet_curve_eq (mp.comp measurable_snd) (mp.comp ((measurable_outward _).comp measurable_fst)))
  refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp ((measurable_snd (d1.inter ((meas_front G T.base₀).inter d3))).inter d4)
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.hit, h.boxed, h.flat⟩, h.twin⟩⟩

variable (Φ) in
/-- The middle, the first walk and the path up to now. -/
def tri (q : Env × Curve) : (Curve × Curve) × Curve := ((resX q.1.1, resY Φ.i q.1.1), way q.1.2 q.2)

theorem meas_tri : Measurable (tri Φ) :=
  ((meas_resX.comp measurable_fst.fst).prodMk ((meas_resY Φ.i).comp measurable_fst.fst)).prodMk meas_way

/-- **The clauses of `Way`.** -/
theorem meas_wayS (T : Site Φ Dm) : MeasurableSet {q : Env × Curve | Way Φ (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2} := by
  have mt := meas_tri (Φ := Φ)
  have mw : Measurable fun q : Env × Curve => way q.1.2 q.2 := meas_way
  have h1 := mw N4_5I.measurableSet_simple
  have h2 : MeasurableSet {q : Env × Curve | (way q.1.2 q.2).start = Φ.a.turn (pt 0)} :=
    measurableSet_eq_fun (N1_1.measurable_start.comp mw) measurable_const
  have h3 := (mt.fst.fst.prodMk mt.snd) N14_1.measurableSet_disjoint_openTrace
  have h4 := (mt.fst.snd.prodMk mt.snd) (meas_dep T)
  have h5 : MeasurableSet {q : Env × Curve | Φ.front (way q.1.2 q.2) = q.1.2} :=
    measurableSet_eq_fun (((meas_cross T.geo).prodMk (meas_out T.geo)).comp mw) measurable_fst.snd
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (h1.inter (h2.inter (h3.inter (h4.inter h5))))
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, (show Disjoint _ _ from c).symm, d, e⟩
  · intro h; exact ⟨h.simple, h.start, h.off.symm, h.dep, h.front⟩

/-- **The clauses of `Sofar`.** -/
theorem ana_sofar (T : Site Φ Dm) : Ana {q : Env × Curve | Sofar Φ (resY Φ.i q.1.1) q.1.2 q.2} := by
  have mz := N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)
  have mm : Measurable fun q : Env × Curve => zoomEnd Φ.a (Φ.h Φ.a) q.2 := mz.comp measurable_snd
  have b1 : MeasurableSet {q : Env × Curve | N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'} Φ.a (20 * Φ.L) (15 * Φ.L) ((zoomEnd Φ.a (Φ.h Φ.a) q.1.2.1).join (zoomEnd Φ.a (Φ.h Φ.a) q.2)) ∧
        Disjoint (zoomEnd Φ.a (Φ.h Φ.a) q.2).trace (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))} := by
    by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · have kc : IsClosed (Curve.ofRaw ⁻¹' {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'}) := N11_4Shw.box_pfx_closed T.base₀.ok (s := Φ.s) (N11_4Sgs.wall₀ T.base₀ h)
      refine measurableSet_imp _ (MeasurableSet.inter ?_ (mm (meas_off isOpen_interior)))
      exact (CurveMeas.measurable_join.comp ((mz.comp measurable_fst.snd.fst).prodMk mm)) (measurableSet_startIn kc _ _ _)
    · simp [h]
  have b2 : Ana {q : Env × Curve | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix q.2 ∧ Disjoint (q.2.after d).trace (wnd Φ Φ.a) ∧
      (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward (resY Φ.i q.1.1)).after (Φ.path (Φ.a.outward (resY Φ.i q.1.1)))))} :=
    Ana.imp _ ((ana_begin₂ (Z := wnd Φ Φ.a) (N12_2Fin.near_open _ _) (R := closure Φ.s.physicalRay) isClosed_closure (Flat Φ.i Φ.a Φ.u) (Twin Φ.i Φ.a Φ.u)).preimage
      (((meas_after T.geo).comp ((measurable_outward _).comp ((meas_resY Φ.i).comp measurable_fst.fst))).prodMk measurable_snd))
  refine (congrArg Ana (Set.ext fun q => ?_)).mp (b1.ana.inter b2)
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.boxed, h.free⟩⟩

/-- **The clauses of `Far`.** -/
theorem ana_far (T : Site Φ Dm) : Ana {q : Env × Curve | Far Φ (resY Φ.i q.1.1) q.1.2 q.2} := by
  have h1 : MeasurableSet {q : Env × Curve | q.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b} :=
    ((N1_1.measurable_finish.comp measurable_snd) (((N12_2Fin.near_open _ _).union (N12_2Fin.near_open _ _)).measurableSet)).compl
  have h2 : MeasurableSet {q : Env × Curve | Disjoint q.2.trace (core Φ Φ.b)} := measurable_snd (meas_off (N12_2Fin.near_open _ _))
  refine (congrArg Ana (Set.ext fun q => ?_)).mp ((h1.inter h2).ana.inter (ana_sofar T))
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.fin, h.off⟩, h.sofar⟩⟩

/-- The point on the box as the path. -/
theorem meas_pointS (P : Prop) : MeasurableSet {q : Env × Curve | P ∧ q.2 = Curve.const q.1.2.1.finish} :=
  (MeasurableSet.const P).inter (measurableSet_eq_fun measurable_snd (meas_const.comp measurable_fst.snd.fst))

/-- The path begins where the crossing ends, and it is thin on the wall. -/
theorem meas_linkS : MeasurableSet {q : Env × Curve | q.2.start = q.1.2.1.finish ∧
    (N11_4Sde.Boxed Φ.i Φ.a Φ.u → ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way q.1.2 q.2))} :=
  (measurableSet_eq_fun (N1_1.measurable_start.comp measurable_snd) (N1_1.measurable_finish.comp measurable_fst.snd.fst)).inter
    (measurableSet_imp _ (meas_way (N11_4Sdj.meas_thin Φ.a _)))

end IGBlueprint.Lib.N11_4Sch
