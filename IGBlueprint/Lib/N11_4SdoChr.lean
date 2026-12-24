import IGBlueprint.Lib.N11_4SdoWay
import IGBlueprint.Lib.N11_4SdoJon

/-! # Node 11.4, the end of a side: the domain after the gate, from the lane of the pass

`LaneV`, `WallV`: the domain between the wall (or the first walk) and the middle with its chart, and the wall of the pass near the far end. `DrawnV`: the pass is drawn in such a lane.
`Cuw`, `cuw_of`: the domain after the gate is read by the stage of the gate (`N11_4Rok.Cut` without the clause `base`, as the path of a walk may touch its wall).
`chart_placed`: the clauses of `OKV` on region, banks, ends and word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N7_3Fin (St map_facts)
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_4Rgd
open Strand (Based)

variable {A : Scheme}

/-! ### Words -/

/-- The side of the chart on which the flank of the walk lies. -/
def sd (Φ : Strand A) : Side := if Φ.i then Φ.s else Φ.s.opp

/-- The wall of the pass near the far end. -/
def wv (Φ : Strand A) : ℝ := if Φ.i then Φ.b.wallValue Φ.u else -Φ.b.wallValue Φ.u

/-- `φ` is the chart of the domain `V` between the two flanks, from the first end to the far end. -/
structure LaneV (Φ : Strand A) (x y : Curve) (φ : SphereMap) (V : Region) : Prop where
  chart : Extended φ half V
  inj : InjOn φ (closure half)
  sub : V ⊆ half
  comp : IsComp (half \ ⋃ t, (flk Φ x y t).trace) V
  base : φ (pt 0) = Φ.a.turn (pt 0)
  goal : φ pole = Φ.b.turn (pt 0)
  banks : ∀ t, bank φ t ⊆ (flk Φ x y (arriveSide Φ.b t)).trace

/-- As far as the marks are clear the wall of the pass has the value of the far end where the chart runs along the wall, and nothing off the wall. -/
structure WallV (Φ : Strand A) (W : Wall) (φ : SphereMap) : Prop where
  on : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → ∀ v ∈ (sd Φ).ray, φ (realPt v) ∈ Φ.b.near (Φ.h Φ.b - R) →
    (∀ᶠ u : ℝ in 𝓝 v, φ (realPt u) ∈ closure Φ.s.physicalRay) → W.val |v| = wv Φ
  off : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → ∀ v ∈ (sd Φ).ray, φ (realPt v) ∈ Φ.b.near (Φ.h Φ.b - R) →
    φ (realPt v) ∉ closure Φ.s.physicalRay → W.val |v| = 0

/-- The stroke under way belongs to a pass along `W` in a lane. -/
structure DrawnV (Φ : Strand A) (x y P : Curve) (d : ChordData) (W : Wall) (h : HField) (φ : SphereMap) (V : Region) (c : Cursor) (z b : Curve) : Prop where
  lane : LaneV Φ x y φ V
  wall : WallV Φ W φ
  st : St Φ.k (sd Φ) W h c
  stroke : Stroke Φ φ c P d z b

/-! ### The cut at the gate -/

/-- The domain `d` after the path `m` in the domain `g`, by a stage. -/
structure Cuw (g : ChordData) (m : Curve) (d : ChordData) (a : Stage) (t : ℝ≥0) : Prop where
  stage : a ∈ GoodSt
  word : a ∈ wordM g.w
  pos : 0 < t
  dw : d.w = a.reword g.w t
  df : ∀ q, d.f q = g.f (segChart (a.segment t) q)
  sub : (a.segment t).trace ⊆ closure half
  tr : m.trace = g.f '' (a.segment t).trace
  start : m.start = g.launch
  fin : m.finish = g.f (a.segment t).finish

theorem seg_zero {a : Stage} (ha : a ∈ GoodSt) (t : ℝ≥0) : (a.segment t).start = pt 0 := by
  have hc : ContinuousOn (fun v : ℝ => pt (a.η ((t : ℝ) * v).toNNReal)) unitInterval :=
    (OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated ha.1).comp (by fun_prop))).continuousOn
  refine (ends_ofFun hc).1.trans ?_
  show pt (a.η ((t : ℝ) * 0).toNNReal) = _
  rw [mul_zero, Real.toNNReal_zero, show a.η 0 = 0 from ha.1.1.1]

theorem cuw_of {g : ChordData} (hc : ContinuousOn g.f (closure half)) {e : End} {h : ℝ} {Z : Set Sph} {m y : Curve}
    (G : GateBy (zoomData e h g) Z (zoomEnd e h m) y) : ∃ (a : Stage) (t : ℝ≥0), Cuw g m (zoomData e (-h) (IGBlueprint.Lib.N11_4Rgd.slit (zoomData e h g) y)) a t := by
  set dil : SphereMap := dilation (Real.exp (-(e.sign * h))) with hdil
  have hdilc : Continuous dil := cont_zoom e h
  have hdili : Function.Injective dil := inj_zoom e h
  obtain ⟨a, t, ha, haw, ht, hw₂, hya⟩ := G.stage
  have hsub : (a.segment t).trace ⊆ closure half := hya ▸ G.sub
  have himg : zoomEnd e h m = (a.segment t).map (dil ∘ g.f) := by
    rw [← hya]
    refine Eq.trans ?_ (N14_4.mapOnTrace_apply G.sub)
    exact G.img.symm
  have hcomp : ContinuousOn (dil ∘ g.f) (a.segment t).trace := (hdilc.comp_continuousOn hc).mono hsub
  have hmtr : m.trace = g.f '' (a.segment t).trace := by
    have e1 : (zoomEnd e h m).trace = dil '' m.trace := N62_6Fin.trace_map' hdilc.continuousOn
    rw [himg, N62_6Fin.trace_map' hcomp, image_comp] at e1
    exact (image_injective.2 hdili e1).symm
  have hmf : m.finish = g.f (a.segment t).finish := by
    have e1 : (zoomEnd e h m).finish = dil m.finish := N62_6Fin.finish_map' hdilc.continuousOn
    rw [himg, N62_6Fin.finish_map' hcomp] at e1
    exact (hdili e1).symm
  have s0 : (a.segment t).start = pt 0 := seg_zero ha t
  have hms : m.start = g.launch := by
    have e1 : (zoomEnd e h m).start = dil m.start := N62_6Fin.start_map' hdilc.continuousOn
    rw [himg, N62_6Fin.start_map' hcomp, s0] at e1
    exact (hdili e1).symm
  refine ⟨a, t, ha, haw, ht, hw₂, fun q => ?_, hsub, hmtr, hms, hmf⟩
  show dilation (Real.exp (-(e.sign * -h))) (dil (g.f (segChart y q))) = _
  rw [hdil, dil_dil, ← Real.exp_add, show -(e.sign * -h) + -(e.sign * h) = 0 by ring, Real.exp_zero, dil_one, hya]

variable {g : ChordData} {m : Curve} {d : ChordData} {a : Stage} {t : ℝ≥0}

/-- A point of the line off the arc reads the old word. -/
theorem Cuw.old (C : Cuw g m d a t) (hw : g.w.ordered) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (h : d.f (realPt u) ∉ m.trace) :
    ∃ x₀ ∈ s.ray, segChart (a.segment t) (realPt u) = realPt x₀ ∧ d.f (realPt u) = g.f (realPt x₀) ∧ d.w.cum s |u| = g.w.cum s |x₀| := by
  have hp : segChart (a.segment t) (realPt u) ∉ (a.segment t).trace := fun hc => h (by rw [C.tr, C.df]; exact mem_image_of_mem _ hc)
  obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hw C.stage C.word C.pos s (v := u) hu hp
  exact ⟨x₀, hx₀, e, by rw [C.df, e], by rw [C.dw, ec]⟩

/-! ### The clauses on the chart -/

variable {Φ : Strand A} {x y P : Curve} {W : Wall} {h : HField} {φ : SphereMap} {V : Region} {c : Cursor} {z b : Curve} {Dm : ℝ}

/-- The chord of the stroke. -/
structure StrokeV (Φ : Strand A) (x y : Curve) (φ : SphereMap) (c : Cursor) : Prop where
  good : (tidyData φ c).good
  launch : (tidyData φ c).launch = (strokePath φ c).finish
  goal : (tidyData φ c).goal = Φ.b.turn (pt 0)
  region : IsComp (half \ ((⋃ t, (flk Φ x y t).trace) ∪ (strokePath φ c).trace)) (tidyData φ c).region
  banks : ∀ t, bank (tidyData φ c).f t ⊆ (flk Φ x y (arriveSide Φ.b t)).trace ∪ (strokePath φ c).trace

theorem stroke_v (hk : 0 < Φ.k) (S : DrawnV Φ x y P d W h φ V c z b) : StrokeV Φ x y φ c := by
  have L := S.lane
  have E := S.st.trav.emb
  obtain ⟨h1, h2⟩ := extended_emb L.chart L.sub E
  obtain ⟨g5, g6⟩ := stroke_region S.st L.chart L.sub L.comp
  obtain ⟨-, t2, -⟩ := tidy_same hk S.st.ord
  refine ⟨⟨t2.2 S.stroke.ready, h1, h2.trans L.sub⟩, ?_, ?_, g5, fun t => (g6 t).trans (union_subset_union_left _ (L.banks t))⟩
  · show φ (c.chart (pt 0)) = (c.past.map φ).finish
    rw [(map_facts S.st.trav.walk.sub L.chart.2).2.1, S.st.trav.tip]
  · show φ (c.chart pole) = _
    rw [E.inf, L.goal]

/-- The cut of the stroke at the gate. -/
theorem DrawnV.cut (S : DrawnV Φ x y P d W h φ V c z b) (hc : ContinuousOn (tidyData φ c).f (closure half)) :
    ∃ (a : Stage) (t : ℝ≥0), Cuw (tidyData φ c) z d a t := by
  rw [S.stroke.dom]; exact cuw_of hc S.stroke.gate

theorem DrawnV.trace (hk : 0 < Φ.k) (S : DrawnV Φ x y P d W h φ V c z b) : P.trace = (strokePath φ c).trace ∪ z.trace ∧ P.finish = z.finish := by
  have X := stroke_v hk S
  obtain ⟨a, t, C⟩ := S.cut X.good.2.1.2
  have hl : (strokePath φ c).finish = z.start := X.launch.symm.trans C.start.symm
  rw [S.stroke.path]
  exact ⟨IGBlueprint.Lib.N42_1JoinGeometry.trace_join hl, N1_1.join_finish _ _ hl⟩

/-- The clauses of `OKV` on the domain after the gate. -/
structure ChartV (Φ : Strand A) (x y P : Curve) (d : ChordData) : Prop where
  good : d.good
  zgood : (zoomData Φ.J₁.e (ht Φ) d).good
  tip : d.launch = P.finish
  goal : d.goal = Φ.b.turn (pt 0)
  region : IsComp (half \ ((⋃ t, (flk Φ x y t).trace) ∪ P.trace)) d.region
  banks : ∀ t, bank d.f t ⊆ (flk Φ x y (arriveSide Φ.b t)).trace ∪ P.trace

theorem chart_v (hk : 0 < Φ.k) (S : DrawnV Φ x y P d W h φ V c z b) : ChartV Φ x y P d := by
  have X := stroke_v hk S
  obtain ⟨a, t, C⟩ := S.cut X.good.2.1.2
  obtain ⟨tr, fi⟩ := S.trace hk
  have G := S.stroke.gate
  have hg := X.good
  have hψ : Extended (tidyData φ c).f half (tidyData φ c).region := hg.2.1
  have hbij : BijOn (tidyData φ c).f half (tidyData φ c).region := hψ.1.2.2.1
  have hz : zoomData Φ.J₁.e (ht Φ) d = IGBlueprint.Lib.N11_4Rgd.slit (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) b := by
    rw [S.stroke.dom]; exact zoomData_cancel _ _ _
  have zg : (zoomData Φ.J₁.e (ht Φ) d).good := by rw [hz]; exact G.good
  have dg : d.good := by
    have h1 := good_zoom zg Φ.J₁.e (-(ht Φ))
    have h2 := zoomData_cancel Φ.J₁.e (-(ht Φ)) d
    rw [neg_neg] at h2
    exact h2 ▸ h1
  obtain ⟨U, hUc, hU2⟩ := segChart_chord C.stage C.pos
  have hbU : BijOn (segChart (a.segment t)) half U := hU2.1.1.2.2.1
  have hUsub : U ⊆ half := by
    obtain ⟨q, -, e⟩ := hUc
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have e1 : d.f = (tidyData φ c).f ∘ segChart (a.segment t) := funext C.df
  refine ⟨dg, zg, ?_, ?_, ?_, fun t' => ?_⟩
  · show d.f (pt 0) = _
    rw [C.df, hU2.2.1, fi, C.fin]
  · show d.f pole = _
    rw [C.df, hU2.2.2]
    exact X.goal
  · show IsComp _ (d.f '' half)
    have hgo : ∀ U ⊆ half, IsOpen U → IsOpen ((tidyData φ c).f '' U) := fun U h1 h2 => IGBlueprint.Lib.N11_4.isOpen_image_uniform hψ hg.2.2 h1 h2
    have hA : IsComp (half \ ((⋃ t, (flk Φ x y t).trace) ∪ (strokePath φ c).trace)) ((tidyData φ c).f '' half) := X.region
    have hB : IsComp (half \ (a.segment t).trace) (segChart (a.segment t) '' half) := by
      rw [hbU.image_eq]; exact hUc
    have := isComp_comp hψ.2 hbij.injOn hgo hA (fun q hq => hUsub (hbU.mapsTo hq)) hB C.sub
    rw [e1, tr, ← union_assoc, C.tr]
    exact this
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [tr]
    by_cases hp : d.f (realPt u) ∈ z.trace
    · exact Or.inr (Or.inr hp)
    obtain ⟨x₀, hx₀, -, e, -⟩ := C.old hg.1.1 hu hp
    rw [e]
    exact (X.banks t' (mem_image_of_mem _ ⟨x₀, hx₀, rfl⟩)).imp_right Or.inl

end IGBlueprint.Lib.N11_4Sdo
