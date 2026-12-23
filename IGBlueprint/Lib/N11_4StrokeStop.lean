import IGBlueprint.Lib.N11_4Stop
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# The stopping map of a stroke of 11.4

A stroke draws a chord towards the end of the next box and stops it at its first hit of `v` there.
`stopArc` is that map, `c ↦ c.through (zoom⁻¹ v)`: it is measurable, and if the whole chord, zoomed
and read from that end, is a walk which fits its label, the stopped arc has the clauses of
`MidChord.Arc` at the second box (`finish`, `first`, `central₁`, `crossing₁`), stays in the region,
and is the path of the stopping stage of `arr_ok_of_stroke`.
-/

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

/-- The first chord, stopped at its first hit of `v` in the box at the level `h` of the end `e`. -/
noncomputable def stopArc (e : End) (h : ℝ) (F : BoxData) (c : Curve) : Curve :=
  c.through (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v)

theorem measurable_stopArc (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) :
    Measurable (stopArc e h F) :=
  Lib.N37_3.measurable_through ((N11_3Fin.v_closed hF).preimage
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous)

theorem zoom_stopArc (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) (c : Curve) :
    zoomEnd e h (stopArc e h F c) = (zoomEnd e h c).through F.box.v := by
  have ha : 0 < Real.exp (-(e.sign * h)) := Real.exp_pos _
  have hg : Function.Surjective (dilation (Real.exp (-(e.sign * h)))) :=
    (Lib.N14_2.dilationHomeo ha).surjective
  have := Lib.N4_1.through_map_injective (g := dilation (Real.exp (-(e.sign * h))))
    (Lib.N14_2.dilationHomeo ha).continuous (Lib.N14_2.dilationHomeo ha).injective
    ((N11_3Fin.v_closed hF).preimage (Lib.N14_2.dilationHomeo ha).continuous) c
  have e2 : dilation (Real.exp (-(e.sign * h))) ''
      (⇑(Lib.N14_2.dilationHomeo ha) ⁻¹' F.box.v) = F.box.v := image_preimage_eq _ hg
  rw [e2] at this
  exact this.symm

/-- **The clauses of a stopped arc.** `w` is the whole chord, zoomed and read from the end `e`. -/
theorem stop_arc {X : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData} (hF : LabelBox X e N H F)
    (hv : F.box.valid) (h : ℝ) {c : Curve} (hh : halfChord (e.outward (zoomEnd e h c).rev))
    (hs : (e.outward (zoomEnd e h c).rev).Simple)
    (hu : X.uses e false (e.outward (zoomEnd e h c).rev)) {K : Set Curve} {n m : ℝ}
    (hc : startIn K e n m (centralPart X e (e.outward (zoomEnd e h c).rev))) :
    zoomEnd e h (stopArc e h F c) =
        (centralPart X e (e.outward (zoomEnd e h c).rev)).rev ∧
      (zoomEnd e h (stopArc e h F c)).finish ∈ F.box.v ∧
      (zoomEnd e h (stopArc e h F c)).trace ∩ F.box.v ⊆
        {(zoomEnd e h (stopArc e h F c)).finish} ∧
      startIn K e n m (zoomEnd e h (stopArc e h F c)).rev ∧
      (zoomEnd e h (stopArc e h F c)).rev.through F.box.w ∈ F.K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := stop_clauses hF hh hs hu hc
  have hww : e.outward (e.outward (zoomEnd e h c).rev) = (zoomEnd e h c).rev := by
    cases e <;> simp [End.outward, Lib.N14_1.rev_rev_curve]
  rw [hww, Lib.N14_1.rev_rev_curve] at h5
  have hz : zoomEnd e h (stopArc e h F c) =
      (centralPart X e (e.outward (zoomEnd e h c).rev)).rev := by
    rw [zoom_stopArc e h hv c, ← h5, Lib.N14_1.rev_rev_curve]
  rw [hz, Lib.N14_1.rev_rev_curve]
  have hfin : (centralPart X e (e.outward (zoomEnd e h c).rev)).rev.finish =
      (centralPart X e (e.outward (zoomEnd e h c).rev)).start := by
    have := Lib.N31_6.start_rev (centralPart X e (e.outward (zoomEnd e h c).rev)).rev
    rwa [Lib.N14_1.rev_rev_curve, eq_comm] at this
  have htr : (centralPart X e (e.outward (zoomEnd e h c).rev)).rev.trace =
      (centralPart X e (e.outward (zoomEnd e h c).rev)).trace := Lib.N14_1.trace_rev_eq _
  rw [hfin, htr]
  exact ⟨rfl, h1, h4, h2, h3⟩

/-- The stopped arc of a simple chord keeps the chord's open trace inside the region. -/
theorem stopArc_inside (e : End) (h : ℝ) (F : BoxData) {c : Curve} (hs : c.Simple) {D : Set Sph}
    (hin : c.openTrace ⊆ D) (hpos : 0 < c.firstTime
      (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v)) :
    (stopArc e h F c).openTrace ⊆ D := by
  have h1 : c.firstTime (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v) ≤ 1 :=
    (Lib.N4_1.firstTime_mem _ _).2
  refine Subset.trans ?_ hin
  unfold stopArc Curve.through
  rw [Lib.N4_5B.openTrace_part hs le_rfl hpos h1]
  rintro x ⟨s, hs1, rfl⟩
  refine ⟨_, ?_, rfl⟩
  rw [zero_add, sub_zero]
  exact ⟨mul_pos hpos hs1.1, lt_of_lt_of_le (by nlinarith [hs1.2]) h1⟩

theorem stopArc_start (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) (c : Curve) :
    (stopArc e h F c).start = c.start :=
  IGBlueprint.Lib.N11_3Fin.through_start c ((N11_3Fin.v_closed hF).preimage
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous)

theorem stopArc_simple (e : End) (h : ℝ) (F : BoxData) {c : Curve} (hs : c.Simple)
    (hpos : 0 < c.firstTime (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v)) :
    (stopArc e h F c).Simple :=
  Lib.N4_5B.simple_part hs le_rfl hpos (Lib.N4_1.firstTime_mem _ _).2

/-- What is left of the chord after the stopping map (the `tail` of a stroke). -/
noncomputable def restArc (e : End) (h : ℝ) (F : BoxData) (c : Curve) : Curve :=
  c.part (c.firstTime (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v)) 1

theorem measurable_restArc (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) :
    Measurable (restArc e h F) :=
  Lib.CurveMeas.measurable_part.comp (measurable_id.prodMk
    ((Lib.N6_1C.measurable_firstTime ((N11_3Fin.v_closed hF).preimage
      (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous)).prodMk measurable_const))

end IGBlueprint.Lib.N11_4
