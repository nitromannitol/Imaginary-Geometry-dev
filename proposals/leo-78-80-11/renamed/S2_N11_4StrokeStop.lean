import IGBlueprint.Lib.S2_N11_4Stop
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# The stopping map of a stroke of 11.4

A stroke draws a chord towards the end of the next box and stops it at its first hit of `v` there.
`stopArc` is that map, `c ↦ c.through (zoom⁻¹ v)`: it is measurable, and if the whole chord, zoomed
and read from that end, is a walk which fits its label, the stopped arc has the clauses of
`MidChord.Arc` at the second box (`finish`, `first`, `central₁`, `crossing₁`), stays in the region,
and is the path of the stopping stage of `arr_ok_of_stroke`.  The map is jointly measurable in the
level and the curve, and it reads a recorded arc, and every chord beginning with one, as that arc
(the `rd` of `MiddleStmt`, with `phys` the second projection).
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

/-! ## The level as a variable -/

theorem continuous_dilation_exp : Continuous fun p : ℝ × Sph => dilation (Real.exp p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨h₀, z⟩
  induction z using OnePoint.rec with
  | coe z =>
    have he : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (fun w : ℂ => (w : Sph))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (h₀, z))).1 ?_
    exact (OnePoint.continuous_coe.comp
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
        continuous_snd)).continuousAt
  | infty =>
    change Tendsto (fun p : ℝ × Sph => dilation (Real.exp p.1) p.2)
      (𝓝 (h₀, (OnePoint.infty : Sph))) (𝓝 (OnePoint.infty : Sph))
    rw [nhds_prod_eq, OnePoint.nhds_infty_eq, Filter.prod_sup, tendsto_sup]
    constructor
    · rw [← Filter.map_id (f := 𝓝 h₀), Filter.prod_map_map_eq, tendsto_map'_iff]
      have h : Tendsto (fun q : ℝ × ℂ => (Real.exp q.1 : ℂ) * q.2)
          (𝓝 h₀ ×ˢ coclosedCompact ℂ) (coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        have e : (fun q : ℝ × ℂ => ‖(Real.exp q.1 : ℂ) * q.2‖) =
            fun q => Real.exp q.1 * ‖q.2‖ := by
          funext q
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [e]
        exact Tendsto.pos_mul_atTop (Real.exp_pos h₀)
          ((Real.continuous_exp.tendsto h₀).comp tendsto_fst)
          (tendsto_norm_cobounded_atTop.comp tendsto_snd)
      have h' := (OnePoint.tendsto_coe_infty (X := ℂ)).comp h
      exact h'.mono_right (le_of_eq OnePoint.nhds_infty_eq)
    · have e : (fun p : ℝ × Sph => dilation (Real.exp p.1) p.2) =ᶠ[𝓝 h₀ ×ˢ pure OnePoint.infty]
          fun _ => OnePoint.infty := by
        rw [Filter.prod_pure, Filter.EventuallyEq, eventually_map]
        exact Eventually.of_forall fun _ => rfl
      have h'' : Tendsto (fun p : ℝ × Sph => dilation (Real.exp p.1) p.2)
          (𝓝 h₀ ×ˢ pure OnePoint.infty) (𝓝 (OnePoint.infty : Sph)) :=
        Tendsto.congr' e.symm tendsto_const_nhds
      exact h''.mono_right (le_of_eq OnePoint.nhds_infty_eq)

theorem measurable_firstTime_level (e : End) {V : Set Sph} (hV : IsClosed V) :
    Measurable fun p : ℝ × Curve =>
      p.2.firstTime (dilation (Real.exp (-(e.sign * p.1))) ⁻¹' V) := by
  have hg : ∀ h : ℝ, IsClosed (dilation (Real.exp (-(e.sign * h))) ⁻¹' V) := fun h =>
    hV.preimage (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  refine measurable_of_Iic fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · convert MeasurableSet.empty
    ext p
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (Lib.N6_1C.firstTime_nonneg _ _)
  rcases le_or_gt 1 s with hs1 | hs1
  · convert MeasurableSet.univ
    ext p
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (Lib.N6_1C.firstTime_le_one _ _).trans hs1
  let C : Set (ℝ × C(unitInterval, Sph)) := Prod.fst ''
    {q : (ℝ × C(unitInterval, Sph)) × unitInterval |
      (q.2 : ℝ) ≤ s ∧ dilation (Real.exp (-(e.sign * q.1.1))) (q.1.2 q.2) ∈ V}
  have hC : IsClosed C := by
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ (hV.preimage ?_))
    · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    · have h1 : Continuous fun q : (ℝ × C(unitInterval, Sph)) × unitInterval =>
          -(e.sign * q.1.1) :=
        (continuous_const.mul (continuous_fst.comp continuous_fst)).neg
      have h2 : Continuous fun q : (ℝ × C(unitInterval, Sph)) × unitInterval => q.1.2 q.2 :=
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact continuous_dilation_exp.comp (h1.prodMk h2)
  have hm : Measurable fun p : ℝ × Curve => (p.1, p.2.rep) :=
    measurable_fst.prodMk (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)
  convert hm hC.measurableSet
  ext p
  simp only [mem_preimage, mem_Iic]
  constructor
  · intro hle
    have hex : ∃ u : unitInterval, p.2.rep u ∈ dilation (Real.exp (-(e.sign * p.1))) ⁻¹' V := by
      by_contra hno
      push Not at hno
      rw [Lib.N6_1C.firstTime_eq_one hno] at hle
      linarith
    obtain ⟨u, hu, hmem⟩ := Lib.N6_1C.exists_first (hg p.1) p.2 hex
    exact ⟨((p.1, p.2.rep), u), ⟨hu.le.trans hle, hmem⟩, rfl⟩
  · rintro ⟨⟨q, u⟩, ⟨hu, hmem⟩, rfl⟩
    by_contra hlt
    exact Lib.N6_1C.rep_not_mem_of_lt p.2 _ (hu.trans_lt (not_le.1 hlt)) hmem

theorem measurable_stopArc_level (e : End) {F : BoxData} (hF : F.box.valid) :
    Measurable fun p : ℝ × Curve => stopArc e p.1 F p.2 :=
  Lib.CurveMeas.measurable_part.comp (measurable_snd.prodMk
    (measurable_const.prodMk (measurable_firstTime_level e (N11_3Fin.v_closed hF))))

/-- A recorded arc is read as itself. -/
theorem stopArc_arc (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) {m : Curve} (hm : m.Simple)
    (hfirst : (zoomEnd e h m).trace ∩ F.box.v ⊆ {(zoomEnd e h m).finish}) :
    stopArc e h F m = m := by
  have ha : 0 < Real.exp (-(e.sign * h)) := Real.exp_pos _
  have hc : Continuous (dilation (Real.exp (-(e.sign * h)))) :=
    (Lib.N14_2.dilationHomeo ha).continuous
  have hinj : Function.Injective (dilation (Real.exp (-(e.sign * h)))) :=
    (Lib.N14_2.dilationHomeo ha).injective
  have hrep : ∀ u : unitInterval, (u : ℝ) < 1 →
      m.rep u ∉ dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v := by
    intro u hu hmem
    have hz : dilation (Real.exp (-(e.sign * h))) (m.rep u) ∈
        (zoomEnd e h m).trace ∩ F.box.v := by
      refine ⟨?_, hmem⟩
      change _ ∈ (m.map (dilation (Real.exp (-(e.sign * h))))).trace
      rw [Lib.N7_1C.trace_map m hc]
      exact ⟨_, ⟨u, u.2, by rw [Lib.N61_1.run_of_mem u.2]⟩, rfl⟩
    have h2 : dilation (Real.exp (-(e.sign * h))) (m.rep u) =
        (m.map (dilation (Real.exp (-(e.sign * h))))).finish := hfirst hz
    rw [Lib.N6_3Fin.map_finish_of hc] at h2
    have h3 : m.run u = m.run 1 := by
      rw [Lib.N61_1.run_of_mem u.2]
      exact hinj h2
    exact absurd (hm u.2 (right_mem_Icc.2 zero_le_one) h3) (ne_of_lt hu)
  have h1 : m.firstTime (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v) = 1 := by
    by_cases hex : ∃ u : unitInterval,
        m.rep u ∈ dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v
    · obtain ⟨u, hu, hmem⟩ := Lib.N6_1C.exists_first ((N11_3Fin.v_closed hF).preimage hc)
        m hex
      rw [← hu]
      exact le_antisymm u.2.2 (not_lt.1 fun hlt => hrep u hlt hmem)
    · push Not at hex
      exact Lib.N6_1C.firstTime_eq_one hex
  unfold stopArc Curve.through
  rw [h1, Lib.N1_1.part_zero_one]

/-- A chord which begins with a recorded arc is read as that arc. -/
theorem stopArc_prefix (e : End) (h : ℝ) {F : BoxData} (hF : F.box.valid) {m c : Curve}
    (hm : m.Simple) (hpre : m.Prefix c) (hfin : (zoomEnd e h m).finish ∈ F.box.v)
    (hfirst : (zoomEnd e h m).trace ∩ F.box.v ⊆ {(zoomEnd e h m).finish}) :
    stopArc e h F c = m := by
  obtain ⟨t, ht, rfl⟩ := hpre
  have hcl : IsClosed (dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v) :=
    (N11_3Fin.v_closed hF).preimage (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  have h1 : (stopArc e h F (c.part 0 t)) = c.part 0 t := stopArc_arc e h hF hm hfirst
  refine Eq.trans ?_ h1
  refine (Lib.N7_4.through_part_eq_of_hits c hcl ht.1 ht.2 ?_).symm
  have hfin' : (c.part 0 t).run 1 ∈ dilation (Real.exp (-(e.sign * h))) ⁻¹' F.box.v := by
    have h2 : (zoomEnd e h (c.part 0 t)).finish =
        dilation (Real.exp (-(e.sign * h))) (c.part 0 t).finish :=
      Lib.N6_3Fin.map_finish_of (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous _
    rw [h2] at hfin
    exact hfin
  exact ⟨1, right_mem_Icc.2 zero_le_one, hfin'⟩

end IGBlueprint.Lib.N11_4
