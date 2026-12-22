import IGBlueprint.Lib.N10_7Quiet
import IGBlueprint.Lib.N10_7Weights
import IGBlueprint.Lib.N8_2Wall
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N42_1WordReads

/-!
Node 10.7, far end of the side ray. When the wall ends above the continuation threshold,
almost surely every root of the first walk stays at or before the last wall mark, so no
later segment starts near the far end.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- A cursor word which is not ready is at its continuation threshold on the walking side. -/
theorem cum_le_of_not_ready {k : ℝ} (hk : ordinary k) {s : Side} {w : Word}
    (hw : PassWordOK k s w) (hnr : ¬ w.ready) : w.cum s 0 ≤ -2 := by
  have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hsum_eq : ∀ d : Side,
      (∑ i ∈ Finset.univ.filter (fun i => ((w.atSide d).get i).1 = 0), ((w.atSide d).get i).2)
        = w.cum d 0 := by
    intro d; unfold Word.cum; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
  by_contra hgt; push_neg at hgt
  apply hnr
  refine ⟨hw.1, ?_⟩
  simp only [InteractingSLE.ForceWord.ThresholdCondition, not_or, not_le]
  have hL : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = w.cum .left 0 :=
    hsum_eq .left
  have hR : (∑ j ∈ Finset.univ.filter (fun j => w.xR j = 0), w.ρR j) = w.cum .right 0 :=
    hsum_eq .right
  rw [hL, hR]
  cases s
  · exact ⟨hgt, hav_gt.trans_le (hw.2 0 le_rfl)⟩
  · exact ⟨hav_gt.trans_le (hw.2 0 le_rfl), hgt⟩

/-- Below the distance of the first site, the running sum does not move. -/
theorem cum_eq_zero_before_sites {w : Word} (hw : w.ordered) (s : Side) {t a : ℝ}
    (ht : 0 ≤ t) (hta : t < a) (hmin : ∀ y ∈ w.sites s ∩ s.ray, a ≤ |y|) :
    w.cum s t = w.cum s 0 := by
  have hside : ∀ i : Fin (w.atSide s).length, 0 ≤ s.sign * ((w.atSide s).get i).1 := by
    intro i
    cases s
    · have h : ((w.atSide .left).get i).1 ≤ 0 := hw.2.1 i
      simp only [Side.sign]; linarith
    · have h : 0 ≤ ((w.atSide .right).get i).1 := hw.2.2.2 i
      simp only [Side.sign]; linarith
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : |((w.atSide s).get i).1| ≤ t ↔ |((w.atSide s).get i).1| ≤ 0 := by
    constructor
    · intro h
      by_contra h0
      have hne : ((w.atSide s).get i).1 ≠ 0 := fun hz => h0 (by rw [hz, abs_zero])
      have hsgn : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
      have hpos : 0 < s.sign * ((w.atSide s).get i).1 :=
        lt_of_le_of_ne (hside i) (Ne.symm (mul_ne_zero hsgn hne))
      have hsite : ((w.atSide s).get i).1 ∈ w.sites s :=
        ⟨((w.atSide s).get i).2, List.get_mem _ _⟩
      have := hmin _ ⟨hsite, hpos⟩
      linarith
    · exact fun h => h.trans ht
  simp only [hiff]

/-- The new root of a walk step is either the first site of a word which is not ready, or
the finite end of a stage. -/
theorem next_root_first (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hg1 : CursorGeom p.k p.side p.data p.field (p.cursor (n + 1)))
    (hnd1 : (p.cursor (n + 1)).done = false)
    (hgen : (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated)
    (hend : (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.finish ∈ endSet p.side)
    (hr : ¬ (p.cursor n).w.ready) :
    ∃ x ∈ p.side.ray, (p.cursor (n + 1)).chart (pt 0) = (p.cursor n).chart (pt x) ∧
      ∀ y ∈ (p.cursor n).w.sites p.side ∩ p.side.ray, |x| ≤ |y| := by
  obtain ⟨hnd, _⟩ := next_root p hg hg1 hnd1 hgen hend
  have hstep : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
    unfold Pass.cursor
    rw [Function.iterate_succ_apply']
  obtain ⟨_, _, _, hcont, _⟩ := hg.chart_spec hnd
  have hfin1 : (p.cursor (n + 1)).past.finish = (p.cursor (n + 1)).chart (pt 0) := by
    have h := hg1.finish_eq
    rwa [if_neg (by rw [hnd1]; decide)] at h
  have hfin : (p.cursor n).past.finish = (p.cursor n).chart (pt 0) := by
    have h := hg.finish_eq
    rwa [if_neg (by rw [hnd]; decide)] at h
  have hs : p.cursor (n + 1) = (p.cursor n).connect p.k p.side := by
    rw [hstep]
    unfold Cursor.step
    rw [if_neg (by rw [hnd]; decide), if_neg hr]
  set E := (p.cursor n).w.sites p.side ∩ p.side.ray with hE
  have hne : E.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [hs] at hnd1
    unfold Cursor.connect Cursor.complete at hnd1
    dsimp only at hnd1
    rw [← hE, if_pos h] at hnd1
    exact Bool.noConfusion hnd1
  have hfinE : E.Finite := by
    refine Set.Finite.subset (((p.cursor n).w.atSide p.side).map Prod.fst).toFinset.finite_toSet
      (fun x hx => ?_)
    obtain ⟨⟨b, hb⟩, -⟩ := hx
    rw [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_map.2 ⟨(x, b), hb, rfl⟩
  obtain ⟨e, he, hmin⟩ := (hne.image abs).csInf_mem (hfinE.image abs)
  set x := p.side.sign * sInf (abs '' E) with hx
  have hsq : p.side.sign * p.side.sign = 1 := by
    cases p.side <;> norm_num [Side.sign]
  have h1 : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
  have hxe : x = e := by
    rw [hx, ← hmin]
    have her : 0 < p.side.sign * e := he.2
    have habs : |e| = p.side.sign * e := by
      rw [← abs_of_pos her, abs_mul, h1, one_mul]
    rw [habs, ← mul_assoc, hsq, one_mul]
  have hpast : (p.cursor (n + 1)).past =
      (p.cursor n).past.join ((linePiece 0 x).map (p.cursor n).chart) := by
    rw [hs]
    unfold Cursor.connect
    dsimp only
    rw [← hE, if_neg hne.ne_empty]
  have htr := N7_4.linePiece_trace_sub_closure_half 0 x
  have hm : (p.cursor n).past.finish = ((linePiece 0 x).map (p.cursor n).chart).start := by
    rw [hfin, curve_start_map isClosed_closure.isCompact hcont htr, N7_4.linePiece_start]
    simp [realPt, pt]
  have hroot : (p.cursor (n + 1)).chart (pt 0) = (p.cursor n).chart (linePiece 0 x).finish := by
    rw [← hfin1, hpast, N31_6.finish_join hm,
      curve_finish_map isClosed_closure.isCompact hcont htr]
  refine ⟨x, hxe ▸ he.2, ?_, ?_⟩
  · rw [hroot]
    congr 1
    exact N7_4.linePiece_finish 0 x
  · intro y hy
    have h2 : |x| = sInf (abs '' E) := by
      rw [hx, abs_mul, h1, one_mul,
        abs_of_nonneg (Real.sInf_nonneg (by rintro _ ⟨z, _, rfl⟩; exact abs_nonneg z))]
    rw [h2]
    exact csInf_le ((hfinE.image abs).bddBelow) ⟨y, hy, rfl⟩

/-- A point of the side ray where the cursor word is at most `-2`, or before which it is,
is not beyond the last wall mark. -/
theorem root_le_mark {k : ℝ} {s : Side} {u : Wall} {h0 : HField} {c : Cursor}
    (hg : CursorGeom k s u h0 c) (hnd : c.done = false) (htop : 0 < u.top) {x : ℝ}
    (hx : x ∈ s.ray)
    (hcase : c.w.cum s |x| ≤ -2 ∨ ∀ t ∈ Ioo 0 |x|, c.w.cum s t ≤ -2) :
    ∃ y : ℝ, c.chart (pt x) = realPt y ∧ ∃ i, s.sign * y ≤ u.pos i := by
  obtain ⟨_, _, _, hcont, _, _, _, _, _, _, _, _, hphys, _, hmono, hval, _⟩ := hg.chart_spec hnd
  have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have habs1 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
  set g : ℝ → ℝ := fun t => s.sign * (value (c.chart (realPt (s.sign * t)))).re with hgdef
  have hmono' : StrictMonoOn g (Ioi 0) := hmono
  -- the chart of a ray point is a real point with the sign of the side
  have hreal : ∀ t, 0 < t → ∃ y : ℝ, c.chart (realPt (s.sign * t)) = realPt y
      ∧ 0 < s.sign * y ∧ g t = s.sign * y := by
    intro t ht
    have h1 : 0 < s.sign * (s.sign * t) := by rwa [← mul_assoc, hsq, one_mul]
    obtain ⟨y, hy, hyc⟩ := hphys _ h1
    refine ⟨y, hyc.symm, hy, ?_⟩
    change s.sign * (value (c.chart (realPt (s.sign * t)))).re = s.sign * y
    rw [← hyc]
    rfl
  have hgabs : ∀ t, 0 < t → |(value (c.chart (realPt (s.sign * t)))).re| = g t := by
    intro t ht
    obtain ⟨y, hy, hpos, hgt⟩ := hreal t ht
    have h1 : (value (c.chart (realPt (s.sign * t)))).re = y := by rw [hy]; rfl
    rw [h1, hgt, ← abs_of_pos hpos, abs_mul, habs1, one_mul]
  -- between two ray distances there is a generic one, and there the wall is low
  have good : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ t ∈ Ioo a b, c.w.cum s t ≤ -2) →
      ∃ t ∈ Ioo a b, ∃ i, g t < u.pos i := by
    intro a b ha hab hcum
    have hfin : {t ∈ Ioi (0 : ℝ) | g t ∈ u.steps.map Prod.fst}.Finite := by
      refine Set.Finite.of_finite_image (f := g) ?_ (hmono'.injOn.mono fun t ht => ht.1)
      refine (u.steps.map Prod.fst).toFinset.finite_toSet.subset ?_
      rintro _ ⟨t, ht, rfl⟩
      exact List.mem_toFinset.2 ht.2
    obtain ⟨t, ht, hgen⟩ := ((Ioo_infinite hab).diff hfin).nonempty
    have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
    have hxt : s.sign * t ∈ s.ray := by
      change 0 < s.sign * (s.sign * t)
      rwa [← mul_assoc, hsq, one_mul]
    have habst : |s.sign * t| = t := by rw [abs_mul, habs1, one_mul, abs_of_pos ht0]
    have hnm : |(value (c.chart (realPt (s.sign * t)))).re| ∉ u.steps.map Prod.fst := by
      rw [hgabs t ht0]
      exact fun h => hgen ⟨ht0, h⟩
    have h1 := hval _ hxt hnm
    rw [habst, hgabs t ht0] at h1
    have h2 := hcum t ht
    rw [h1] at h2
    refine ⟨t, ht, ?_⟩
    by_contra hne
    push_neg at hne
    have h3 : u.val (g t) = u.top := by
      unfold Wall.val Wall.top
      exact congrArg _ (Finset.sum_congr rfl fun i _ => if_pos (hne i))
    rw [h3] at h2
    linarith
  have ha0 : 0 < |x| := by
    refine abs_pos.2 fun h => ?_
    have h1 : 0 < s.sign * x := hx
    rw [h, mul_zero] at h1
    exact lt_irrefl _ h1
  have hxa : s.sign * |x| = x := by
    have h1 : 0 < s.sign * x := hx
    have h2 : |x| = s.sign * x := by rw [← abs_of_pos h1, abs_mul, habs1, one_mul]
    rw [h2, ← mul_assoc, hsq, one_mul]
  obtain ⟨y, hy, _, hgy⟩ := hreal |x| ha0
  rw [hxa] at hy
  refine ⟨y, by exact_mod_cast hy, ?_⟩
  rw [← hgy]
  rcases hcase with hcase | hcase
  · have hev : ∀ᶠ t in 𝓝[>] |x|, c.w.cum s t ≤ -2 := by
      filter_upwards [eventually_cum_right c.w s |x|] with t ht
      rw [ht]; exact hcase
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨t, ht, i, hi⟩ := good |x| b (abs_nonneg x) hb fun t ht => hsub ht
    exact ⟨i, (hmono' ha0 (lt_trans ha0 ht.1) ht.1).le.trans hi.le⟩
  · obtain ⟨_, _, i₀, _⟩ := good 0 |x| le_rfl ha0 hcase
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ u.pos ⟨i₀, Finset.mem_univ _⟩
    refine ⟨i, ?_⟩
    have hlt : ∀ t ∈ Ioo 0 |x|, g t ≤ u.pos i := by
      intro t ht
      obtain ⟨t', ht', j, hj⟩ := good t |x| ht.1.le ht.2
        fun r hr => hcase r ⟨lt_trans ht.1 hr.1, hr.2⟩
      exact ((hmono' ht.1 (lt_trans ht.1 ht'.1) ht'.1).le.trans hj.le).trans
        (hmax j (Finset.mem_univ _))
    have hcl : ∀ t : ℝ, realPt (s.sign * t) ∈ closure half := by
      intro t
      exact N9_8.realPt_mem_closure_half _
    have hpole : c.chart (realPt (s.sign * |x|)) ≠ pole := by
      obtain ⟨z, hz, _⟩ := hreal |x| ha0
      rw [hz]
      exact OnePoint.coe_ne_infty _
    have hc1 : Continuous fun t : ℝ => realPt (s.sign * t) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul
        continuous_id))
    have hc2 : Continuous fun t : ℝ => c.chart (realPt (s.sign * t)) :=
      hcont.comp_continuous hc1 hcl
    have hc3 : ContinuousAt g |x| := by
      have h1 : ContinuousAt (fun t : ℝ => value (c.chart (realPt (s.sign * t)))) |x| :=
        ContinuousAt.comp (g := value) (N4_5.continuousAt_value hpole) hc2.continuousAt
      exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp h1)
    have hne : (𝓝[<] |x|).NeBot := inferInstance
    refine le_of_tendsto (hc3.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio |x|))) ?_
    filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
    exact hlt t ht

/-- A stage which does not end at the pole ends where the running sum is at most `-2`. -/
theorem stage_label_ae {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (hr : w.ready) :
    ∀ᵐ h ∂w.field k, (sampleStage (k, w, h)).generated ∧
      ((sampleStage (k, w, h)).path.finish ≠ pole →
        w.cum s |(value (sampleStage (k, w, h)).path.finish).re| ≤ -2) := by
  have hsamp := N42_1Sampler.sampler_sampleStage
  have hmap := N7_4.coupled_eq_map_sampleStage hk hr hsamp
  have hmeas : AEMeasurable (fun h => (sampleStage (k, w, h), h)) (w.field k) :=
    (N7_4.measurable_sampleStage_field hsamp k w).aemeasurable
  have h1 := N7_3ActiveStep.ae_stage_regular_of_passWordOK hk hw hr
  rw [← hmap] at h1
  filter_upwards [ae_of_ae_map hmeas h1, stage_end_ae hk hw hr] with h hh he
  obtain ⟨-, -, -, -, -, -, -, -, -, htop, -⟩ := hh
  refine ⟨he.1, fun hne => ?_⟩
  have hlife : (sampleStage (k, w, h)).life ≠ ⊤ := fun hl => hne (htop hl).1.2.1
  obtain ⟨x₀, _, hf, hc⟩ := he.2.2 hlife
  rw [hf]
  exact hc

/-- The same for every stage launched by the first walk. -/
theorem walk_stage_label_ae (r : SideRun) (hk : ordinary r.k)
    (hv : (r.u.inSide r.disk).valid) :
    ∀ᵐ h ∂r.law, ∀ n, ((r.up h).cursor n).done = false → ((r.up h).cursor n).w.ready →
      (sampleStage (r.k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).path.finish ≠ pole →
      ((r.up h).cursor n).w.cum r.s
        |(value (sampleStage (r.k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).path.finish).re|
          ≤ -2 := by
  obtain ⟨_, hP, -, hfresh, -, -⟩ :=
    IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk hv
  have : IsProbabilityMeasure r.law := hP
  have hfin : Measurable fun z : LaunchData × HField => (pathAt r.k z.1.2.2 z.2).finish :=
    N1_1.measurable_finish.comp ((measurable_pathAt r.k).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  set M : Set (LaunchData × HField) :=
    {z | (pathAt r.k z.1.2.2 z.2).finish ≠ pole ∧
      ¬ z.1.2.2.cum r.s |(value (pathAt r.k z.1.2.2 z.2).finish).re| ≤ -2} with hMdef
  have hrad : Measurable fun z : LaunchData × HField =>
      |(value (pathAt r.k z.1.2.2 z.2).finish).re| :=
    continuous_abs.measurable.comp
      (Complex.continuous_re.measurable.comp (N1_1.measurable_value.comp hfin))
  have hcum : Measurable fun z : LaunchData × HField =>
      z.1.2.2.cum r.s |(value (pathAt r.k z.1.2.2 z.2).finish).re| :=
    (N42_1WordReads.measurable_cum r.s).comp
      (hrad.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hMm : MeasurableSet M :=
    (hfin (measurableSet_singleton pole).compl).inter
      (measurableSet_le hcum measurable_const).compl
  set G : Set LaunchData := {p | PassWordOK r.k r.s p.2.2 ∧ p.2.2.ready} with hGdef
  have hbad : ∀ n, ∀ᵐ h ∂r.law, ¬ (((r.up h).cursor n).done = false ∧
      ((((), (r.up h).history n, ((r.up h).cursor n).w) : LaunchData) ∈ G) ∧
      (((((), (r.up h).history n, ((r.up h).cursor n).w) : LaunchData),
        ((r.up h).cursor n).h) ∈ M)) := by
    intro n
    have h := fresh_step_bound (X := Unit) r.law r.k (fun _ => ()) (fun h => r.up h) hfresh
      n M G 0 hMm (fun p hp => by
        refine le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)
        filter_upwards [stage_label_ae hk hp.1 hp.2] with y hy
        intro hy2
        have h3 : (pathAt r.k p.2.2 y).finish ≠ pole ∧
            ¬ p.2.2.cum r.s |(value (pathAt r.k p.2.2 y).finish).re| ≤ -2 := hy2
        rw [← pathAt_eq hy.1] at h3
        exact h3.2 (hy.2 h3.1))
    rw [zero_mul] at h
    exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm h zero_le)
  filter_upwards [ae_all_iff.2 hbad, walkFacts_ae r hk hv] with h hb hf
  intro n hnd hr hne
  have hgen : (sampleStage (r.k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).generated :=
    hf.up_gen n hnd hr
  by_contra hcon
  refine hb n ⟨hnd, ⟨(hf.up_geom n).word_ok, hr⟩, ?_⟩
  change (pathAt r.k ((r.up h).cursor n).w ((r.up h).cursor n).h).finish ≠ pole ∧
    ¬ ((r.up h).cursor n).w.cum r.s
      |(value (pathAt r.k ((r.up h).cursor n).w ((r.up h).cursor n).h).finish).re| ≤ -2
  rw [← pathAt_eq hgen]
  exact ⟨hne, hcon⟩

/-- Almost surely every later root of the first walk is sent by the disk chart to a point of
modulus at most one, when the wall ends above the threshold and no mark is beyond one. -/
theorem root_near (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (hu : r.u.valid) (hM : Middle r.M) (hfree : ∀ i, r.u.pos i ≤ 1) (htop : 0 < r.u.top) :
    ∀ᵐ h ∂r.law, ∀ n, ((r.up h).cursor (n + 1)).done = false →
      ∃ z : ℝ, r.disk.chart (((r.up h).cursor (n + 1)).chart (pt 0)) = realPt z ∧ |z| ≤ 1 := by
  have hsgn : r.s.sign * r.s.sign = 1 := by
    cases r.s <;> norm_num [Side.sign]
  have habs1 : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
  filter_upwards [walkFacts_ae r hk hv, walk_stage_end_ae r hk hv,
    walk_stage_label_ae r hk hv] with h hf hends hlabel n hnd1
  have htop' : 0 < (r.up h).data.top := by
    change 0 < (r.u.inSide r.disk).top
    rw [N8_2Wall.top_inSide]; exact htop
  obtain ⟨hnd, x, hx, heq, hcase⟩ := next_root (r.up h) (n := n) (hf.up_geom n)
    (hf.up_geom (n + 1)) hnd1 (hf.up_gen n) (hends n)
  -- the new root is not beyond the last mark of the wall in the disk frame
  have key : ∃ y : ℝ, ((r.up h).cursor (n + 1)).chart (pt 0) = realPt y ∧ r.s.sign * y > 0 ∧
      ∃ i, r.s.sign * y ≤ (r.u.inSide r.disk).pos i := by
    have pos : ∀ x' : ℝ, x' ∈ r.s.ray → ∀ y : ℝ,
        ((r.up h).cursor n).chart (pt x') = realPt y → r.s.sign * y > 0 := by
      intro x' hx' y hy
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hphys, _⟩ := (hf.up_geom n).chart_spec hnd
      obtain ⟨y', hy', hyc⟩ := hphys x' hx'
      have h1 : (pt (y' : ℂ) : Sph) = pt (y : ℂ) := hyc.trans hy
      have h2 : y' = y := by exact_mod_cast OnePoint.coe_injective h1
      exact h2 ▸ hy'
    by_cases hr : ((r.up h).cursor n).w.ready
    · rcases hcase with ⟨hnr, _⟩ | ⟨_, hlife, hfinish⟩
      · exact absurd hr hnr
      have hcum : ((r.up h).cursor n).w.cum r.s |x| ≤ -2 := by
        have hfinish' : (sampleStage (r.k, ((r.up h).cursor n).w,
            ((r.up h).cursor n).h)).path.finish = realPt x := hfinish
        have h1 := hlabel n hnd hr (by rw [hfinish']; exact OnePoint.coe_ne_infty _)
        rw [hfinish'] at h1
        exact h1
      obtain ⟨y, hy, i, hi⟩ := root_le_mark (hf.up_geom n) hnd htop' hx (Or.inl hcum)
      exact ⟨y, heq.trans hy, pos x hx y hy, i, hi⟩
    · obtain ⟨x', hx', heq', hmin⟩ := next_root_first (r.up h) (hf.up_geom n)
        (hf.up_geom (n + 1)) hnd1 (hf.up_gen n) (hends n) hr
      have hok := (hf.up_geom n).word_ok
      have h0 := cum_le_of_not_ready hk hok hr
      obtain ⟨y, hy, i, hi⟩ := root_le_mark (hf.up_geom n) hnd htop' hx'
        (Or.inr fun t ht => by
          rw [cum_eq_zero_before_sites hok.1 _ ht.1.le ht.2 hmin]
          exact h0)
      exact ⟨y, heq'.trans hy, pos x' hx' y hy, i, hi⟩
  obtain ⟨y, hy, hypos, i, hi⟩ := key
  have hfull := N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
    (disjoint_middle_physicalRay hM r.s)
  obtain ⟨hat, hmono, hinv, _⟩ := N7_4.atReal_realInv_props (q := r.disk) hfull.2.1
    hfull.2.2.1 hfull.2.2.2.1 hfull.2.2.2.2.2.2.1 hfull.2.2.2.2.2.2.2
  have hmem : (r.u.inSide r.disk).steps.get i ∈ r.u.steps.map fun m =>
      (|r.disk.realInv (r.disk.side.sign * m.1)|, m.2) := List.get_mem _ _
  obtain ⟨⟨z, dz⟩, hz, hzeq⟩ := List.mem_map.1 hmem
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hz
  have hside : r.disk.side = r.s := hfull.2.2.1
  have hz0 : 0 < z := by
    have h1 := hu.2 j
    unfold Wall.pos at h1
    rwa [hj] at h1
  have hz1 : z ≤ 1 := by
    have h1 := hfree j
    unfold Wall.pos at h1
    rwa [hj] at h1
  have hzray : r.s.sign * z ∈ r.s.ray := by
    change 0 < r.s.sign * (r.s.sign * z)
    rwa [← mul_assoc, hsgn, one_mul]
  obtain ⟨hx0ray, hx0⟩ := hinv _ hzray
  have habs : ∀ a : ℝ, a ∈ r.s.ray → |a| = r.s.sign * a := by
    intro a ha
    have h0 : 0 < r.s.sign * a := ha
    rw [← abs_of_pos h0, abs_mul, habs1, one_mul]
  have hle : r.s.sign * y ≤ r.s.sign * r.disk.realInv (r.s.sign * z) := by
    have h1 : (r.u.inSide r.disk).pos i = |r.disk.realInv (r.s.sign * z)| := by
      change ((r.u.inSide r.disk).steps.get i).1 = _
      rw [← hzeq, hside]
    rw [h1, habs _ hx0ray] at hi
    exact hi
  have hyray : y ∈ r.s.ray := hypos
  have hmon : r.s.sign * r.disk.atReal y
      ≤ r.s.sign * r.disk.atReal (r.disk.realInv (r.s.sign * z)) := by
    have hm : MonotoneOn r.disk.atReal r.s.ray := StrictMonoOn.monotoneOn hmono
    have hsgnc : r.s.sign = -1 ∨ r.s.sign = 1 := by
      cases r.s <;> simp [Side.sign]
    rcases hsgnc with h1 | h1
    · rw [h1] at hle ⊢
      have h2 := hm (h1 ▸ hx0ray) hyray (by linarith)
      linarith
    · rw [h1] at hle ⊢
      have h2 := hm hyray (h1 ▸ hx0ray) (by linarith)
      linarith
  have hsmall : |r.disk.atReal y| ≤ 1 := by
    have h1 : r.s.sign * r.disk.atReal (r.disk.realInv (r.s.sign * z)) = z := by
      rw [hx0, ← mul_assoc, hsgn, one_mul]
    have h3 : r.s.sign * r.disk.atReal y ≤ z := h1 ▸ hmon
    have h4 : |r.disk.atReal y| = r.s.sign * r.disk.atReal y := habs _ (hat y hyray).1
    linarith
  exact ⟨r.disk.atReal y, by rw [hy]; exact (hat y hyray).2, hsmall⟩

/-- Almost surely no later segment of the first walk starts near the far end, when the wall
ends above the threshold there. -/
theorem quiet_top (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (hu : r.u.valid) (hM : Middle r.M) (hfree : ∀ i, r.u.pos i ≤ 1) (htop : 0 < r.u.top)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ h ∂r.law, ∀ n, r.used h (false, n) → 0 < n →
      (r.piece h (false, n)).start ∉ End.top.near d := by
  filter_upwards [walkFacts_ae r hk hv, root_near r hk hv hu hM hfree htop]
    with h hf hroot n hused hn
  have hnl : n < (r.up h).length := hused
  have hnd := running_of_lt_length (r.up h) hnl
  have hstart : (segment (r.up h) n).start = ((r.up h).cursor n).chart (pt 0) := by
    obtain ⟨c, hc, hm⟩ := step_join (r.up h) (hf.up_geom n) hnd (hf.up_gen n hnd)
    have hseg : segment (r.up h) n = c := by
      unfold segment
      rw [hc]
      exact after_join_simple hm (hf.up_geom n).piece.simple
        (hc ▸ (hf.up_geom (n + 1)).piece.simple)
    have hfe := (hf.up_geom n).finish_eq
    rw [if_neg (by rw [hnd]; exact Bool.false_ne_true)] at hfe
    rw [hseg, ← hm, hfe]
  have htr : (segment (r.up h) n).trace ⊆ closure half :=
    (segment_trace_subset (r.up h) hf.up_geom hf.up_gen hnl).trans hf.up_good.2.1.2.2
  have hps : (r.piece h (false, n)).start
      = r.disk.chart (((r.up h).cursor n).chart (pt 0)) := by
    have h1 : (r.piece h (false, n)) = (segment (r.up h) n).map r.disk.chart := rfl
    rw [h1, N7_3Base.curve_start_map isClosed_closure.isCompact
      (show ContinuousOn r.disk.chart (closure half) from
        N8_2Pocket.continuousOn_incident hM r.s) htr, hstart]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz, hz1⟩ := hroot m hnd
  intro hnear
  rw [hps, hz] at hnear
  have hlow : low (-d) (exchange (realPt z)) := hnear
  by_cases hz0 : z = 0
  · rw [hz0] at hlow
    have h1 : exchange (realPt 0) = pole := by
      change exchange (pt ((0 : ℝ) : ℂ)) = pole
      rw [Complex.ofReal_zero]
      exact N7_4.exchange_pt_zero
    rw [h1] at hlow
    rcases hlow with h2 | ⟨h2, _⟩
    · exact OnePoint.infty_ne_coe _ h2
    · exact h2 rfl
  · have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz0
    have h1 : exchange (realPt z) = pt (-(z : ℂ)⁻¹) := N7_4.exchange_pt hzc
    rw [h1] at hlow
    rcases hlow with h2 | ⟨_, hl⟩
    · have h3 : -(z : ℂ)⁻¹ = 0 := OnePoint.coe_injective h2
      exact neg_ne_zero.2 (inv_ne_zero hzc) h3
    · have h3 : level (pt (-(z : ℂ)⁻¹)) = -Real.log |z| := by
        change Real.log ‖-(z : ℂ)⁻¹‖ = _
        rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.log_inv]
      rw [h3] at hl
      have h4 : Real.log |z| ≤ 0 := Real.log_nonpos (abs_nonneg z) hz1
      linarith

end IGBlueprint.Lib.N10_7
