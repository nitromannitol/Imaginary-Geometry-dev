import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N10_7WalkTrace
import IGBlueprint.Lib.N10_7Near
import IGBlueprint.Lib.N27_4_CoupledPath
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N42_1Sampler

/-!
Node 10.7: almost surely no later segment of the first walk starts near the tip. Every such
segment starts at a point of the side ray at or beyond the first mark, which the disk chart
sends to a point of modulus at least one.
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

/-- The pole together with the open side ray: where a stage can end. -/
def endSet (s : Side) : Set Sph := insert pole (realPt '' s.ray)

theorem measurableSet_endSet (s : Side) : MeasurableSet (endSet s) := by
  have hray : IsOpen s.ray :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_id (X := ℝ)))
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hinj : Function.Injective realPt := fun a b h =>
    Complex.ofReal_injective (OnePoint.coe_injective h)
  refine MeasurableSet.insert ?_ pole
  exact hray.measurableSet.image_of_continuousOn_injOn hc.continuousOn hinj.injOn

/-- A sampled stage of an active word ends at the pole, or, if it dies, at a point of the
side ray where the height is at most minus two. -/
theorem stage_end_ae {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (hr : w.ready) :
    ∀ᵐ h ∂w.field k,
      (sampleStage (k, w, h)).generated ∧ (sampleStage (k, w, h)).path.finish ∈ endSet s ∧
      ((sampleStage (k, w, h)).life ≠ ⊤ → ∃ x₀ ∈ s.ray,
        (sampleStage (k, w, h)).path.finish = realPt x₀ ∧ w.cum s |x₀| ≤ -2) := by
  have hsamp := N42_1Sampler.sampler_sampleStage
  have hmap := N7_4.coupled_eq_map_sampleStage hk hr hsamp
  have hmeas : AEMeasurable (fun h => (sampleStage (k, w, h), h)) (w.field k) :=
    (N7_4.measurable_sampleStage_field hsamp k w).aemeasurable
  have h1 := (N7_3ActiveStep.ae_stage_regular_of_passWordOK hk hw hr).and
    (N27_4.ae_isIntegratedSLEPath_coupled hk.1 hw.1)
  rw [← hmap] at h1
  filter_upwards [ae_of_ae_map hmeas h1] with h hh
  obtain ⟨⟨hgen, hfr, hsimple, -, -, -, -, -, -, htop, -⟩, B, hB⟩ := hh
  have hfin : (sampleStage (k, w, h)).life ≠ ⊤ → ∃ x₀ ∈ s.ray,
      (sampleStage (k, w, h)).path.finish = realPt x₀ ∧ w.cum s |x₀| ≤ -2 := by
    intro hlife
    have hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r := fun r hr0 => by
      have h2 := hw.2 r hr0
      unfold avoid at h2
      linarith [hk.1]
    obtain ⟨x₀, hx₀, hfin, -, -, hcum⟩ := N7_4.finite_life_endpoint_on_side hk.1 hr hopp
      hfr hgen hsimple hB hlife
    exact ⟨x₀, hx₀, hfin, hcum⟩
  refine ⟨hgen, ?_, hfin⟩
  by_cases hlife : (sampleStage (k, w, h)).life = ⊤
  · exact mem_insert_iff.2 (Or.inl (htop hlife).1.2.1)
  · obtain ⟨x₀, hx₀, hf, -⟩ := hfin hlife
    exact mem_insert_iff.2 (Or.inr ⟨x₀, hx₀, hf.symm⟩)

/-- Every stage launched by the first walk ends at the pole or on the side ray. -/
theorem walk_stage_end_ae (r : SideRun) (hk : ordinary r.k)
    (hv : (r.u.inSide r.disk).valid) :
    ∀ᵐ h ∂r.law, ∀ n, ((r.up h).cursor n).done = false → ((r.up h).cursor n).w.ready →
      (sampleStage (r.k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).path.finish
        ∈ endSet r.s := by
  obtain ⟨_, hP, -, hfresh, -, -⟩ :=
    IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk hv
  have : IsProbabilityMeasure r.law := hP
  have hfin : Measurable fun z : LaunchData × HField => (pathAt r.k z.1.2.2 z.2).finish :=
    N1_1.measurable_finish.comp ((measurable_pathAt r.k).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  set M : Set (LaunchData × HField) :=
    {z | (pathAt r.k z.1.2.2 z.2).finish ∉ endSet r.s} with hMdef
  have hMm : MeasurableSet M := hfin (measurableSet_endSet r.s).compl
  set G : Set LaunchData := {p | PassWordOK r.k r.s p.2.2 ∧ p.2.2.ready} with hGdef
  have hbad : ∀ n, ∀ᵐ h ∂r.law, ¬ (((r.up h).cursor n).done = false ∧
      ((((), (r.up h).history n, ((r.up h).cursor n).w) : LaunchData) ∈ G) ∧
      (((((), (r.up h).history n, ((r.up h).cursor n).w) : LaunchData),
        ((r.up h).cursor n).h) ∈ M)) := by
    intro n
    have h := fresh_step_bound (X := Unit) r.law r.k (fun _ => ()) (fun h => r.up h) hfresh
      n M G 0 hMm (fun p hp => by
        refine le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)
        filter_upwards [stage_end_ae hk hp.1 hp.2] with y hy
        intro hy2
        have h3 : (pathAt r.k p.2.2 y).finish ∉ endSet r.s := hy2
        rw [← pathAt_eq hy.1] at h3
        exact h3 hy.2.1)
    rw [zero_mul] at h
    exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm h zero_le)
  filter_upwards [ae_all_iff.2 hbad, walkFacts_ae r hk hv] with h hb hf
  intro n hnd hr
  have hgen : (sampleStage (r.k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).generated :=
    hf.up_gen n hnd hr
  by_contra hcon
  refine hb n ⟨hnd, ⟨(hf.up_geom n).word_ok, hr⟩, ?_⟩
  change (pathAt r.k ((r.up h).cursor n).w ((r.up h).cursor n).h).finish ∉ endSet r.s
  rw [← pathAt_eq hgen]
  exact hcon

/-- A running step of a pass moves the root to a point of the side ray. It is a mark of the
word, or the end of the sampled stage. -/
theorem next_root (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hg1 : CursorGeom p.k p.side p.data p.field (p.cursor (n + 1)))
    (hnd1 : (p.cursor (n + 1)).done = false)
    (hgen : (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated)
    (hend : (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.finish ∈ endSet p.side) :
    (p.cursor n).done = false ∧ ∃ x ∈ p.side.ray,
      (p.cursor (n + 1)).chart (pt 0) = (p.cursor n).chart (pt x) ∧
      ((¬ (p.cursor n).w.ready ∧ x ∈ (p.cursor n).w.sites p.side) ∨
        ((p.cursor n).w.ready ∧
          (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).life ≠ ⊤ ∧
          (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.finish = realPt x)) := by
  have hstep : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
    unfold Pass.cursor
    rw [Function.iterate_succ_apply']
  have hnd : (p.cursor n).done = false := by
    by_contra h
    have hd : (p.cursor n).done = true := by simpa using h
    have : p.cursor (n + 1) = p.cursor n := by
      rw [hstep]; unfold Cursor.step; rw [if_pos hd]
    rw [this, hd] at hnd1
    exact Bool.noConfusion hnd1
  obtain ⟨_, _, _, hcont, _⟩ := hg.chart_spec hnd
  have hfin1 : (p.cursor (n + 1)).past.finish = (p.cursor (n + 1)).chart (pt 0) := by
    have h := hg1.finish_eq
    rwa [if_neg (by rw [hnd1]; decide)] at h
  have hfin : (p.cursor n).past.finish = (p.cursor n).chart (pt 0) := by
    have h := hg.finish_eq
    rwa [if_neg (by rw [hnd]; decide)] at h
  have key : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 →
      (p.cursor (n + 1)).past = (p.cursor n).past.join (X.map (p.cursor n).chart) →
      (p.cursor (n + 1)).chart (pt 0) = (p.cursor n).chart X.finish := by
    intro X hX h0 hpast
    have hm : (p.cursor n).past.finish = (X.map (p.cursor n).chart).start := by
      rw [hfin, curve_start_map isClosed_closure.isCompact hcont hX, h0]
    rw [← hfin1, hpast, N31_6.finish_join hm,
      curve_finish_map isClosed_closure.isCompact hcont hX]
  refine ⟨hnd, ?_⟩
  by_cases hr : (p.cursor n).w.ready
  · set a := sampleStage (p.k, (p.cursor n).w, (p.cursor n).h) with ha
    have hag : a.generated := hgen hnd hr
    have hs : p.cursor (n + 1) = (p.cursor n).activeStep p.k := by
      rw [hstep]
      unfold Cursor.step
      rw [if_neg (by rw [hnd]; decide), if_pos hr]
    have hlife : a.life ≠ ⊤ := by
      intro hlife
      rw [hs] at hnd1
      unfold Cursor.activeStep Cursor.complete at hnd1
      dsimp only at hnd1
      rw [← ha, if_pos hlife] at hnd1
      exact Bool.noConfusion hnd1
    have hpast : (p.cursor (n + 1)).past = (p.cursor n).past.join (a.path.map (p.cursor n).chart) := by
      rw [hs]
      unfold Cursor.activeStep Cursor.complete
      dsimp only
      rw [← ha, if_neg hlife]
    have hroot := key a.path (path_in_closure_half hag)
      (by rw [N4_3Start.path_start hag]; simp [realPt, pt]) hpast
    have hne : a.path.finish ≠ pole := by
      intro h
      refine hg1.pole_not_mem hnd1 ?_
      have h2 : (p.cursor (n + 1)).past.finish = pole := by
        rw [hfin1, hroot, h]
        obtain ⟨_, _, _, _, _, _, _, _, hpole, _⟩ := hg.chart_spec hnd
        exact hpole
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, h2⟩
    have he : a.path.finish ∈ endSet p.side := hend hnd hr
    rcases mem_insert_iff.1 he with h | ⟨x, hx, hxf⟩
    · exact absurd h hne
    refine ⟨x, hx, ?_, Or.inr ⟨hr, hlife, hxf.symm⟩⟩
    rw [hroot, ← hxf]
    rfl
  · have hs : p.cursor (n + 1) = (p.cursor n).connect p.k p.side := by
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
    have hxe : x = e := by
      rw [hx, ← hmin]
      have her : 0 < p.side.sign * e := he.2
      have hsq : p.side.sign * p.side.sign = 1 := by
        cases p.side <;> norm_num [Side.sign]
      have habs : |e| = p.side.sign * e := by
        rw [← abs_of_pos her, abs_mul]
        have h1 : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
        rw [h1, one_mul]
      rw [habs, ← mul_assoc, hsq, one_mul]
    have hpast : (p.cursor (n + 1)).past =
        (p.cursor n).past.join ((linePiece 0 x).map (p.cursor n).chart) := by
      rw [hs]
      unfold Cursor.connect
      dsimp only
      rw [← hE, if_neg hne.ne_empty]
    have hroot := key (linePiece 0 x) (N7_4.linePiece_trace_sub_closure_half _ _)
      (by rw [N7_4.linePiece_start]; simp [realPt, pt]) hpast
    refine ⟨x, hxe ▸ he.2, ?_, Or.inl ⟨hr, hxe ▸ he.1⟩⟩
    rw [hroot]
    congr 1
    exact N7_4.linePiece_finish 0 x

/-- The chart of a running cursor moves outwards along the side ray. -/
theorem root_mono {k : ℝ} {s : Side} {u : Wall} {h0 : HField} {c : Cursor}
    (hg : CursorGeom k s u h0 c) (hnd : c.done = false) {y x : ℝ}
    (hy : c.chart (pt 0) = realPt y) (hx : x ∈ s.ray) :
    ∃ y' : ℝ, c.chart (pt x) = realPt y' ∧ s.sign * y ≤ s.sign * y' := by
  obtain ⟨_, _, _, hcont, _, _, _, _, _, _, _, _, hray, _, hmono, _⟩ := hg.chart_spec hnd
  have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign, Side.select]
  have ht : 0 < s.sign * x := hx
  have hxx : s.sign * (s.sign * x) = x := by rw [← mul_assoc, hsq, one_mul]
  obtain ⟨y', -, hy'⟩ := hray x ht
  have hy'2 : c.chart (pt x) = realPt y' := hy'.symm
  refine ⟨y', hy'2, ?_⟩
  set F : ℝ → ℝ := fun t => s.sign * (value (c.chart (pt ((s.sign * t : ℝ) : ℂ)))).re with hF
  have hmem : ∀ t : ℝ, pt ((s.sign * t : ℝ) : ℂ) ∈ closure half := fun t =>
    N7_4.linePiece_trace_sub_closure_half (s.sign * t) (s.sign * t) (by
      rw [N7_4.linePiece_trace]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [realPt]⟩)
  have h0mem : pt 0 ∈ closure half := by
    have := hmem 0
    rwa [mul_zero, Complex.ofReal_zero] at this
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (s.sign * y)) := by
    have h1 : Tendsto (fun t : ℝ => pt ((s.sign * t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hmem⟩
      have hc : Continuous fun t : ℝ => pt ((s.sign * t : ℝ) : ℂ) :=
        OnePoint.continuous_coe.comp
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have h2 := hc.tendsto (0 : ℝ)
      rw [mul_zero, Complex.ofReal_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t : ℝ => c.chart (pt ((s.sign * t : ℝ) : ℂ))) (𝓝[>] (0 : ℝ))
        (𝓝 (realPt y)) := hy ▸ (hcont (pt 0) h0mem).tendsto.comp h1
    have h4 : ContinuousAt value (realPt y) := by
      change ContinuousAt value ((y : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have h5 := (Complex.continuous_re.continuousAt.tendsto.comp
      (h4.tendsto.comp h3)).const_mul s.sign
    exact h5
  have hle : s.sign * y ≤ F (s.sign * x) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with t htm
    exact (hmono htm.1 ht htm.2).le
  have hv : F (s.sign * x) = s.sign * y' := by
    rw [hF]
    dsimp only
    rw [hxx, hy'2]
    rfl
  exact hv ▸ hle

/-- After the first cursor, the root of the walk and the whole ray of its side lie on the
boundary of the disk at modulus at least one. -/
theorem root_far (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (hM : Middle r.M) (hfree : ∀ i, 1 ≤ r.u.pos i) :
    ∀ᵐ h ∂r.law, ∀ n, 0 < n → ((r.up h).cursor n).done = false →
      ∀ x : ℝ, x = 0 ∨ x ∈ r.s.ray →
      ∃ z : ℝ, r.disk.chart (((r.up h).cursor n).chart (pt x)) = realPt z ∧ 1 ≤ |z| := by
  have hsgn : r.s.sign * r.s.sign = 1 := by
    cases r.s <;> norm_num [Side.sign]
  have habs1 : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
  have habs : ∀ x : ℝ, x ∈ r.s.ray → |x| = r.s.sign * x := by
    intro x hx
    have h0 : 0 < r.s.sign * x := hx
    rw [← abs_of_pos h0, abs_mul, habs1, one_mul]
  have hfirst : ∀ᵐ h ∂r.law, (passWord r.k r.s (r.u.inSide r.disk)).ready →
      (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).life ≠ ⊤ →
      ∃ x₀ ∈ r.s.ray,
        (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).path.finish = realPt x₀ ∧
        (passWord r.k r.s (r.u.inSide r.disk)).cum r.s |x₀| ≤ -2 := by
    by_cases hr : (passWord r.k r.s (r.u.inSide r.disk)).ready
    · have h1 := stage_end_ae (s := r.s) hk (N7_3Base.passWord_ok hk r.s hv) hr
      have h2 : ∀ᵐ h ∂r.law,
          (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).generated ∧
          (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).path.finish
            ∈ endSet r.s ∧
          ((sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).life ≠ ⊤ →
            ∃ x₀ ∈ r.s.ray,
              (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).path.finish
                = realPt x₀ ∧
              (passWord r.k r.s (r.u.inSide r.disk)).cum r.s |x₀| ≤ -2) := h1
      filter_upwards [h2] with h hh _ using hh.2.2
    · exact Filter.Eventually.of_forall fun h hr' => absurd hr' hr
  filter_upwards [walkFacts_ae r hk hv, walk_stage_end_ae r hk hv, hfirst]
    with h hf hends hfin
  -- the root of the walk stays at or beyond one wall position
  have inv : ∀ m, 0 < m → ((r.up h).cursor m).done = false →
      ∃ i : (r.u.inSide r.disk).Idx, ∃ y : ℝ,
        ((r.up h).cursor m).chart (pt 0) = realPt y ∧
        (r.u.inSide r.disk).pos i ≤ r.s.sign * y := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ hnd1
      obtain ⟨hnd, x, hx, heq, hcase⟩ := next_root (r.up h) (n := m) (hf.up_geom m)
        (hf.up_geom (m + 1)) hnd1 (hf.up_gen m) (hends m)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have heq' : ((r.up h).cursor 1).chart (pt 0) = realPt x := heq
        have hxr : x ∈ r.s.ray := hx
        have hax := habs x hxr
        rcases hcase with ⟨_, hsite⟩ | ⟨hready, hlife, hfinish⟩
        · have hsite' : x ∈ (passWord r.k r.s (r.u.inSide r.disk)).sites r.s := hsite
          obtain ⟨b, hb⟩ := hsite'
          have hat : (passWord r.k r.s (r.u.inSide r.disk)).atSide r.s =
              ((r.u.inSide r.disk).change fun x => -2 + x).marks r.s := by
            cases r.s <;> rfl
          rw [hat] at hb
          unfold Wall.marks Wall.change at hb
          rcases List.mem_cons.1 hb with h0 | h0
          · have hx0 : x = 0 := congrArg Prod.fst h0
            have : 0 < r.s.sign * x := hxr
            rw [hx0, mul_zero] at this
            exact absurd this (lt_irrefl _)
          · obtain ⟨m', hm', hm'eq⟩ := List.mem_map.1 h0
            obtain ⟨m'', hm'', rfl⟩ := List.mem_map.1 hm'
            obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm''
            refine ⟨i, x, heq', le_of_eq ?_⟩
            have h1 : r.s.sign * ((r.u.inSide r.disk).steps.get i).1 = x := by
              rw [hi]; exact congrArg Prod.fst hm'eq
            unfold Wall.pos
            rw [← h1, ← mul_assoc, hsgn, one_mul]
        · have hready' : (passWord r.k r.s (r.u.inSide r.disk)).ready := hready
          have hlife' : (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).life
              ≠ ⊤ := hlife
          have hfinish' : (sampleStage (r.k, passWord r.k r.s (r.u.inSide r.disk), h)).path.finish
              = realPt x := hfinish
          obtain ⟨x₀, _, hx₀, hcum⟩ := hfin hready' hlife'
          have hxx : x = x₀ := by
            have h1 : (pt (x : ℂ) : Sph) = pt (x₀ : ℂ) := hfinish'.symm.trans hx₀
            exact_mod_cast OnePoint.coe_injective h1
          rw [← hxx, N7_4.passWord_cum_side hv (abs_nonneg x)] at hcum
          have hbot : 0 < (r.u.inSide r.disk).bottom :=
            (N7_4.passWord_ready_iff hk hv).1 hready'
          have hex : ∃ i, (r.u.inSide r.disk).pos i ≤ |x| := by
            by_contra hne
            push_neg at hne
            have h0 : (r.u.inSide r.disk).val |x| = (r.u.inSide r.disk).bottom := by
              unfold Wall.val
              rw [Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hne i)), add_zero]
            rw [h0] at hcum
            linarith
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, x, heq', hax ▸ hi⟩
      · obtain ⟨i, y, hy, hle⟩ := ih hm hnd
        obtain ⟨y', hy', hyy⟩ := root_mono (hf.up_geom m) hnd (y := y) (x := x) hy hx
        exact ⟨i, y', heq.trans hy', le_trans hle hyy⟩
  intro n hn hnd x hx
  obtain ⟨i, y₀, hy₀, hle₀⟩ := inv n hn hnd
  obtain ⟨y, hy, hyy⟩ : ∃ y : ℝ, ((r.up h).cursor n).chart (pt x) = realPt y ∧
      r.s.sign * y₀ ≤ r.s.sign * y := by
    rcases hx with rfl | hx
    · exact ⟨y₀, by rw [Complex.ofReal_zero]; exact hy₀, le_rfl⟩
    · exact root_mono (hf.up_geom n) hnd hy₀ hx
  have hle := le_trans hle₀ hyy
  -- in the disk the real point has modulus at least one
  have hfull := N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
    (disjoint_middle_physicalRay hM r.s)
  obtain ⟨hat, hmono, hinv, _⟩ := N7_4.atReal_realInv_props (q := r.disk) hfull.2.1
    hfull.2.2.1 hfull.2.2.2.1 hfull.2.2.2.2.2.2.1 hfull.2.2.2.2.2.2.2
  change ((r.u.inSide r.disk).steps.get i).1 ≤ r.s.sign * y at hle
  have hmem : (r.u.inSide r.disk).steps.get i ∈ r.u.steps.map fun m =>
      (|r.disk.realInv (r.disk.side.sign * m.1)|, m.2) := List.get_mem _ _
  obtain ⟨⟨z, dz⟩, hz, hzeq⟩ := List.mem_map.1 hmem
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hz
  have hside : r.disk.side = r.s := hfull.2.2.1
  have hz1 : 1 ≤ z := by
    have h1 := hfree j
    unfold Wall.pos at h1
    rw [hj] at h1
    exact h1
  have hzray : r.s.sign * z ∈ r.s.ray := by
    show 0 < r.s.sign * (r.s.sign * z)
    rw [← mul_assoc, hsgn, one_mul]
    linarith
  obtain ⟨hx0ray, hx0⟩ := hinv _ hzray
  have hle' : r.s.sign * r.disk.realInv (r.s.sign * z) ≤ r.s.sign * y := by
    have h1 : ((r.u.inSide r.disk).steps.get i).1
        = |r.disk.realInv (r.s.sign * z)| := by
      rw [← hzeq, hside]
    rw [h1] at hle
    exact (habs _ hx0ray) ▸ hle
  have hyray : y ∈ r.s.ray := by
    have h1 : 0 < r.s.sign * r.disk.realInv (r.s.sign * z) := hx0ray
    exact lt_of_lt_of_le h1 hle'
  have hmon : r.s.sign * r.disk.atReal (r.disk.realInv (r.s.sign * z))
      ≤ r.s.sign * r.disk.atReal y := by
    have hm : MonotoneOn r.disk.atReal r.s.ray := StrictMonoOn.monotoneOn hmono
    have hsgnc : r.s.sign = -1 ∨ r.s.sign = 1 := by
      cases r.s <;> simp [Side.sign]
    rcases hsgnc with h1 | h1
    · rw [h1] at hle' ⊢
      have h2 := hm hyray (h1 ▸ hx0ray) (by linarith)
      linarith
    · rw [h1] at hle' ⊢
      have h2 := hm (h1 ▸ hx0ray) hyray (by linarith)
      linarith
  have hbig : 1 ≤ |r.disk.atReal y| := by
    have h1 : r.s.sign * r.disk.atReal (r.disk.realInv (r.s.sign * z)) = z := by
      have h2 : r.disk.atReal (r.disk.realInv (r.s.sign * z)) = r.s.sign * z := hx0
      rw [h2, ← mul_assoc, hsgn, one_mul]
    have h3 : z ≤ r.s.sign * r.disk.atReal y := h1 ▸ hmon
    have h4 : r.s.sign * r.disk.atReal y ≤ |r.disk.atReal y| := by
      calc r.s.sign * r.disk.atReal y ≤ |r.s.sign * r.disk.atReal y| := le_abs_self _
        _ = |r.disk.atReal y| := by rw [abs_mul, habs1, one_mul]
    linarith
  exact ⟨r.disk.atReal y, by rw [hy]; exact (hat y hyray).2, hbig⟩

/-- Almost surely no later piece of the first walk starts near the bottom end. -/
theorem quiet_start (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (hM : Middle r.M) (hfree : ∀ i, 1 ≤ r.u.pos i) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ h ∂r.law, ∀ n, r.used h (false, n) → 0 < n →
      (r.piece h (false, n)).start ∉ End.bottom.near d := by
  filter_upwards [walkFacts_ae r hk hv, root_far r hk hv hM hfree] with h hf hroot n hused hn
  have hnl : n < (r.up h).length := hused
  have hnd := running_of_lt_length (r.up h) hnl
  -- the start of the segment is the root of the cursor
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
  obtain ⟨z, hz, hz1⟩ := hroot n hn hnd 0 (Or.inl rfl)
  rw [Complex.ofReal_zero] at hz
  intro hnear
  rw [hps, hz] at hnear
  have hlow : low (-d) (realPt z) := hnear
  rcases hlow with h0 | ⟨_, hl⟩
  · have h1 : z = 0 := by
      have h2 : (pt (z : ℂ) : Sph) = pt 0 := h0
      exact_mod_cast OnePoint.coe_injective h2
    rw [h1, abs_zero] at hz1
    linarith
  · have h1 : level (realPt z) = Real.log |z| := by
      show Real.log ‖((z : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1] at hl
    have h2 := Real.log_nonneg hz1
    linarith

end IGBlueprint.Lib.N10_7
