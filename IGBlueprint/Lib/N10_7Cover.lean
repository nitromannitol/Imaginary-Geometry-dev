import IGBlueprint.Lib.N10_7Near
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N14_1Between

/-!
# The first walk covers the ray near a free end

When the wall value at the bottom is at most zero the first step of the first walk samples no
stage: it runs along the physical ray up to a mark of the wall. If no mark of the wall lies
below distance one, the first walk covers the unit part of the ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- A real point of a chart image is reached between the images of two real points. -/
theorem mem_image_segment_of_real {f : SphereMap} (hf : ContinuousOn f (closure half))
    {x b t : ℝ} (g : ℝ → ℝ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, f (realPt (u * x)) = realPt (g u))
    (h0 : g 0 = 0) (h1 : g 1 = b) (ht : t ∈ uIcc 0 b) :
    realPt t ∈ f '' (linePiece 0 x).trace := by
  have hreal : ∀ u : ℝ, realPt u ∈ closure half := fun u =>
    N7_4.linePiece_trace_sub_closure_half u u (by
      rw [N7_4.linePiece_trace]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hcomp : ContinuousOn (fun u : ℝ => f (realPt (u * x))) (Icc 0 1) :=
    hf.comp (hrc.comp (continuous_id.mul continuous_const)).continuousOn fun u _ => hreal _
  have hemb : Topology.IsEmbedding realPt :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
  have hgc : ContinuousOn g (Icc 0 1) :=
    hemb.isInducing.continuousOn_iff.2 (hcomp.congr fun u hu => (hg u hu).symm)
  have hmem : t ∈ g '' uIcc 0 1 := by
    have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := g)
      (by rwa [uIcc_of_le zero_le_one])
    rw [h0, h1] at this
    exact this ht
  obtain ⟨u, hu, rfl⟩ := hmem
  rw [uIcc_of_le zero_le_one] at hu
  refine ⟨realPt (u * x), ?_, hg u hu⟩
  rw [N7_4.linePiece_trace]
  exact ⟨u, hu, by simp⟩

/-- The first walk covers the unit part of the ray at a free end with wall value at most
zero. -/
theorem first_trace_covers_ray {r : SideRun} {h : HField} (hk : ordinary r.k)
    (hM : Middle r.M) (hf : WalkFacts r h) (hv : (r.u.inSide r.disk).valid)
    (hb : r.u.bottom ≤ 0) (hfree : ∀ i, 1 ≤ r.u.pos i)
    {t : ℝ} (ht : 0 ≤ r.s.sign * t) (ht1 : |t| < 1) :
    realPt t ∈ (r.all h).1.trace := by
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  have harc : (r.up h).arc.trace ⊆ closure half := hf.up_good.2.1.2.2
  have hall : (r.all h).1.trace = r.disk.chart '' (r.up h).arc.trace := by
    show ((r.up h).arc.map r.disk.chart).trace = _
    exact curve_trace_map isClosed_closure.isCompact hc harc
  rw [hall]
  obtain ⟨_, hofc, hside, hbase, _, _, hentry, _⟩ :=
    N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
      (disjoint_middle_physicalRay hM r.s)
  have hside' : r.disk.side = r.s := hside
  have himage : r.disk.chart '' r.s.physicalRay = r.s.physicalRay := by
    have e : r.disk.chart '' r.disk.side.physicalRay = r.s.physicalRay := hbase
    rwa [hside'] at e
  have hinj : InjOn r.disk.chart (closure half) := hofc.2.2.2.2.1.2
  have hentry' : r.disk.chart (pt 0) = pt 0 := hentry
  -- the first step
  have hw : ((r.up h).cursor 0).w = passWord r.k r.s (r.u.inSide r.disk) := rfl
  have hnd : ((r.up h).cursor 0).done = false := rfl
  have hnr : ¬ ((r.up h).cursor 0).w.ready := by
    rw [hw, N7_4.passWord_ready_iff hk hv]
    exact not_lt.2 hb
  have hlen : 0 < (r.up h).length := by
    have hmem : ((r.up h).cursor (r.up h).length).done = true :=
      Nat.sInf_mem (s := {n | ((r.up h).cursor n).done = true}) hf.up_good.1
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, hnd] at hmem
    exact Bool.false_ne_true hmem
  have hpast1 : ((r.up h).cursor 1).past.trace ⊆ (r.up h).arc.trace := by
    rw [arc_trace _ hf.up_geom hf.up_gen,
      past_trace _ hf.up_geom hf.up_gen 1 (fun n hn => by
        have : n = 0 := by omega
        subst this; exact hnd)]
    refine insert_subset_insert (iUnion₂_subset fun n hn => ?_)
    have : n = 0 := by
      have := mem_Iio.1 hn
      omega
    subst this
    exact subset_biUnion_of_mem (u := fun m => (segment (r.up h) m).trace) (mem_Iio.2 hlen)
  have hstep : (r.up h).cursor 1 = ((r.up h).cursor 0).connect r.k r.s := by
    have e : (r.up h).cursor 1 = ((r.up h).cursor 0).step r.k r.s := rfl
    rw [e]
    unfold Cursor.step
    rw [if_neg (by rw [hnd]; decide), if_neg hnr]
  have hjoin : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 →
      ((r.up h).cursor 1).past = (Curve.const (pt 0)).join (X.map id) →
      r.disk.chart '' X.trace ⊆ r.disk.chart '' (r.up h).arc.trace := by
    intro X hX h0 hp
    refine image_mono (Subset.trans ?_ hpast1)
    have hm : (Curve.const (pt 0)).finish = (X.map id).start := by
      rw [N7_4.curve_finish_const, curve_start_map isClosed_closure.isCompact continuousOn_id hX, h0]
      rfl
    rw [hp, N42_1JoinGeometry.trace_join hm,
      curve_trace_map isClosed_closure.isCompact continuousOn_id hX, image_id]
    exact subset_union_right
  -- the point is zero or on the ray
  have hzero : realPt t = pt 0 ∨ t ≠ 0 := by
    by_cases h0 : t = 0
    · exact Or.inl (by rw [h0]; rfl)
    · exact Or.inr h0
  have hpos : t ≠ 0 → 0 < r.s.sign * t := fun h0 =>
    lt_of_le_of_ne ht fun e => h0 (by
      rcases mul_eq_zero.1 e.symm with hs | hs
      · exact absurd hs (by cases r.s <;> norm_num [Side.sign])
      · exact hs)
  unfold Cursor.connect at hstep
  dsimp only at hstep
  split at hstep
  · -- no mark on the side: the walk runs along the whole ray
    have hsub := hjoin (alongRay r.s) (alongRay_trace_subset _) (alongRay_start _)
      (by rw [hstep]; rfl)
    rcases hzero with h0 | h0
    · rw [h0]
      refine hsub ⟨pt 0, ?_, hentry⟩
      rw [N7_4.trace_eq_ends_union_openTrace, alongRay_start]
      exact Or.inl (Or.inl rfl)
    · refine hsub (image_mono (s := r.s.physicalRay) ?_ ?_)
      · rw [N7_4.trace_eq_ends_union_openTrace, N14_1.alongRay_openTrace]
        exact subset_union_right
      · rw [himage]
        exact mem_image_of_mem _ (hpos h0)
  · next hne =>
    set E := ((r.up h).cursor 0).w.sites r.s ∩ r.s.ray with hE
    have hfin : (abs '' E).Finite := by
      refine Set.Finite.image _ (Set.Finite.subset
        (((((r.up h).cursor 0).w.atSide r.s).map Prod.fst).toFinset.finite_toSet) ?_)
      rintro y ⟨⟨b, hy⟩, -⟩
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨(y, b), hy, rfl⟩)
    obtain ⟨y, hyE, hy⟩ := ((nonempty_iff_ne_empty.2 hne).image abs).csInf_mem hfin
    have hsq : r.s.sign * r.s.sign = 1 := by cases r.s <;> norm_num [Side.sign]
    have hxy : r.s.sign * sInf (abs '' E) = y := by
      have hy0 : 0 < r.s.sign * y := hyE.2
      have habs : |y| = r.s.sign * y := by
        have e : |r.s.sign * y| = |y| := by
          rw [abs_mul]
          have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
          rw [this, one_mul]
        rw [← e, abs_of_pos hy0]
      rw [← hy, habs, ← mul_assoc, hsq, one_mul]
    -- the mark `y` is a mark of the wall
    obtain ⟨m, hm, hym⟩ : ∃ m ∈ r.u.steps,
        y = r.s.sign * |r.disk.realInv (r.s.sign * m.1)| := by
      obtain ⟨⟨b, hmem⟩, hray⟩ := hyE
      have hw' : ((r.up h).cursor 0).w.atSide r.s =
          (0, -2 + r.u.bottom) :: ((r.u.inSide r.disk).change fun x => -2 + x).steps.map
            (fun x => (r.s.sign * x.1, x.2)) := by
        rw [hw]
        unfold passWord Word.atSide Wall.marks
        cases r.s <;> rfl
      rw [hw'] at hmem
      rcases List.mem_cons.1 hmem with h0 | h0
      · have : y = 0 := congrArg Prod.fst h0
        subst this
        exact absurd (show (0 : ℝ) < r.s.sign * 0 from hray) (by simp)
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 h0
        unfold Wall.change at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        unfold Wall.inSide at hq
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
        refine ⟨m, hm, ?_⟩
        rw [hside'] at hpe
        exact (congrArg Prod.fst hpe).symm
    have hm1 : 1 ≤ m.1 := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      have := hfree i
      unfold Wall.pos at this
      rwa [hi] at this
    -- the chart sends `y` to that mark
    have htarget : realPt (r.s.sign * m.1) ∈ r.s.physicalRay := by
      refine mem_image_of_mem _ (show 0 < r.s.sign * (r.s.sign * m.1) from ?_)
      rw [← mul_assoc, hsq, one_mul]
      exact lt_of_lt_of_le one_pos hm1
    have hrc : ∀ z ∈ r.s.physicalRay, z ∈ closure half := by
      rintro _ ⟨a, -, rfl⟩
      exact N7_4.linePiece_trace_sub_closure_half a a (by
        rw [N7_4.linePiece_trace]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
    obtain ⟨_, ⟨a, ha, rfl⟩, haim⟩ : realPt (r.s.sign * m.1) ∈
        r.disk.chart '' r.s.physicalRay := by
      rw [himage]; exact htarget
    have hinv : r.disk.realInv (r.s.sign * m.1) = a := by
      have hex : ∃ z, z ∈ closure half ∧ r.disk.chart z = realPt (r.s.sign * m.1) :=
        ⟨realPt a, hrc _ (mem_image_of_mem _ ha), haim⟩
      have hspec := Classical.epsilon_spec hex
      have e : InverseOn r.disk.chart (closure half) (realPt (r.s.sign * m.1)) = realPt a :=
        hinj hspec.1 (hrc _ (mem_image_of_mem _ ha)) (hspec.2.trans haim.symm)
      unfold Pocket.realInv
      rw [e]
      simp [realPt, value]
    have hya : y = a := by
      have ha0 : 0 < r.s.sign * a := ha
      have habs : |a| = r.s.sign * a := by
        have e : |r.s.sign * a| = |a| := by
          rw [abs_mul]
          have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
          rw [this, one_mul]
        rw [← e, abs_of_pos ha0]
      rw [hym, hinv, habs, ← mul_assoc, hsq, one_mul]
    have hy0 : 0 < r.s.sign * y := hyE.2
    have hyim : r.disk.chart (realPt y) = realPt (r.s.sign * m.1) := by rw [hya]; exact haim
    -- the image of the segment up to `y`
    have hsub := hjoin (linePiece 0 y) (N7_4.linePiece_trace_sub_closure_half _ _)
      (by rw [N7_4.linePiece_start]; rfl) (by rw [hstep, hxy]; rfl)
    refine hsub ?_
    have hval : ∀ u ∈ Icc (0 : ℝ) 1, r.disk.chart (realPt (u * y)) =
        realPt ((value (r.disk.chart (realPt (u * y)))).re) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, zero_mul, show realPt 0 = pt 0 from rfl, hentry']
        rfl
      · have : r.disk.chart (realPt (u * y)) ∈ r.s.physicalRay := by
          rw [← himage]
          refine mem_image_of_mem _ (mem_image_of_mem _ (show 0 < r.s.sign * (u * y) from ?_))
          rw [mul_left_comm]
          exact mul_pos h0 hy0
        obtain ⟨v, -, hv⟩ := this
        rw [← hv]
        simp [realPt, value]
    refine mem_image_segment_of_real hc (fun u => (value (r.disk.chart (realPt (u * y)))).re)
      (b := r.s.sign * m.1) hval ?_ ?_ ?_
    · show (value (r.disk.chart (realPt (0 * y)))).re = 0
      rw [zero_mul, show realPt 0 = pt 0 from rfl, hentry']
      rfl
    · show (value (r.disk.chart (realPt (1 * y)))).re = _
      rw [one_mul, hyim]
      simp [realPt, value]
    · have habs : |t| = r.s.sign * t := by
        have e : |r.s.sign * t| = |t| := by
          rw [abs_mul]
          have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
          rw [this, one_mul]
        rw [← e, abs_of_nonneg ht]
      have h1 : r.s.sign * t ≤ m.1 := by
        rw [← habs]; exact ht1.le.trans hm1
      have hs : r.s = .left ∨ r.s = .right := by cases r.s <;> simp
      rcases hs with hs | hs <;> rw [hs] at h1 ht ⊢ <;>
        simp only [Side.sign, Side.select] at h1 ht ⊢ <;>
        rw [mem_uIcc]
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

theorem closure_physicalRay_sub (s : Side) :
    closure s.physicalRay ⊆ insert pole (realPt '' {t : ℝ | 0 ≤ s.sign * t}) := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact Or.inr ⟨t, (show 0 < s.sign * t from ht).le, rfl⟩
  · refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
    have e : (fun z : ℂ => (z : Sph)) ⁻¹' insert pole (realPt '' {t : ℝ | 0 ≤ s.sign * t}) =
        Complex.ofReal '' {t : ℝ | 0 ≤ s.sign * t} := by
      ext z
      simp only [mem_preimage, mem_insert_iff, mem_image, realPt, pole]
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · exact absurd h (OnePoint.coe_ne_infty _)
        · exact ⟨t, ht, OnePoint.coe_injective h⟩
      · rintro ⟨t, ht, h⟩
        exact Or.inr ⟨t, ht, congrArg _ h⟩
    change IsClosed ((fun z : ℂ => (z : Sph)) ⁻¹' insert pole (realPt '' {t : ℝ | 0 ≤ s.sign * t}))
    rw [e]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
      (isClosed_le continuous_const (continuous_const.mul continuous_id))

/-- At a free bottom end with wall value at most zero, a first walk whose stochastic pieces
stay away is the ray there. -/
theorem first_near_eq_of_calm {r : SideRun} {h : HField} (hk : ordinary r.k)
    (hM : Middle r.M) (hf : WalkFacts r h) (hv : (r.u.inSide r.disk).valid)
    (hb : r.u.bottom ≤ 0) (hfree : ∀ i, 1 ≤ r.u.pos i) {d : ℝ} (hd : 0 ≤ d)
    (hcalm : ∀ m, r.stochastic h (false, m) →
      Disjoint (r.piece h (false, m)).trace (End.bottom.near d)) :
    (r.all h).1.trace ∩ End.bottom.near d = closure r.s.physicalRay ∩ End.bottom.near d := by
  refine Subset.antisymm (fun z hz => ⟨first_trace_of_calm hM hf _ hcalm hz, hz.2⟩) ?_
  rintro z ⟨hz, hzd⟩
  refine ⟨?_, hzd⟩
  have hlow : low (-d) z := hzd
  rcases hlow with h0 | ⟨hp, hl⟩
  · rw [h0]
    exact first_trace_covers_ray hk hM hf hv hb hfree (t := 0) (by simp) (by simp)
  · rcases closure_physicalRay_sub r.s hz with h1 | ⟨t, ht, rfl⟩
    · exact absurd h1 hp
    refine first_trace_covers_ray hk hM hf hv hb hfree ht ?_
    have hl' : Real.log |t| < -d := by
      simpa [level, value, realPt] using hl
    rcases eq_or_ne t 0 with h0 | h0
    · simp [h0]
    exact (Real.log_neg_iff (abs_pos.2 h0)).1 (lt_of_lt_of_le hl' (by linarith))

end IGBlueprint.Lib.N10_7
