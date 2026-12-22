import IGBlueprint.Lib.N10_7Later
import IGBlueprint.Lib.N10_7Cover

/-!
# The first walk covers the ray near a calm top end

If no stochastic piece of the first walk meets a neighbourhood of the top end and no later piece
starts in it, then the walk finishes by running along the whole ray. Its trace there is the
closed physical ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- The pole lies in every neighbourhood of the top end. -/
theorem pole_mem_near_top (d : ℝ) : pole ∈ End.top.near d := by
  have h : End.top.turn pole = pt 0 := by
    simp only [End.turn, reduceCtorEq, if_false, exchange, Function.comp_apply]
    simp [invert, pole, dilation, atInfinity, pt]
  show low (-d) (End.top.turn pole)
  rw [h]
  exact Or.inl rfl

/-- A real point outside the neighbourhood of the top end has modulus at most `exp d`. -/
theorem abs_le_of_not_near_top {d a : ℝ} (ha : realPt a ∉ End.top.near d) :
    |a| ≤ Real.exp d := by
  by_cases h0 : a = 0
  · rw [h0, abs_zero]; exact (Real.exp_pos d).le
  by_contra hcon
  have hlt : Real.exp d < |a| := not_le.1 hcon
  have hz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have hturn : End.top.turn (realPt a) = pt (-(a : ℂ)⁻¹) := by
    simp only [End.turn, reduceCtorEq, if_false, exchange, Function.comp_apply]
    have e : invert (realPt a) = pt (a : ℂ)⁻¹ := by
      show (if (a : ℂ) = 0 then pole else pt (a : ℂ)⁻¹) = _
      rw [if_neg hz]
    rw [e]
    show pt (((-1 : ℝ) : ℂ) * (a : ℂ)⁻¹) = _
    push_cast
    rw [neg_one_mul]
  refine ha (show low (-d) (End.top.turn (realPt a)) from ?_)
  rw [hturn]
  refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
  show Real.log ‖value (pt (-(a : ℂ)⁻¹))‖ < -d
  have hv : value (pt (-(a : ℂ)⁻¹)) = -(a : ℂ)⁻¹ := rfl
  rw [hv, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.log_inv, neg_lt_neg_iff]
  have := Real.log_lt_log (Real.exp_pos d) hlt
  rwa [Real.log_exp] at this

/-- A point of the line between the images of the ends of a segment is in the image. -/
theorem mem_image_segment_of_ends {f : SphereMap} (hf : ContinuousOn f (closure half))
    {x c b t : ℝ} (g : ℝ → ℝ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, f (realPt (u * x)) = realPt (g u))
    (h0 : g 0 = c) (h1 : g 1 = b) (ht : t ∈ uIcc c b) :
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

/-- A first walk whose later pieces start away from the top end and whose stochastic pieces stay
away from it covers the closed physical ray near that end. -/
theorem first_trace_covers_top {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) {d : ℝ}
    (hquiet : ∀ n, r.used h (false, n) → 0 < n →
      (r.piece h (false, n)).start ∉ End.top.near d)
    (hcalm : ∀ m, r.stochastic h (false, m) →
      Disjoint (r.piece h (false, m)).trace (End.top.near d)) :
    closure r.s.physicalRay ∩ End.top.near d ⊆ (r.all h).1.trace := by
  have hn : NiceMap r.disk.chart := niceMap_incident hM r.s
  have harc : (r.up h).arc.trace ⊆ closure half := hf.up_good.2.1.2.2
  have hall : (r.all h).1.trace = r.disk.chart '' (r.up h).arc.trace := by
    show ((r.up h).arc.map r.disk.chart).trace = _
    exact curve_trace_map isClosed_closure.isCompact hn.cont harc
  have hsq : r.s.sign * r.s.sign = 1 := by cases r.s <;> norm_num [Side.sign]
  have habs : ∀ y : ℝ, 0 < r.s.sign * y → |y| = r.s.sign * y := fun y hy => by
    have e : |r.s.sign * y| = |y| := by
      rw [abs_mul]
      have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
      rw [this, one_mul]
    rw [← e, abs_of_pos hy]
  -- the last step
  have h0 : ((r.up h).cursor 0).done = false := rfl
  have hdoneL : ((r.up h).cursor (r.up h).length).done = true :=
    Nat.sInf_mem (s := {n | ((r.up h).cursor n).done = true}) hf.up_good.1
  have hlen : 0 < (r.up h).length := by
    refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, h0] at hdoneL
    exact Bool.false_ne_true hdoneL
  obtain ⟨m, hm⟩ : ∃ m, (r.up h).length = m + 1 := ⟨(r.up h).length - 1, by omega⟩
  have hmL : m < (r.up h).length := by omega
  have hnd := running_of_lt_length (r.up h) hmL
  rw [hm] at hdoneL
  have hg := hf.up_geom m
  have hg1 := hf.up_geom (m + 1)
  have hsegsub : (segment (r.up h) m).trace ⊆ closure half :=
    (segment_trace_subset (r.up h) hf.up_geom hf.up_gen hmL).trans harc
  have hpiece : (r.piece h (false, m)).trace = r.disk.chart '' (segment (r.up h) m).trace := by
    show ((segment (r.up h) m).map r.disk.chart).trace = _
    exact curve_trace_map isClosed_closure.isCompact hn.cont hsegsub
  -- the pole is visited in the last step
  have hfinpole : ((r.up h).cursor (m + 1)).past.finish = pole := by
    have := hg1.finish_eq
    rwa [if_pos hdoneL] at this
  have hpoleseg : pole ∈ (segment (r.up h) m).trace := by
    have hmem : pole ∈ ((r.up h).cursor (m + 1)).past.trace := by
      rw [← hfinpole, N7_4.trace_eq_ends_union_openTrace]
      exact Or.inl (Or.inr rfl)
    rw [(past_step (r.up h) hg hg1 hnd (hf.up_gen m hnd)).2] at hmem
    exact hmem.resolve_left (hg.pole_not_mem hnd)
  have hnr : ¬ ((r.up h).cursor m).w.ready := by
    intro hr
    have hst : r.stochastic h (false, m) := ⟨hmL, hr⟩
    refine (disjoint_left.1 (hcalm m hst)) ?_ (pole_mem_near_top d)
    rw [hpiece]
    exact ⟨pole, hpoleseg, hn.pole_eq⟩
  have hstep : (r.up h).cursor (m + 1) = ((r.up h).cursor m).connect r.k r.s := by
    have e : (r.up h).cursor (m + 1) = ((r.up h).cursor m).step r.k r.s := by
      show (r.up h).cursor (m + 1) = ((r.up h).cursor m).step (r.up h).k (r.up h).side
      unfold Pass.cursor
      rw [Function.iterate_succ_apply']
    rw [e]
    unfold Cursor.step
    rw [if_neg (by rw [hnd]; decide), if_neg hnr]
  have hpast : ((r.up h).cursor (m + 1)).past =
      ((r.up h).cursor m).past.join ((alongRay r.s).map ((r.up h).cursor m).chart) := by
    unfold Cursor.connect Cursor.complete at hstep
    dsimp only at hstep
    split at hstep
    · rw [hstep]
    · rw [hstep] at hdoneL
      exact absurd hdoneL Bool.false_ne_true
  -- the chart of the last step followed by the disk chart
  obtain ⟨_, _, _, hcont, hmaps, _, _, _, hpole, _, _, _, hray, _⟩ := hg.chart_spec hnd
  set c := ((r.up h).cursor m).chart with hc
  set f : SphereMap := r.disk.chart ∘ c with hfdef
  have hfc : ContinuousOn f (closure half) := hn.cont.comp hcont hmaps
  have hfpole : f pole = pole := by
    show r.disk.chart (c pole) = pole
    rw [hpole, hn.pole_eq]
  have himage : r.disk.chart '' r.s.physicalRay = r.s.physicalRay := by
    obtain ⟨_, _, hside, hbase, _⟩ :=
      N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
        (disjoint_middle_physicalRay hM r.s)
    have hside' : r.disk.side = r.s := hside
    have e : r.disk.chart '' r.disk.side.physicalRay = r.s.physicalRay := hbase
    rwa [hside'] at e
  have hf0 : f (pt 0) ≠ pole := by
    have h1 : c (pt 0) ≠ pole := hg.finite_on_cl hnd 0 (by simp)
    have h2 : c (pt 0) ∈ closure half := hmaps (mem_closure_half_pt (z := 0) (by simp))
    have h3 : c (pt 0) = pt (value (c (pt 0))) := (N4_5.pt_value' h1).symm
    show r.disk.chart (c (pt 0)) ≠ pole
    rw [h3]
    exact hn.finite _ (im_nonneg_of_mem_closure_half (h3 ▸ h2))
  have hreal : ∀ u : ℝ, realPt u ∈ closure half := fun u =>
    mem_closure_half_pt (by simp)
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hfray : ∀ x : ℝ, 0 < r.s.sign * x →
      f (realPt x) = realPt (value (f (realPt x))).re ∧
        0 < r.s.sign * (value (f (realPt x))).re := by
    intro x hx
    have : f (realPt x) ∈ r.s.physicalRay := by
      rw [← himage]
      exact ⟨_, hray x hx, rfl⟩
    obtain ⟨a, ha, e⟩ := this
    have hv : (value (f (realPt x))).re = a := by
      rw [← e]
      show (((a : ℂ)).re) = a
      simp
    rw [hv]
    exact ⟨e.symm, ha⟩
  -- the value at the root is real
  have him : (value (f (pt 0))).im = 0 := by
    have hfin : f (pt 0) ≠ pole := hf0
    have h1 : Tendsto (fun u : ℝ => f (realPt (u * r.s.sign))) (𝓝[>] 0) (𝓝 (f (pt 0))) := by
      have h2 : ContinuousOn (fun u : ℝ => f (realPt (u * r.s.sign))) univ :=
        hfc.comp (hrc.comp (continuous_id.mul continuous_const)).continuousOn
          fun u _ => hreal _
      have h3 := ((continuousOn_univ.1 h2).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have e : realPt (0 * r.s.sign) = pt 0 := by simp [realPt, pt]
      rwa [e] at h3
    have h4 := (Complex.continuous_im.tendsto _).comp
      ((N4_5.continuousAt_value hfin).tendsto.comp h1)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hx : 0 < r.s.sign * (u * r.s.sign) := by
      rw [mul_left_comm, hsq, mul_one]; exact hu
    have := (hfray _ hx).1
    show (0 : ℝ) = (value (f (realPt (u * r.s.sign)))).im
    rw [this]
    show (0 : ℝ) = (((value (f (realPt (u * r.s.sign)))).re : ℂ)).im
    simp
  set z0 := (value (f (pt 0))).re with hz0
  have hroot : f (pt 0) = realPt z0 := by
    have h1 : f (pt 0) = pt (value (f (pt 0))) := (N4_5.pt_value' hf0).symm
    have h2 : value (f (pt 0)) = (z0 : ℂ) := Complex.ext (by simp [hz0]) (by simpa using him)
    rw [h1, h2]
    rfl
  have hroot_far : realPt z0 ∉ End.top.near d := by
    rw [← hroot]
    by_cases hm0 : m = 0
    · have hpast0 : c (pt 0) = pt 0 := by
        rw [hc, hm0]
        rfl
      show r.disk.chart (c (pt 0)) ∉ End.top.near d
      rw [hpast0, (disk_chart_ray hM).1]
      have : End.top.turn (pt 0) = pole := by
        simp only [End.turn, reduceCtorEq, if_false, exchange, Function.comp_apply]
        simp [invert, pole, dilation, atInfinity, pt]
      intro hmem
      have hmem' : low (-d) (End.top.turn (pt 0)) := hmem
      rw [this] at hmem'
      rcases hmem' with e | ⟨e, -⟩
      · exact OnePoint.infty_ne_coe _ e
      · exact e rfl
    · have hu : r.used h (false, m) := hmL
      have hstart : (r.piece h (false, m)).start = f (pt 0) := by
        have hs : (segment (r.up h) m).start = c (pt 0) := by
          have hfin : ((r.up h).cursor m).past.finish = c (pt 0) := by
            have := hg.finish_eq
            rwa [if_neg (by rw [hnd]; decide)] at this
          have hj := (past_step (r.up h) hg hg1 hnd (hf.up_gen m hnd)).1
          have hsegd : segment (r.up h) m = (alongRay r.s).map c := by
            unfold segment
            rw [hpast]
            refine after_join_simple ?_ hg.piece.simple (hpast ▸ hg1.piece.simple)
            rw [hfin, curve_start_map isClosed_closure.isCompact hcont
              (alongRay_trace_subset _), alongRay_start]
          rw [hsegd, curve_start_map isClosed_closure.isCompact hcont
            (alongRay_trace_subset _), alongRay_start]
        show ((segment (r.up h) m).map r.disk.chart).start = f (pt 0)
        rw [curve_start_map isClosed_closure.isCompact hn.cont hsegsub, hs]
        rfl
      rw [← hstart]
      exact hquiet m hu (Nat.pos_of_ne_zero hm0)
  have hz0le : |z0| ≤ Real.exp d := abs_le_of_not_near_top hroot_far
  -- the connector is part of the arc
  have hconn : f '' (alongRay r.s).trace ⊆ (r.all h).1.trace := by
    rw [hall]
    have h1 : c '' (alongRay r.s).trace ⊆ (r.up h).arc.trace := by
      have h2 : ((r.up h).cursor (m + 1)).past.trace = (r.up h).arc.trace := by
        unfold Pass.arc
        rw [hm]
      rw [← h2, hpast]
      have hfin : ((r.up h).cursor m).past.finish = ((alongRay r.s).map c).start := by
        rw [curve_start_map isClosed_closure.isCompact hcont (alongRay_trace_subset _),
          alongRay_start]
        have := hg.finish_eq
        rwa [if_neg (by rw [hnd]; decide)] at this
      rw [N42_1JoinGeometry.trace_join hfin,
        curve_trace_map isClosed_closure.isCompact hcont (alongRay_trace_subset _)]
      exact subset_union_right
    rw [hfdef, image_comp]
    exact image_mono h1
  -- covering
  rintro p ⟨hp, hnear⟩
  by_cases hpp : p = pole
  · refine hconn ⟨pole, ?_, by rw [hfpole, hpp]⟩
    rw [N7_4.trace_eq_ends_union_openTrace]
    exact Or.inl (Or.inr (N14_1.alongRay_finish r.s).symm)
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, p = realPt t := by
    have hcl : IsClosed (insert pole (range realPt)) := by
      have e : insert pole (range realPt) = range (OnePoint.map (Complex.ofReal)) := by
        ext q
        constructor
        · rintro (rfl | ⟨a, rfl⟩)
          · exact ⟨OnePoint.infty, rfl⟩
          · exact ⟨(a : OnePoint ℝ), rfl⟩
        · rintro ⟨a, rfl⟩
          induction a using OnePoint.rec with
          | infty => exact Or.inl rfl
          | coe a => exact Or.inr ⟨a, rfl⟩
      rw [e]
      refine (isCompact_range (OnePoint.continuous_map Complex.continuous_ofReal ?_)).isClosed
      rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
      exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
    have hsub : closure r.s.physicalRay ⊆ insert pole (range realPt) :=
      closure_minimal (by
        rintro _ ⟨a, -, rfl⟩
        exact Or.inr ⟨a, rfl⟩) hcl
    rcases hsub hp with e | ⟨a, e⟩
    · exact absurd e hpp
    · exact ⟨a, e.symm⟩
  have hsign : 0 ≤ r.s.sign * t := by
    have hcl : IsClosed {q : Sph | q = pole ∨ 0 ≤ r.s.sign * (value q).re} := by
      rw [← isOpen_compl_iff]
      have e : {q : Sph | q = pole ∨ 0 ≤ r.s.sign * (value q).re}ᶜ =
          ((↑) : ℂ → Sph) '' {z : ℂ | r.s.sign * z.re < 0} := by
        ext q
        induction q using OnePoint.rec with
        | infty => simp [pole]
        | coe z =>
          have hv : value (z : Sph) = z := rfl
          simp [pole, hv, OnePoint.coe_ne_infty]
      rw [e]
      exact OnePoint.isOpenMap_coe _
        (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
    have hsub : closure r.s.physicalRay ⊆ {q : Sph | q = pole ∨ 0 ≤ r.s.sign * (value q).re} :=
      closure_minimal (by
        rintro _ ⟨a, ha, rfl⟩
        refine Or.inr ?_
        show 0 ≤ r.s.sign * ((a : ℂ)).re
        rw [Complex.ofReal_re]
        exact le_of_lt ha) hcl
    rcases hsub hp with e | e
    · exact absurd e hpp
    · have hv : value (realPt t) = (t : ℂ) := rfl
      rwa [hv, Complex.ofReal_re] at e
  have hfar : Real.exp d < r.s.sign * t := by
    by_contra hcon
    have hle : r.s.sign * t ≤ Real.exp d := not_lt.1 hcon
    have habst : |t| = r.s.sign * t := by
      have e : |r.s.sign * t| = |t| := by
        rw [abs_mul]
        have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
        rw [this, one_mul]
      rw [← e, abs_of_nonneg hsign]
    have hnear' : low (-d) (End.top.turn (realPt t)) := hnear
    have ht0 : t ≠ 0 := by
      intro e
      have h1 : End.top.turn (pt 0) = pole := by
        simp only [End.turn, reduceCtorEq, if_false, exchange, Function.comp_apply]
        simp [invert, pole, dilation, atInfinity, pt]
      have e2 : realPt t = pt 0 := by rw [e]; rfl
      rw [e2, h1] at hnear'
      rcases hnear' with e3 | ⟨e3, -⟩
      · exact OnePoint.infty_ne_coe _ e3
      · exact e3 rfl
    have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
    have hturn : End.top.turn (realPt t) = pt (-(t : ℂ)⁻¹) := by
      simp only [End.turn, reduceCtorEq, if_false, exchange, Function.comp_apply]
      have e : invert (realPt t) = pt (t : ℂ)⁻¹ := by
        show (if (t : ℂ) = 0 then pole else pt (t : ℂ)⁻¹) = _
        rw [if_neg hz]
      rw [e]
      show pt (((-1 : ℝ) : ℂ) * (t : ℂ)⁻¹) = _
      push_cast
      rw [neg_one_mul]
    rw [hturn] at hnear'
    rcases hnear' with e3 | ⟨-, e3⟩
    · exact neg_ne_zero.2 (inv_ne_zero hz) (OnePoint.coe_injective e3)
    · have e4 : Real.log ‖value (pt (-(t : ℂ)⁻¹))‖ < -d := e3
      have hv : value (pt (-(t : ℂ)⁻¹)) = -(t : ℂ)⁻¹ := rfl
      rw [hv, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.log_inv,
        neg_lt_neg_iff, habst] at e4
      have := Real.log_le_log (by rw [← habst]; exact abs_pos.2 ht0) hle
      rw [Real.log_exp] at this
      exact absurd e4 (not_lt.2 this)
  -- a far point of the ray
  have htend : Tendsto (fun n : ℕ => f (realPt (r.s.sign * n))) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun n : ℕ => realPt (r.s.sign * n)) atTop (𝓝 pole) := by
      have h2 : Tendsto (fun n : ℕ => ((r.s.sign * n : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_natCast_atTop_atTop.congr fun n => ?_
        have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, this, one_mul, Nat.abs_cast]
      have h3 : Tendsto ((↑) : ℂ → Sph) (cocompact ℂ) (𝓝 pole) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact h3.comp h2
    have h4 : Tendsto (fun n : ℕ => realPt (r.s.sign * n)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n => hreal _⟩
    have h5 : pole ∈ closure half := by
      exact isClosed_closure.mem_of_tendsto h1 (.of_forall fun n => hreal _)
    have h6 := (hfc pole h5).tendsto.comp h4
    rwa [hfpole] at h6
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, 0 < n ∧
      r.s.sign * t < r.s.sign * (value (f (realPt (r.s.sign * n)))).re := by
    have hopen : IsOpen (((↑) : ℂ → Sph) '' Metric.closedBall 0 (r.s.sign * t))ᶜ := by
      exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hmem : pole ∈ (((↑) : ℂ → Sph) '' Metric.closedBall 0 (r.s.sign * t))ᶜ := by
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty z e
    obtain ⟨n, hn1, hn2⟩ := ((htend.eventually (hopen.mem_nhds hmem)).and
      (eventually_gt_atTop 0)).exists
    have hx : 0 < r.s.sign * (r.s.sign * n) := by
      rw [← mul_assoc, hsq, one_mul]; exact_mod_cast hn2
    obtain ⟨e, hpos⟩ := hfray _ hx
    refine ⟨n, hn2, ?_⟩
    by_contra hcon
    refine hn1 ⟨((value (f (realPt (r.s.sign * n)))).re : ℂ), ?_, e.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      habs _ hpos]
    exact not_lt.1 hcon
  set x : ℝ := r.s.sign * n with hx
  set g : ℝ → ℝ := fun u => (value (f (realPt (u * x)))).re with hgdef
  have hg01 : ∀ u ∈ Icc (0 : ℝ) 1, f (realPt (u * x)) = realPt (g u) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with e | e
    · have e1 : realPt (u * x) = pt 0 := by rw [← e, zero_mul]; rfl
      have e2 : g u = z0 := by rw [hgdef]; simp only [e1]; rfl
      rw [e1, e2, hroot]
    · refine (hfray _ ?_).1
      have : r.s.sign * (u * x) = u * n := by
        rw [hx]
        linear_combination (u * (n : ℝ)) * hsq
      rw [this]
      exact mul_pos e (by exact_mod_cast hn1)
  have hg0 : g 0 = z0 := by
    have e1 : realPt (0 * x) = pt 0 := by rw [zero_mul]; rfl
    rw [hgdef]; simp only [e1]; rfl
  have hg1' : g 1 = (value (f (realPt x))).re := by rw [hgdef]; simp only [one_mul]
  have htmem : t ∈ uIcc z0 (g 1) := by
    have hz : r.s.sign * z0 ≤ Real.exp d := by
      refine le_trans ?_ hz0le
      have : |r.s.sign * z0| = |z0| := by
        rw [abs_mul]
        have : |r.s.sign| = 1 := by cases r.s <;> norm_num [Side.sign]
        rw [this, one_mul]
      rw [← this]
      exact le_abs_self _
    rw [hg1', mem_uIcc]
    have h1 : r.s.sign * z0 ≤ r.s.sign * t := le_trans hz hfar.le
    have h2 : r.s.sign * t ≤ r.s.sign * (value (f (realPt x))).re := hn2.le
    rcases hs : r.s with _ | _
    · rw [hs] at h1 h2
      simp only [Side.sign] at h1 h2
      exact Or.inr ⟨by linarith, by linarith⟩
    · rw [hs] at h1 h2
      simp only [Side.sign] at h1 h2
      exact Or.inl ⟨by linarith, by linarith⟩
  have hseg := mem_image_segment_of_ends hfc g hg01 hg0 rfl htmem
  refine hconn (image_mono ?_ hseg)
  have hsx : 0 < r.s.sign * x := by
    rw [hx, ← mul_assoc, hsq, one_mul]; exact_mod_cast hn1
  intro q hq
  rw [N7_4.linePiece_trace] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  have e0 : realPt (0 + u * (x - 0)) = realPt (u * x) := by rw [zero_add, sub_zero]
  show realPt (0 + u * (x - 0)) ∈ (alongRay r.s).trace
  rw [e0, N7_4.trace_eq_ends_union_openTrace, N14_1.alongRay_openTrace]
  rcases eq_or_lt_of_le hu.1 with e | e
  · refine Or.inl (Or.inl ?_)
    rw [← e, zero_mul, alongRay_start]
    rfl
  · refine Or.inr (mem_image_of_mem _ (show 0 < r.s.sign * (u * x) from ?_))
    rw [mul_left_comm]
    exact mul_pos e hsx

end IGBlueprint.Lib.N10_7
