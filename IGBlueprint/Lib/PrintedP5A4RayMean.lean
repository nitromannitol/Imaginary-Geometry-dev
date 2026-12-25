import IGBlueprint.Lib.N21_2FinField
import IGBlueprint.Lib.N21_2FinMeas
import IGBlueprint.Lib.N21_2FinLocal
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N21_2FinExtRead
import IGBlueprint.Lib.N21_2FinKoebe
import IGBlueprint.Lib.N27_5BankRay

/-!
# The trace and the mean of a ray depend measurably on the ray

A ray `a` is asked to agree up to the time `T` with a generated ray `e`. Then the trace of `e` up to `T` and the mean
of `e` at the time `T`, at every point off the trace, are read from `a` in a measurable way. The ray `a` itself need
not be generated: it may be a stopped ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0

/-- The ray `a` is the ray `e` up to the time `T`. -/
structure Agrees (a e : PlaneRay) (T : ℝ) : Prop where
  U : EqOn a.U e.U (Iic T)
  X : EqOn a.X e.X (Iic T)
  eta : EqOn a.η e.η (Iic T)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The trace read at the rational times. -/
def readTrace (a : PlaneRay) (T : ℝ) : Set ℂ :=
  closure (insert 0 (range fun q : ℚ => if (q : ℝ) ≤ T then a.η q else 0))

theorem isClosed_readTrace (a : PlaneRay) (T : ℝ) : IsClosed (readTrace a T) := isClosed_closure

theorem isCompact_trace_gen {e : PlaneRay} (he : e.generated) (T : ℝ) : IsCompact (e.trace T) := by
  have h := he T
  set f : ℝ → ℂ := fun s => e.η (min s T) with hf
  have hfc : Continuous f :=
    h.2.2.1.comp_continuous (continuous_id.min continuous_const) fun s => min_le_right s T
  have h0 : Tendsto f atBot (𝓝 0) := by
    refine h.1.congr' ?_
    filter_upwards [eventually_le_atBot T] with s hs
    simp only [hf, min_eq_left hs]
  have e1 : e.trace T = insert 0 (f '' Iic T) := by
    refine congrArg (insert 0) (image_congr fun s hs => ?_)
    simp only [hf, min_eq_left (mem_Iic.1 hs)]
  rw [e1]
  refine isCompact_of_finite_subcover fun U hU hcov => ?_
  obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert _ _))
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 (h0.eventually ((hU i0).mem_nhds hi0))
  have hc : IsCompact (f '' Icc (min s0 T) T) := isCompact_Icc.image hfc
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU
    ((image_mono Icc_subset_Iic_self).trans ((subset_insert _ _).trans hcov))
  classical
  refine ⟨insert i0 t, ?_⟩
  rintro x (rfl | ⟨s, hs, rfl⟩)
  · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
  by_cases hs' : s ≤ min s0 T
  · exact mem_biUnion (Finset.mem_insert_self _ _) (hs0 s (hs'.trans (min_le_left _ _)))
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem f ⟨(not_le.1 hs').le, hs⟩))
    exact mem_biUnion (Finset.mem_insert_of_mem hi) hx

theorem readTrace_eq {a e : PlaneRay} {T : ℝ} (he : e.generated) (h : Agrees a e T) :
    readTrace a T = e.trace T := by
  set f : ℝ → ℂ := fun s => e.η (min s T) with hf
  have hfc : Continuous f :=
    (he T).2.2.1.comp_continuous (continuous_id.min continuous_const) fun s => min_le_right s T
  unfold readTrace
  refine subset_antisymm (closure_minimal (insert_subset (mem_insert _ _) ?_) (isCompact_trace_gen he T).isClosed) ?_
  · rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs with hq
    · exact Or.inr ⟨q, hq, (h.eta hq).symm⟩
    · exact mem_insert _ _
  rintro x (rfl | ⟨s, hs, rfl⟩)
  · exact subset_closure (mem_insert _ _)
  have h1 : s ∈ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) := by
    have h2 : Iic T ⊆ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Iio T]
      exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) isClosed_closure
    exact h2 hs
  have e1 : f s = e.η s := by simp only [hf, min_eq_left (mem_Iic.1 hs)]
  rw [← e1]
  refine closure_mono ?_ (image_closure_subset_closure_image hfc (mem_image_of_mem f h1))
  rintro _ ⟨_, ⟨hr, q, rfl⟩, rfl⟩
  have hr' : (q : ℝ) ≤ T := le_of_lt hr
  refine mem_insert_of_mem _ ⟨q, ?_⟩
  simp only [ite_eq_left hr', hf, min_eq_left hr']
  exact h.eta hr'

/-- Whether the trace which is read misses a closed disk is measurable. -/
theorem measurableSet_disjoint_readTrace {a : Ω → PlaneRay} (ha : Measurable a) {T : Ω → ℝ} (hT : Measurable T)
    (c : ℂ) (t : ℝ) : MeasurableSet {ω | Disjoint (closedBall c t) (readTrace (a ω) (T ω))} := by
  have key : ∀ S : Set ℂ, Disjoint (closedBall c t) (closure S) ↔
      ∃ m : ℕ, ∀ y ∈ S, t + 1 / ((m : ℝ) + 1) ≤ dist y c := by
    intro S
    constructor
    · intro h
      rcases lt_or_ge t 0 with ht | ht
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 ht)
        exact ⟨m, fun y _ => le_trans (by linarith) dist_nonneg⟩
      obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c t).exists_cthickening_subset_open
        isClosed_closure.isOpen_compl (subset_compl_iff_disjoint_right.2 h)
      rw [cthickening_closedBall hδ.le ht] at hsub
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun y hy => ?_⟩
      by_contra hlt
      refine hsub (mem_closedBall.2 ?_) (subset_closure hy)
      linarith [(not_le.1 hlt)]
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h1 : closure S ⊆ {y | t + 1 / ((m : ℝ) + 1) ≤ dist y c} :=
        closure_minimal hm (isClosed_le continuous_const (continuous_id.dist continuous_const))
      exact disjoint_left.2 fun y hy hyS => by
        have h2 : t + 1 / ((m : ℝ) + 1) ≤ dist y c := h1 hyS
        linarith [mem_closedBall.1 hy]
  have e : {ω | Disjoint (closedBall c t) (readTrace (a ω) (T ω))} =
      {ω | ∃ m : ℕ, t + 1 / ((m : ℝ) + 1) ≤ dist 0 c ∧
        ∀ q : ℚ, t + 1 / ((m : ℝ) + 1) ≤ dist (if (q : ℝ) ≤ T ω then (a ω).η q else 0) c} := by
    ext ω
    refine (key _).trans (exists_congr fun m => ?_)
    rw [forall_mem_insert, forall_mem_range]
  rw [e]
  have hη : ∀ q : ℚ, Measurable fun ω => if (q : ℝ) ≤ T ω then (a ω).η q else 0 := fun q =>
    Measurable.ite (measurableSet_le measurable_const hT)
      ((measurable_pi_apply _).comp (N20_0.measurable_planeη.comp ha)) measurable_const
  refine measurableSet_setOfPred.2 (Measurable.exists fun m => measurable_const.and (Measurable.forall fun q => ?_))
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const ((hη q).dist measurable_const))

/-- The exterior at a fixed time and the exterior mean there are read in a measurable way. -/
theorem exists_exterior_read (p : Seed) (a : Ω → PlaneRay) (ha : Measurable a) (T : Ω → ℝ) (hT : Measurable T)
    (e : Ω → PlaneRay) (he : ∀ ω, (e ω).generated) (hag : ∀ ω, Agrees (a ω) (e ω) (T ω)) (s : ℝ) :
    ∃ E : Set (Ω × ℂ), MeasurableSet E ∧ ∃ H : Ω × ℂ → ℝ, Measurable H ∧
      ∀ ω v, s ≤ T ω → ((ω, v) ∈ E ↔ v ∈ (e ω).exterior s) ∧
        (v ∈ (e ω).exterior s → H (ω, v) = (e ω).extMean p s v) := by
  classical
  obtain ⟨F, G, hF, hG, hc, hE⟩ := exists_measurable_exteriorCorrection_from_trace p s
  have hη : Measurable fun ω => (a ω).η := N20_0.measurable_planeη.comp ha
  have hFa : ∀ w, Measurable fun ω => F (a ω).η w := fun w => (measurable_pi_apply w).comp (hF.comp hη)
  have hGa : ∀ w, Measurable fun ω => G (a ω).η w := fun w => (measurable_pi_apply w).comp (hG.comp hη)
  have hcau : ∀ ω, s ≤ T ω → F (a ω).η = F (e ω).η ∧ G (a ω).η = G (e ω).η := fun ω h =>
    hc _ _ ((hag ω).eta.mono (Iic_subset_Iic.2 h))
  have hf : ∀ ω, s ≤ T ω → EqOn (F (a ω).η) (chart ((e ω).inv s)) (points punctured) := fun ω h => by
    rw [(hcau ω h).1]
    exact (hE (e ω) (he ω)).1
  set E : Set (Ω × ℂ) := {x | ∃ j : ℕ, ∀ k : ℕ, ∃ i : ℕ, ctr i ∈ ann j ∧
    ‖F (a x.1).η (ctr i) - x.2‖ < 1 / ((k : ℝ) + 1)} with hEdef
  have hEm : MeasurableSet E := by
    refine measurableSet_setOfPred.2 (Measurable.exists fun j => Measurable.forall fun k =>
      Measurable.exists fun i => measurable_const.and (measurableSet_setOfPred.1 ?_))
    exact measurableSet_lt (((hFa _).comp measurable_fst).sub measurable_snd).norm measurable_const
  have hmem : ∀ ω v, s ≤ T ω → ((ω, v) ∈ E ↔ v ∈ (e ω).exterior s) := by
    intro ω v hs
    have hr := rd (he ω) s
    have hcont : ContinuousOn (chart ((e ω).inv s)) (puncDisc : Set ℂ) :=
      (isConformalBijection_chart hr).1.continuousOn
    have hfa : ∀ i j, ctr i ∈ ann j → F (a ω).η (ctr i) = chart ((e ω).inv s) (ctr i) := fun i j h =>
      hf ω hs (by rw [points_punctured]; exact cann_punc j (ann_subset j h))
    constructor
    · rintro ⟨j, hj⟩
      have hcl : IsClosed (chart ((e ω).inv s) '' cann j) :=
        ((isCompact_cann j).image_of_continuousOn (hcont.mono (cann_punc j))).isClosed
      have h1 : v ∈ chart ((e ω).inv s) '' cann j := by
        rw [← hcl.closure_eq]
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨i, hi, h2⟩ := hj k
        change ‖F (a ω).η (ctr i) - v‖ < _ at h2
        rw [hfa i j hi, ← dist_eq_norm, dist_comm] at h2
        exact ⟨_, ⟨_, ann_subset j hi, rfl⟩, h2.trans hk⟩
      rw [← exterior_eq hr]
      exact image_mono (cann_punc j) h1
    · intro hv
      have hwp := jCoord_mem hr hv
      obtain ⟨j, hj⟩ := exists_ann (K := {(e ω).jCoord s v}) isCompact_singleton (singleton_subset_iff.2 hwp)
      have hw := hj rfl
      refine ⟨j, fun k => ?_⟩
      have h1 := (hcont.continuousAt (puncDisc.isOpen.mem_nhds hwp)).eventually
        (ball_mem_nhds _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
      obtain ⟨V, hV, hVo, hwV⟩ := _root_.mem_nhds_iff.1 (h1.and ((isOpen_ann j).mem_nhds hw))
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hVo ⟨_, hwV⟩
      have h2 : dist (chart ((e ω).inv s) (ctr i)) (chart ((e ω).inv s) ((e ω).jCoord s v)) < 1 / ((k : ℝ) + 1) ∧
        ctr i ∈ ann j := hV hi
      refine ⟨i, h2.2, ?_⟩
      show ‖F (a ω).η (ctr i) - v‖ < _
      rw [hfa i j h2.2, ← dist_eq_norm]
      have h3 := h2.1
      rwa [chart_jCoord hr hv] at h3
  -- the inverse coordinate
  set S : Set (Ω × ℂ) := {x | s ≤ T x.1} with hSdef
  have hSm : MeasurableSet S := measurableSet_le measurable_const (hT.comp measurable_fst)
  set f : S → ℂ → ℂ := fun x w => F (a x.1.1).η w - x.1.2 with hfdef
  have hcc := fun x : S => chart_conf (he x.1.1) s
  have hJ : Measurable fun x : S => Function.invFunOn (f x) (points punctured) 0 := by
    refine N29_2.measurable_invFunOn_chart (V := punctured) (fun x => ?_) (fun x => ?_) (fun w _ => ?_) 0
    · exact ((hcc x).1.continuousOn.congr (hf x.1.1 x.2)).sub continuousOn_const
    · intro w hw w' hw' h
      have h1 : F (a x.1.1).η w = F (a x.1.1).η w' := sub_left_inj.1 h
      exact ((hcc x).2.1.congr (hf x.1.1 x.2).symm) hw hw' h1
    · exact ((hFa w).comp (measurable_fst.comp measurable_subtype_coe)).sub
        (measurable_snd.comp measurable_subtype_coe)
  set D : Set (Ω × ℂ) := S ∩ E with hDdef
  have hDm : MeasurableSet D := hSm.inter hEm
  set J : D → ℂ := fun x => Function.invFunOn (f ⟨x.1, x.2.1⟩) (points punctured) 0 with hJdef
  have hJm : Measurable J := hJ.comp (measurable_subtype_coe.subtype_mk)
  have hext : ∀ x : D, x.1.2 ∈ (e x.1.1).exterior s := fun x => (hmem _ _ x.2.1).1 x.2.2
  have hJe : ∀ x : D, J x = (e x.1.1).jCoord s x.1.2 := by
    intro x
    have hr := rd (he x.1.1) s
    have hw : (e x.1.1).jCoord s x.1.2 ∈ points punctured := by
      rw [points_punctured]; exact jCoord_mem hr (hext x)
    have h0 : f ⟨x.1, x.2.1⟩ ((e x.1.1).jCoord s x.1.2) = 0 := by
      show F (a x.1.1).η _ - x.1.2 = 0
      rw [hf x.1.1 x.2.1 hw, chart_jCoord hr (hext x), sub_self]
    have hex : ∃ w ∈ points punctured, f ⟨x.1, x.2.1⟩ w = 0 := ⟨_, hw, h0⟩
    have h3 := Function.invFunOn_mem hex
    have h4 := Function.invFunOn_eq hex
    have h5 : F (a x.1.1).η (J x) = F (a x.1.1).η ((e x.1.1).jCoord s x.1.2) :=
      sub_left_inj.1 (h4.trans h0.symm)
    exact ((chart_conf (he x.1.1) s).2.1.congr (hf x.1.1 x.2.1).symm) h3 hw h5
  have hJp : ∀ x : D, J x ∈ points punctured := fun x => by
    rw [hJe, points_punctured]; exact jCoord_mem (rd (he x.1.1) s) (hext x)
  -- the correction term
  have hu : Measurable (Function.uncurry fun (w : points punctured) (x : D) => G (a x.1.1).η w) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun w =>
      (hGa (w : ℂ)).comp (measurable_fst.comp measurable_subtype_coe)
    refine continuousOn_iff_continuous_domRestrict.1 ?_
    rw [(hcau x.1.1 x.2.1).2]
    exact (contOn_chart_back (he x.1.1) p s).congr (hE (e x.1.1) (he x.1.1)).2
  have hGJ : Measurable fun x : D => G (a x.1.1).η (J x) :=
    hu.comp ((hJm.subtype_mk (h := hJp)).prodMk measurable_id)
  set U : D → ℝ := fun x => (a x.1.1).U s with hUdef
  set X : D → ℝ := fun x => (a x.1.1).X s with hXdef
  have hUm : Measurable U :=
    (measurable_rayU s).comp (ha.comp (measurable_fst.comp measurable_subtype_coe))
  have hXm : Measurable X :=
    (measurable_rayX s).comp (ha.comp (measurable_fst.comp measurable_subtype_coe))
  set H0 : D → ℝ := fun x => (p.C - (-U x + p.ρ * (-(U x + X x)) / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * (1 - J x * cis (- -U x)).arg -
      p.ρ / Real.sqrt p.q * (1 - J x * cis (- -(U x + X x))).arg) + -G (a x.1.1).η (J x) with hH0
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hH0m : Measurable H0 := by
    refine Measurable.add ?_ hGJ.neg
    exact ((measurable_const.sub ((hUm.neg.add ((measurable_const.mul (hUm.add hXm).neg).div_const 2)).div_const _)).sub
      (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hJm.mul (hcis.comp hUm.neg.neg)))))).sub
      (measurable_const.mul (Complex.measurable_arg.comp
        (measurable_const.sub (hJm.mul (hcis.comp (hUm.add hXm).neg.neg)))))
  refine ⟨E, hEm, fun x => if h : x ∈ D then H0 ⟨x, h⟩ else 0,
    Measurable.dite hH0m measurable_const hDm, fun ω v hs => ⟨hmem ω v hs, fun hv => ?_⟩⟩
  have hx : (ω, v) ∈ D := ⟨hs, (hmem ω v hs).2 hv⟩
  show (if h : (ω, v) ∈ D then H0 ⟨(ω, v), h⟩ else 0) = _
  rw [dite_eq_left hx]
  set x : D := ⟨(ω, v), hx⟩ with hxdef
  have hr := rd (he ω) s
  have hw : (e ω).jCoord s v ∈ points punctured := by
    rw [points_punctured]; exact jCoord_mem hr hv
  have hUe : U x = (e ω).U s := (hag ω).U (mem_Iic.2 hs)
  have hXe : X x = (e ω).X s := (hag ω).X (mem_Iic.2 hs)
  have hchart : -G (a ω).η ((e ω).jCoord s v) = (e ω).chartTerm p s v := by
    rw [(hcau ω hs).2, (hE (e ω) (he ω)).2 hw]
    show - -(e ω).chartTerm p s (chart ((e ω).inv s) ((e ω).jCoord s v)) = _
    rw [chart_jCoord hr hv, neg_neg]
  show (p.C - (-U x + p.ρ * (-(U x + X x)) / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * (1 - J x * cis (- -U x)).arg -
      p.ρ / Real.sqrt p.q * (1 - J x * cis (- -(U x + X x))).arg) + -G (a ω).η (J x) = _
  rw [show J x = (e ω).jCoord s v from hJe x, hUe, hXe, hchart]
  exact (congrArg (· + (e ω).chartTerm p s v) (harmonic_recip _ _ _ _ _ _)).symm

/-- A point off the origin lies in the exterior at all early times. -/
theorem exists_exterior_early {e : PlaneRay} (he : e.generated) {v : ℂ} (hv : v ≠ 0) (T : ℝ) :
    ∃ q : ℚ, (q : ℝ) < T ∧ v ∈ e.exterior q := by
  have hvn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 ((he T).1.eventually (ball_mem_nhds (0 : ℂ) (half_pos hvn)))
  obtain ⟨q, hq⟩ := exists_rat_lt (min s0 T)
  refine ⟨q, hq.trans_le (min_le_right _ _), N27_5.mem_unboundedComp_of_unbounded fun hb => ?_⟩
  have hK : e.trace q ⊆ ball 0 (‖v‖ / 2) := by
    rintro x (rfl | ⟨s, hs, rfl⟩)
    · exact mem_ball_self (half_pos hvn)
    · exact hs0 s ((mem_Iic.1 hs).trans (hq.le.trans (min_le_left _ _)))
  have hray : (fun t : ℝ => (t : ℂ) * v) '' Ici 1 ⊆ (e.trace q)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h1 := mem_ball_zero_iff.1 (hK hmem)
    have ht1 : (1 : ℝ) ≤ t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht1)] at h1
    nlinarith
  have hsub : (fun t : ℝ => (t : ℂ) * v) '' Ici 1 ⊆ connectedComponentIn (e.trace q)ᶜ v :=
    ((isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨1, self_mem_Ici, by simp⟩ hray)
  obtain ⟨C, hC⟩ := (hb.subset hsub).exists_norm_le
  have ht1 : (1 : ℝ) ≤ max 1 ((C + 1) / ‖v‖) := le_max_left _ _
  have h1 := hC _ ⟨max 1 ((C + 1) / ‖v‖), ht1, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht1)] at h1
  have h2 : (C + 1) / ‖v‖ * ‖v‖ ≤ max 1 ((C + 1) / ‖v‖) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hvn.le
  rw [div_mul_cancel₀ _ hvn.ne'] at h2
  linarith

/-- **The mean of a ray off its trace is read in a measurable way.** -/
theorem exists_ray_mean (p : Seed) (hq : 0 < p.q) (a : Ω → PlaneRay) (ha : Measurable a) (T : Ω → ℝ)
    (hT : Measurable T) (e : Ω → PlaneRay) (he : ∀ ω, (e ω).generated) (hX : ∀ ω, Continuous (e ω).X)
    (hag : ∀ ω, Agrees (a ω) (e ω) (T ω)) (hban : ∀ ω, (e ω).hasBanks p (T ω)) :
    ∃ g : Ω × ℂ → ℝ, Measurable g ∧ ∀ ω, ∀ v ∈ (e ω).outside (T ω), g (ω, v) = (e ω).mean p (T ω) v := by
  classical
  choose E hEm H hHm hEH using fun s : ℝ => exists_exterior_read p a ha T hT e he hag s
  set τE : Ω × ℂ → EReal := fun x =>
    ⨆ q : ℚ, if (q : ℝ) < T x.1 ∧ x ∈ E q then (((q : ℝ)) : EReal) else ⊥ with hτE
  have hτEm : Measurable τE := by
    refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const (hT.comp measurable_fst)).inter (hEm q)
  set τ : Ω × ℂ → ℝ := fun x => (τE x).toReal with hτ
  have hτm : Measurable τ := measurable_ereal_toReal.comp hτEm
  set k : ℕ → Ω × ℂ → ℤ := fun n x => ⌈τ x * 2 ^ n⌉ - 1 with hk
  set term : ℕ → Ω × ℂ → ℝ := fun n x => H ((k n x : ℝ) / 2 ^ n) x with hterm
  have htm : ∀ n, Measurable (term n) := fun n => by
    have h1 : Measurable fun y : (Ω × ℂ) × ℤ => H ((y.2 : ℝ) / 2 ^ n) y.1 :=
      measurable_from_prod_countable_left fun m => hHm ((m : ℝ) / 2 ^ n)
    have h2 : Measurable (k n) := ((hτm.mul_const _).ceil).sub_const 1
    exact h1.comp (measurable_id.prodMk h2)
  refine ⟨fun x => liminf (fun n => term n x) atTop, Measurable.liminf htm, fun ω v hv => ?_⟩
  refine Tendsto.liminf_eq ?_
  have hv0 : v ≠ 0 := fun h => hv (h ▸ mem_insert _ _)
  set x : Ω × ℂ := (ω, v) with hx
  -- the last time before `T` at which `v` is in the exterior
  have hle : τE x ≤ (T ω : EReal) := by
    refine iSup_le fun q => ?_
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 h.1.le
    · exact bot_le
  have hge : ∀ q : ℚ, (q : ℝ) < T ω → v ∈ (e ω).exterior q → (((q : ℝ)) : EReal) ≤ τE x := by
    intro q hqT hqv
    refine le_iSup_of_le q ?_
    have hc : (q : ℝ) < T x.1 ∧ x ∈ E q := ⟨hqT, ((hEH q ω v hqT.le).1).2 hqv⟩
    rw [ite_eq_left hc]
  obtain ⟨q0, hq0T, hq0v⟩ := exists_exterior_early (he ω) hv0 (T ω)
  have hτc : (τ x : EReal) = τE x :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hge q0 hq0T hq0v))
  have hτT : τ x ≤ T ω := EReal.coe_le_coe_iff.1 (hτc ▸ hle)
  have hbelow : ∀ r < τ x, v ∈ (e ω).exterior r := by
    intro r hr
    have h1 : (r : EReal) < τE x := hτc ▸ EReal.coe_lt_coe_iff.2 hr
    obtain ⟨q, hq⟩ := lt_iSup_iff.1 h1
    split_ifs at hq with h
    · exact exterior_anti (e ω) (EReal.coe_lt_coe_iff.1 hq).le (((hEH q ω v h.1.le).1).1 h.2)
    · exact absurd hq (not_lt_bot)
  have habove : ∀ r < T ω, v ∈ (e ω).exterior r → r ≤ τ x := by
    intro r hrT hrv
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨q, hcq, hqr⟩ := exists_rat_btwn hc
    have h1 := hge q (hqr.trans hrT) (exterior_anti (e ω) hqr.le hrv)
    exact hcq.trans_le (EReal.coe_le_coe_iff.1 (hτc.symm ▸ h1))
  -- the dyadic times
  set u : ℕ → ℝ := fun n => (k n x : ℝ) / 2 ^ n with hu
  have hu1 : ∀ n, u n < τ x := fun n => by
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    show (k n x : ℝ) / 2 ^ n < τ x
    rw [div_lt_iff₀ h2]
    have := Int.ceil_lt_add_one (τ x * 2 ^ n)
    simp only [hk]
    push_cast
    linarith
  have hu2 : ∀ n, τ x - (1 / 2) ^ n ≤ u n := fun n => by
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    show _ ≤ (k n x : ℝ) / 2 ^ n
    rw [le_div_iff₀ h2, sub_mul, ← mul_pow, one_div_mul_cancel (two_ne_zero' ℝ), one_pow]
    have := Int.le_ceil (τ x * 2 ^ n)
    simp only [hk]
    push_cast
    linarith
  have hut : Tendsto u atTop (𝓝[<] τ x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hu1⟩
    have h1 : Tendsto (fun n : ℕ => τ x - (1 / 2 : ℝ) ^ n) atTop (𝓝 (τ x - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hu2 fun n => (hu1 n).le
  have hval : ∀ n, term n x = (e ω).extMean p (u n) v := fun n =>
    (hEH (u n) ω v ((hu1 n).le.trans hτT)).2 (hbelow _ (hu1 n))
  refine Tendsto.congr (fun n => (hval n).symm) ?_
  by_cases hvT : v ∈ (e ω).exterior (T ω)
  · have hτeq : τ x = T ω := by
      refine le_antisymm hτT (le_of_forall_lt fun c hc => ?_)
      obtain ⟨r, hcr, hrT⟩ := exists_between hc
      exact hcr.trans_le (habove r hrT (exterior_anti (e ω) hrT.le hvT))
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_exterior (he ω) (T ω)) v hvT
    have hcb : closedBall v (ρ / 2) ⊆ (e ω).exterior (T ω) :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hloc : Loc p (e ω) v (ρ / 2) (T ω) :=
      ⟨he ω, hX ω, hq, half_pos hρ, fun r hr => hcb.trans (exterior_anti (e ω) hr.le)⟩
    have h1 := hloc.left_cont hcb (z := v) (mem_ball_self (half_pos (half_pos hρ)))
    have e1 : (e ω).mean p (T ω) v = (e ω).extMean p (T ω) v := ite_eq_left hvT
    rw [e1]
    exact h1.comp (hτeq ▸ hut)
  · have hloss : (e ω).loss v = τ x := by
      have hlt : ∀ r, v ∈ (e ω).exterior r → r < T ω := fun r hr =>
        lt_of_not_ge fun h => hvT (exterior_anti (e ω) h hr)
      have hne : {r | v ∈ (e ω).exterior r}.Nonempty := ⟨_, hq0v⟩
      refine le_antisymm (csSup_le hne fun r hr => habove r (hlt r hr) hr) (le_of_forall_lt fun c hc => ?_)
      obtain ⟨r, hcr, hrτ⟩ := exists_between hc
      exact hcr.trans_le (le_csSup ⟨T ω, fun r hr => (hlt r hr).le⟩ (hbelow r hrτ))
    have h1 := (hban ω).2 v ⟨hv, hvT⟩
    rw [hloss] at h1
    exact h1.comp hut

end IGBlueprint.PrintedP5
