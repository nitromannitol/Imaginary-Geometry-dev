import IGBlueprint.Lib.N11_4TfdTop
import IGBlueprint.Lib.N6_1C9M

/-! # Node 11.4, the Borel choice of the third gate (2): the first parts, the fronts and the cut

With the first visits `ti J 8 c` and `ti J 11 c` of the levels `8L` and `11L`: `first J c` is the image of `[0, ti 8]`, `front J c` the image of
`[ti 8, ti 11]`. The cut `cut J N g` is closed, and to meet an open set is a Borel condition on `g`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.N11_4F (turnHomeo near_eq_preimage isOpen_near closure_near_subset)

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {α : Type} [MeasurableSpace α] (J : Junction)

/-! ## Levels -/

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := (turnHomeo e).symm_apply_apply p

theorem turn_cont (e : End) : Continuous e.turn := (turnHomeo e).continuous

theorem lev_open (a : ℝ) : IsOpen (lev J a) := isOpen_near _ _

/-- The coordinate towards the end. -/
def vt (p : Sph) : ℂ := value (J.e.turn p)

theorem vt_turn (w : ℂ) : vt J (J.e.turn (pt w)) = w := by
  unfold vt
  rw [turn_turn]
  rfl

theorem lev_cl {a : ℝ} {p : Sph} (h : p ∈ closure (lev J a)) : p = J.e.turn (pt (vt J p)) ∧ ‖vt J p‖ ≤ Real.exp (a * J.L) := by
  obtain ⟨w, hw, e⟩ := closure_near_subset _ _ h
  have e1 : p = J.e.turn (pt w) := by
    have : J.e.turn (J.e.turn p) = p := turn_turn _ _
    rw [← this]
    exact congrArg J.e.turn e.symm
  rw [e1, vt_turn]
  refine ⟨rfl, ?_⟩
  have := mem_closedBall_zero_iff.1 hw
  rwa [neg_neg] at this

theorem far_lev (a : ℝ) : farPt J ∉ closure (lev J a) := fun h => by
  have h1 := (lev_cl J h).1
  exact OnePoint.infty_ne_coe _ ((turnHomeo J.e).injective h1)

theorem vt_at {p : Sph} (h : p ≠ farPt J) : ContinuousAt (vt J) p := by
  have h1 : J.e.turn p ≠ pole := fun e => h (by rw [← turn_turn J.e p, e]; rfl)
  refine ContinuousAt.comp (g := value) ?_ (turn_cont J.e).continuousAt
  generalize J.e.turn p = q at h1
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem vt_meas : Measurable (vt J) := N1_1.measurable_value.comp (turn_cont J.e).measurable

/-! ## First visits -/

/-- The first visit of the level `a L`. -/
def ti (a : ℝ) (c : Curve) : ℝ := c.firstTime (lev J a)ᶜ

theorem ti_mem (a : ℝ) (c : Curve) : ti J a c ∈ unitInterval := (N5_4Fin.firstTime_hit (lev_open J a).isClosed_compl c).1

theorem ti_meas (a : ℝ) : Measurable (ti J a) := N6_1C.measurable_firstTime (lev_open J a).isClosed_compl

theorem run_meas {c : α → Curve} {t : α → ℝ} (hc : Measurable c) (ht : Measurable t) (hI : ∀ a, t a ∈ unitInterval) :
    Measurable fun a => (c a).run (t a) := by
  have h1 : Measurable fun p : RawCurve × unitInterval => p.1 p.2 := (continuous_eval (F := RawCurve)).measurable
  have h2 : Measurable fun a => (⟨t a, hI a⟩ : unitInterval) := ht.subtype_mk
  have h3 := h1.comp ((CurveRepMeasurable.measurable_rep.comp hc).prodMk h2)
  have e : (fun a => (c a).run (t a)) = fun a => (c a).rep ⟨t a, hI a⟩ := funext fun a => N17_2Chart.run_coe (c a) ⟨t a, hI a⟩
  rw [e]
  exact h3

theorem before {a : ℝ} {c : Curve} {u : ℝ} (hu : u ∈ unitInterval) : (∀ v ∈ Ico 0 u, c.run v ∈ lev J a) ↔ u ≤ ti J a c := by
  constructor
  · intro h
    by_contra h1
    rw [not_le] at h1
    rcases (N5_4Fin.firstTime_hit (lev_open J a).isClosed_compl c).2 with h2 | h2
    · exact h2 (h _ ⟨(ti_mem J a c).1, h1⟩)
    · exact absurd hu.2 (not_le.2 (lt_of_eq_of_lt h2.symm h1))
  · intro h v hv
    by_contra h1
    exact absurd (N4_1.firstTime_le ⟨hv.1, (hv.2.le.trans hu.2)⟩ h1) (not_le.2 (hv.2.trans_le h))

theorem after {a : ℝ} {c : Curve} {u : ℝ} (hu : u ∈ unitInterval) :
    (∃ v ∈ Icc 0 u, c.run v ∉ lev J a) ↔ ti J a c ≤ u ∧ c.run (ti J a c) ∉ lev J a := by
  constructor
  · rintro ⟨v, hv, h⟩
    have h1 : ti J a c ≤ v := N4_1.firstTime_le ⟨hv.1, hv.2.trans hu.2⟩ h
    refine ⟨h1.trans hv.2, ?_⟩
    rcases (N5_4Fin.firstTime_hit (lev_open J a).isClosed_compl c).2 with h2 | h2
    · exact h2
    · have h2' : ti J a c = 1 := h2
      have : v = ti J a c := le_antisymm (by rw [h2']; exact hv.2.trans hu.2) h1
      rwa [← this]
  · exact fun h => ⟨_, ⟨(ti_mem J a c).1, h.1⟩, h.2⟩

theorem mem_front {c : Curve} {p : Sph} : p ∈ front J c ↔ c.run (ti J 8 c) ∉ lev J 8 ∧
    ∃ u : unitInterval, c.run u = p ∧ max (ti J 8 c - u) 0 + max (u - ti J 11 c) 0 = 0 := by
  have h0 : ∀ x y : ℝ, max x 0 + max y 0 = 0 ↔ x ≤ 0 ∧ y ≤ 0 := fun x y => by
    rw [add_eq_zero_iff_of_nonneg (le_max_right _ _) (le_max_right _ _)]
    simp
  constructor
  · rintro ⟨u, hu, e, h1, h2⟩
    have h3 := (after J hu).1 h2
    exact ⟨h3.2, ⟨u, hu⟩, e, (h0 _ _).2 ⟨sub_nonpos.2 h3.1, sub_nonpos.2 ((before J hu).1 h1)⟩⟩
  · rintro ⟨h, u, e, h1⟩
    obtain ⟨h2, h3⟩ := (h0 _ _).1 h1
    exact ⟨u, u.2, e, (before J u.2).2 (sub_nonpos.1 h3), (after J u.2).2 ⟨sub_nonpos.1 h2, h⟩⟩

/-- A path of the plane over the first part. -/
def fp (c : Curve) (s : unitInterval) : ℂ := vt J (c.run (s * ti J 8 c))

theorem ml_mem (c : Curve) (s : unitInterval) : (s : ℝ) * ti J 8 c ∈ unitInterval :=
  unitInterval.mul_mem s.2 (ti_mem J 8 c)

theorem vt_first {c : Curve} {z : ℂ} : (∃ p ∈ first J c, vt J p = z) ↔ ∃ s, fp J c s = z := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl, h⟩, rfl⟩
    have h1 := (before J hu).1 h
    rcases hu.1.eq_or_lt with h2 | h2
    · exact ⟨0, by unfold fp; rw [← h2]; simp⟩
    · have h3 : 0 < ti J 8 c := h2.trans_le h1
      refine ⟨⟨u / ti J 8 c, div_nonneg hu.1 h3.le, (div_le_one h3).2 h1⟩, ?_⟩
      unfold fp
      rw [div_mul_cancel₀ _ h3.ne']
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, ml_mem J c s, rfl, (before J (ml_mem J c s)).2 (mul_le_of_le_one_left (ti_mem J 8 c).1 s.2.2)⟩, rfl⟩

theorem fp_cont (c : Curve) : Continuous (fp J c) := by
  have hr : Continuous fun s : unitInterval => c.run (s * ti J 8 c) :=
    (N17_2Window.continuous_run c).comp (continuous_subtype_val.mul continuous_const)
  rcases (ti_mem J 8 c).1.eq_or_lt with h | h
  · have : fp J c = fun _ => vt J (c.run 0) := funext fun s => by unfold fp; rw [← h, mul_zero]
    rw [this]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := vt J) (vt_at J fun e => ?_) hr.continuousAt
    refine far_lev J 8 (e ▸ ?_)
    have h1 : Icc 0 (ti J 8 c) ⊆ c.run ⁻¹' closure (lev J 8) := by
      rw [← closure_Ico h.ne]
      refine closure_minimal (fun v hv => subset_closure ?_) (isClosed_closure.preimage (N17_2Window.continuous_run c))
      exact (before J (ti_mem J 8 c)).2 le_rfl v hv
    exact h1 ⟨(ml_mem J c s).1, mul_le_of_le_one_left (ti_mem J 8 c).1 s.2.2⟩

theorem fp_meas {c : α → Curve} (hc : Measurable c) (s : unitInterval) : Measurable fun a => fp J (c a) s :=
  (vt_meas J).comp (run_meas hc (((ti_meas J 8).comp hc).const_mul _) fun _ => ml_mem J _ s)

/-! ## The cut -/

theorem out_cpt (s : Side) (p : Sph) : IsCompact (outArc J s p) := by
  have e : outArc J s p = (fun z => J.e.turn (pt z)) '' {z | p = J.e.turn (pt (vt J p)) ∧ 0 ≤ z.im ∧ ‖z‖ = ‖vt J p‖ ∧ s.sign * (vt J p).re ≤ s.sign * z.re} := by
    ext q
    constructor
    · rintro ⟨z, w, rfl, rfl, h⟩
      refine ⟨z, ?_, rfl⟩
      show _ ∧ _
      rw [vt_turn]
      exact ⟨rfl, h⟩
    · rintro ⟨z, ⟨h1, h⟩, rfl⟩
      exact ⟨z, _, rfl, h1, h⟩
  rw [e]
  refine IsCompact.image ?_ ((turn_cont J.e).comp OnePoint.continuous_coe)
  refine (isCompact_closedBall (0 : ℂ) ‖vt J p‖).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2.2.1.le
  exact isClosed_const.inter ((isClosed_le continuous_const Complex.continuous_im).inter ((isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))))

theorem out_meas (s : Side) {V : Set Sph} (hV : IsOpen V) : MeasurableSet {p | (outArc J s p ∩ V).Nonempty} := by
  have ht : Continuous fun z : ℂ => J.e.turn (pt z) := (turn_cont J.e).comp OnePoint.continuous_coe
  set A : Set (ℂ × ℂ) := {x | 0 ≤ x.1.im ∧ ‖x.1‖ = ‖x.2‖ ∧ s.sign * x.2.re ≤ s.sign * x.1.re} with hA
  have hAc : IsClosed A := (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst)).inter
    ((isClosed_eq continuous_fst.norm continuous_snd.norm).inter (isClosed_le (continuous_const.mul (Complex.continuous_re.comp continuous_snd))
      (continuous_const.mul (Complex.continuous_re.comp continuous_fst))))
  have hW : IsOpen ((fun x : ℂ × ℂ => J.e.turn (pt x.1)) ⁻¹' V) := hV.preimage (ht.comp continuous_fst)
  obtain ⟨F, hF, -, hFe, -⟩ := hW.exists_iUnion_isClosed
  have e : {p | (outArc J s p ∩ V).Nonempty} = ⋃ n, (fun x : ℂ × ℂ => J.e.turn (pt x.2)) '' (A ∩ F n) := by
    rw [← image_iUnion, ← inter_iUnion, hFe]
    ext p
    constructor
    · rintro ⟨_, ⟨z, w, rfl, rfl, h⟩, hq⟩
      exact ⟨(z, w), ⟨h, hq⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨h, hq⟩, rfl⟩
      exact ⟨_, ⟨z, w, rfl, rfl, h⟩, hq⟩
  rw [e]
  refine .iUnion fun n => ?_
  obtain ⟨K, hK, hKe⟩ := (isSigmaCompact_univ.of_isClosed_subset (hAc.inter (hF n)) (subset_univ _)).image (ht.comp continuous_snd)
  have e2 : (fun x : ℂ × ℂ => J.e.turn (pt x.2)) '' (A ∩ F n) = ⋃ m, K m := hKe.symm
  rw [e2]
  exact .iUnion fun m => (hK m).isClosed.measurableSet

theorem on_meas (s : Side) : Measurable fun g : Side → Curve => on J g s := measurable_pi_apply _

theorem cut_closed {N : Set Sph} (hN : IsClosed N) (g : Side → Curve) : IsClosed (cut J N g) :=
  (N1_1.isOpen_half.isClosed_compl.union hN).union (isClosed_iUnion_of_finite fun s =>
    ((isCompact_Icc.image (N17_2Window.continuous_run _)).union (out_cpt J s _)).isClosed)

theorem cut_meas (N : Set Sph) {V : Set Sph} (hV : IsOpen V) : MeasurableSet {g | (cut J N g ∩ V).Nonempty} := by
  have h1 : ∀ s, MeasurableSet {g : Side → Curve | ((on J g s).trace ∩ V).Nonempty} := fun s => by
    obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense unitInterval
    have e : {g : Side → Curve | ((on J g s).trace ∩ V).Nonempty} = ⋃ u ∈ S, {g | (on J g s).run u ∈ V} := by
      ext g
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
        have ho : IsOpen {u : unitInterval | (on J g s).run u ∈ V} := hV.preimage ((N17_2Window.continuous_run _).comp continuous_subtype_val)
        obtain ⟨v, hv, hvS⟩ := hd.inter_open_nonempty _ ho ⟨⟨u, hu⟩, h⟩
        exact ⟨v, hvS, hv⟩
      · rintro ⟨u, -, h⟩
        exact ⟨_, ⟨u, u.2, rfl⟩, h⟩
    rw [e]
    exact .biUnion hS fun u _ => (N11_4Tch.meas_run (on_meas J s) u) hV.measurableSet
  have h2 : ∀ s, MeasurableSet {g : Side → Curve | (outArc J s (on J g s).finish ∩ V).Nonempty} := fun s =>
    (N1_1.measurable_finish.comp (on_meas J s)) (out_meas J s hV)
  have e : {g | (cut J N g ∩ V).Nonempty} = {_g | ((halfᶜ ∪ N) ∩ V).Nonempty} ∪
      ⋃ s, ({g | ((on J g s).trace ∩ V).Nonempty} ∪ {g | (outArc J s (on J g s).finish ∩ V).Nonempty}) := by
    ext g
    simp only [cut, union_inter_distrib_right, iUnion_inter, union_nonempty, nonempty_iUnion, mem_union, mem_iUnion, mem_ofPred_eq]
  rw [e]
  exact (MeasurableSet.const _).union (.iUnion fun s => (h1 s).union (h2 s))

end IGBlueprint.Lib.N11_4Tfd
