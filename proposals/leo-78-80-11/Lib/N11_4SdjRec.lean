import IGBlueprint.Lib.N11_4SdjSet
import IGBlueprint.Lib.N11_4RdjMeas

/-!
# Node 11.4, `JoinPart` of the walks: the condition on the records

`split_match`: records which match near an end have the same part up to a gate there. `exists_good`: the records of the walks of the
test, as a Borel set which reads the record of the first walk, the crossing and the arc. It does not depend on the junctions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {A : Scheme} {Φ : Strand A} {e : End} {c y r r' : Curve} {W Z : Set Sph}

/-! ### Records which match -/

theorem split_match (hW : IsClosed W) (h : (r.through W).finish ∈ W) (h' : (r'.through W).finish ∈ W) (hz : (r.through W).trace ⊆ Z)
    (hm : OrderedMatch Z r r') : r.through W = r'.through W := by
  have key : ∀ z : Curve, (z.through W).finish ∈ W → ∃ T ∈ I, (∀ u ∈ I, u < T → z.run u ∉ W) ∧ z.run T ∈ W ∧
      z.through W = seg z.run 0 T := by
    intro z hz
    have cz := N11_3Fin.run_cont z
    obtain ⟨T, hT, h1, -, h3⟩ := seg_through cz I0 I1 hW
    simp only [sub_zero, one_mul, zero_add] at h1 h3
    rw [← seg_run z] at h3
    rw [h3, (seg_ends cz I0 hT).2] at hz
    exact ⟨T, hT, h1, hz, h3⟩
  obtain ⟨T, hT, off, atw, e1⟩ := key r h
  obtain ⟨T', hT', off', atw', e1'⟩ := key r' h'
  have cr := N11_3Fin.run_cont r
  have cr' := N11_3Fin.run_cont r'
  have nr : ∀ u ∈ Icc 0 T, r.run u ∈ Z := fun u hu => hz (by rw [e1]; exact (seg_mem cr I0 hT hT.1).2 ⟨u, hu, rfl⟩)
  obtain ⟨u, hu⟩ := hm
  set φ : ℝ → ℝ := fun t => (u (projIcc 0 1 zero_le_one t) : ℝ) with hφ
  have φv : ∀ t (ht : t ∈ I), φ t = u ⟨t, ht⟩ := fun t ht => by simp only [hφ, projIcc_of_mem _ ht]
  have hm : ∀ t ∈ Icc 0 T, r.run t = r'.run (φ t) := by
    intro t ht
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hT.2⟩
    have h1 := hu ⟨t, htI⟩ (Or.inl (by rw [← N17_2Chart.run_coe]; exact nr t ht))
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h1
    rw [φv t htI]; exact h1
  have φI : ∀ t, φ t ∈ I := fun t => (u _).2
  have mono : MonotoneOn φ I := fun s hs t ht hst => by
    rw [φv s hs, φv t ht]; exact Subtype.coe_le_coe.2 (u.monotone (Subtype.mk_le_mk.2 hst))
  have cont : ContinuousOn φ I := (continuous_subtype_val.comp (u.continuous.comp continuous_projIcc)).continuousOn
  have eT : φ T = T' := by
    refine le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)
    · set s := u.symm ⟨T', hT'⟩ with hs
      have h2 : (s : ℝ) < T := by
        have h3 : (⟨T', hT'⟩ : I) < u ⟨T, hT⟩ := by rw [φv T hT] at h1; exact h1
        have h4 := u.symm.strictMono h3
        rw [OrderIso.symm_apply_apply] at h4
        exact h4
      have h5 := hm s ⟨s.2.1, h2.le⟩
      have h6 : φ s = T' := by rw [φv s s.2]; show ((u s : I) : ℝ) = T'; rw [hs, OrderIso.apply_symm_apply]
      rw [h6] at h5
      exact off s s.2 h2 (by rw [h5]; exact atw')
    · exact off' _ (φI T) h1 (by rw [← hm T ⟨hT.1, le_rfl⟩]; exact atw)
  have p0 : φ 0 = 0 := by
    rw [φv 0 I0]
    have : u (⊥ : I) = ⊥ := u.map_bot
    exact congrArg Subtype.val this
  rw [e1, e1', ← eT]
  exact seg_clock cr' mono cont p0 hT (φI T) hm

/-! ### The pieces are measurable -/

theorem meas_path (G : Geo Φ) : Measurable Φ.path := N37_3.measurable_through (G.W_closed _)
theorem meas_after (G : Geo Φ) : Measurable fun c : Curve => c.after (Φ.path c) := meas_rest measurable_id (G.W_closed Φ.a)
theorem meas_cross (G : Geo Φ) : Measurable Φ.cross :=
  meas_rev.comp ((N37_3.measurable_through (G.V_closed _)).comp (meas_rev.comp (meas_path G)))
theorem meas_out (G : Geo Φ) : Measurable Φ.out := meas_rev.comp (meas_rest (meas_rev.comp (meas_path G)) (G.V_closed _))
theorem meas_arc (G : Geo Φ) : Measurable Φ.arc := (N37_3.measurable_through (G.V_closed _)).comp (meas_after G)
theorem meas_tail (G : Geo Φ) : Measurable Φ.tail := meas_rest (meas_after G) (G.V_closed _)

theorem meas_pieces (G : Geo Φ) : Measurable Φ.pieces :=
  (((meas_cross G).prodMk (meas_out G)).prodMk (meas_arc G)).prodMk (meas_tail G)

theorem meas_chord (i : Bool) : Measurable (chord i) := by
  unfold chord; split_ifs
  · exact measurable_id
  · exact meas_rev

theorem meas_seen (hv : ∀ e, (A e).valid Φ.p e Φ.L) : Measurable Φ.seen := by
  unfold Strand.seen; split_ifs
  · exact measurable_const
  · exact measurable_read₁ _ fun e => wCut_closed hv Φ.C Φ.s true e

theorem meas_before (hv : ∀ e, (A e).valid Φ.p e Φ.L) : MeasurableSet {y : Curve | Before Φ y} :=
  measurableSet_imp _ (measurableSet_firstTest hv Φ.C Φ.s)

theorem meas_test (hv : ∀ e, (A e).valid Φ.p e Φ.L) : MeasurableSet {x : Curve × Curve | Before Φ x.1 ∧ x.2 ∈ Φ.test x.1} := by
  refine ((meas_before hv).preimage measurable_fst).inter ?_
  unfold Strand.test
  split_ifs
  · exact (measurableSet_firstTest hv Φ.C Φ.s).preimage measurable_snd
  · exact measurableSet_sideTest hv Φ.C Φ.s

theorem meas_EO (G : Geo Φ) (e : End) : MeasurableSet {x : Curve × Curve | EO Φ e x.1 x.2} := by
  have h : {x : Curve × Curve | EO Φ e x.1 x.2} = {x | x.2.finish ∈ Φ.V e} ∩ ({x | N11_4Sde.Boxed Φ.i e Φ.u →
      (lbl Φ e).broad.follows (zoomEnd e (Φ.h e) x.2).rev ∧ noRealInterval x.2 Φ.s} ∩ ({x | Flat Φ.i e Φ.u →
        x.2.trace ⊆ closure Φ.s.physicalRay} ∩ {x | Twin Φ.i e Φ.u → x.2 = N14_1.cutToRead e (Φ.V e) x.1})) := by
    ext x; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [h]
  refine ((meas_finish (G.V_closed e)).preimage measurable_snd).inter (MeasurableSet.inter ?_ ((measurableSet_imp _
    ((measurableSet_trace_sub isClosed_closure).preimage measurable_snd)).inter (measurableSet_imp _
      (measurableSet_eq_fun measurable_snd ((N14_1.measurable_cutToRead e (G.V_closed e)).comp measurable_fst)))))
  by_cases hb : N11_4Sde.Boxed Φ.i e Φ.u
  · have hv := ((G.val e).2.1 (Φ.C.h e) Φ.s (act_box hb).2).2.2.2.1
    simp only [hb, forall_const]
    exact ((meas_follows hv).preimage (meas_rev.comp ((N11_4ProtectedStroke.meas_zoom _ _).comp measurable_snd))).inter
      ((measurableSet_noRealInterval Φ.s).preimage measurable_snd)
  · simp [hb]

theorem meas_sees (G : Geo Φ) : MeasurableSet {x : Curve × Curve | Sees Φ x.1 x.2} := by
  have h : {x : Curve × Curve | Sees Φ x.1 x.2} = {x | Before Φ x.1} ∩ ({x | (chord Φ.i x.2).Simple} ∩ ({x | halfChord (chord Φ.i x.2)} ∩
      ({x | (Φ.path x.2).finish ∈ Φ.W Φ.a} ∩ ({x | EO Φ Φ.a x.1 (Φ.out x.2)} ∩ {x | EO Φ Φ.b x.1 (Φ.tail x.2).rev})))) := by
    ext x; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  rw [h]
  exact ((meas_before G.val).preimage measurable_fst).inter ((N4_5I.measurableSet_simple.preimage ((meas_chord _).comp measurable_snd)).inter
    ((measurableSet_halfChord_c.preimage ((meas_chord _).comp measurable_snd)).inter
      (((meas_finish (G.W_closed _)).preimage ((meas_path G).comp measurable_snd)).inter
        (((meas_EO G Φ.a).preimage (measurable_fst.prodMk ((meas_out G).comp measurable_snd))).inter
          ((meas_EO G Φ.b).preimage (measurable_fst.prodMk (meas_rev.comp ((meas_tail G).comp measurable_snd))))))))

/-! ### The set of the records -/

/-- How a record is read back. -/
def back (W : Set Sph) (r : Curve) : Curve × Curve := (r.through W, r.after (r.through W))

/-- What the data of `JoinPart` have to do for a strand. -/
structure Good (Q : JoinData) (Φ : Strand A) : Prop where
  ps : ∀ r, Q.ps r = back (Φ.W Φ.a) r
  inv : ∀ w q m, (w, (q, m)) ∈ Q.Ch → back (Φ.W Φ.a) (q.join m) = (q, m)
  shape : ∀ w q m, (w, (q, m)) ∈ Q.Ch → q.finish ∈ Φ.W Φ.a ∧ q.trace ⊆ Zn Φ Φ.a ∧ (q.join m).Simple
  up : ∀ y c, Before Φ y → c ∈ Φ.test y → ∀ w, ((w, (Φ.seen y).1), (Φ.cross c, Φ.arc c)) ∈ Q.Ch
  down : ∀ y c, Sees Φ y c → ∀ w, ((w, (Φ.seen y).1), (Φ.cross c, Φ.arc c)) ∈ Q.Ch → c ∈ Φ.test y

theorem exists_good (Φ : Strand A) : ∃ Q : JoinData, Geo Φ → Good Q Φ := by
  by_cases G : Geo Φ
  swap
  · exact ⟨⟨fun _ => default, ∅, measurable_const, MeasurableSet.empty⟩, fun h => absurd h G⟩
  let f : Curve × Curve → Curve × (Curve × Curve) := fun x => ((Φ.seen x.1).1, (Φ.cross x.2, Φ.arc x.2))
  have hf : Measurable f := ((meas_seen G.val).fst.comp measurable_fst).prodMk
    (((meas_cross G).comp measurable_snd).prodMk ((meas_arc G).comp measurable_snd))
  obtain ⟨Ch₀, m0, up, dn⟩ := exists_sep hf (meas_test G.val) (meas_sees G) (fun x hx x' hx' e => ⟨hx.before, by
    have e1 : (Φ.seen x.1).1 = (Φ.seen x'.1).1 := congrArg (fun p : Curve × (Curve × Curve) => p.1) e
    have e2 : Φ.cross x.2 = Φ.cross x'.2 := congrArg (fun p : Curve × (Curve × Curve) => p.2.1) e
    have e3 : Φ.arc x.2 = Φ.arc x'.2 := congrArg (fun p : Curve × (Curve × Curve) => p.2.2) e
    exact down G hx hx'.1 hx'.2 e1 e2 e3⟩)
  have mb : Measurable (back (Φ.W Φ.a)) := (N37_3.measurable_through (G.W_closed _)).prodMk (meas_rest measurable_id (G.W_closed _))
  let Ch : Set ((Curve × Curve) × (Curve × Curve)) := {z | (z.1.2, z.2) ∈ Ch₀} ∩ ({z | back (Φ.W Φ.a) (z.2.1.join z.2.2) = z.2} ∩
    ({z | z.2.1.finish ∈ Φ.W Φ.a} ∩ ({z | Disjoint z.2.1.trace (Zn Φ Φ.a)ᶜ} ∩ {z | (z.2.1.join z.2.2).Simple})))
  have mj : Measurable fun z : (Curve × Curve) × (Curve × Curve) => z.2.1.join z.2.2 := CurveMeas.measurable_join.comp measurable_snd
  have mCh : MeasurableSet Ch := (m0.preimage (by fun_prop)).inter ((measurableSet_eq_fun (mb.comp mj) measurable_snd).inter
    (((meas_finish (G.W_closed _)).preimage (by fun_prop)).inter
      (((meas_miss (N10_9Fin.isOpen_near _ _).isClosed_compl).preimage (by fun_prop)).inter (N4_5I.measurableSet_simple.preimage mj))))
  refine ⟨⟨back (Φ.W Φ.a), Ch, mb, mCh⟩, fun _ => ⟨fun _ => rfl, fun w q m h => h.2.1, fun w q m h => ⟨h.2.2.1, fun x hx => ?_, h.2.2.2.2⟩,
    fun y c hy hc w => ?_, fun y c hs w h => (dn (y, c) hs h.1).2⟩⟩
  · by_contra h1; exact disjoint_left.1 h.2.2.2.1 hx h1
  · obtain ⟨t, w', h1, h2, h3⟩ := all_times G hy hc
    have ic : InjOn c.run I := simple_chord ((test_iff G.val hy).1 hc).1
    have cr := N11_3Fin.run_cont c
    have w1 : w' Φ.a < 1 - w' Φ.b := by have := h3 Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this
    obtain ⟨-, e2, -, e4, -⟩ := test_pieces G h1 w1
    have E := (h1 Φ.a).at_
    rw [show dir Φ.i Φ.a c.run = c.run from dir_A _ _] at E
    have E' := (h1 Φ.b).at_
    have hβ := flip_mem E'.memθ
    have le : w' Φ.a < 1 - t Φ.b := by linarith [E'.le.2]
    have jn : (Φ.cross c).join (Φ.arc c) = seg c.run (t Φ.a) (1 - t Φ.b) := by
      rw [e2, e4]; exact seg_join' cr E.memθ hβ ⟨E.le.2, le.le⟩
    refine ⟨up (y, c) ⟨hy, hc⟩, ?_, ?_, ?_, ?_⟩
    · show back (Φ.W Φ.a) ((Φ.cross c).join (Φ.arc c)) = (Φ.cross c, Φ.arc c)
      have h5 : (seg c.run (t Φ.a) (1 - t Φ.b)).through (Φ.W Φ.a) = seg c.run (t Φ.a) (w' Φ.a) :=
        hit_up cr E.memθ hβ ⟨E.le.2, le.le⟩ (G.W_closed _) (fun u hu _ h => E.w_off u hu h) E.at_w
      unfold back
      rw [jn, h5, rest_up cr E.memθ hβ ⟨E.le.2, le.le⟩, e2, e4]
    · show (Φ.cross c).finish ∈ Φ.W Φ.a
      rw [e2, (seg_ends cr E.memθ E.mem).2]; exact E.at_w
    · show Disjoint (Φ.cross c).trace (Zn Φ Φ.a)ᶜ
      rw [e2, disjoint_left]
      rintro q hq h
      obtain ⟨u, hu, rfl⟩ := (seg_mem cr E.memθ E.mem E.le.2).1 hq
      exact h (E.near u ⟨E.memθ.1.trans hu.1, hu.2⟩)
    · show ((Φ.cross c).join (Φ.arc c)).Simple
      rw [jn]; exact simple_part ic cr E.memθ hβ (lt_of_le_of_lt E.le.2 le)

/-- **Records which match begin with the same crossing.** -/
theorem near_of_good {Q : JoinData} (G : Geo Φ) (H : Good Q Φ) {R : ℝ} (hR : 40 * Φ.L ≤ R) : JoinNear Q Φ R := by
  rintro w w' r r' h h' ⟨-, z, t, hm, hi⟩
  rw [H.ps] at h h'
  have a := H.shape _ _ _ h
  have a' := H.shape _ _ _ h'
  have jr : ∀ r : Curve, (r.through (Φ.W Φ.a)).join (r.after (r.through (Φ.W Φ.a))) = r := fun r =>
    N11_4ProtectedStroke.join_through_after r (G.W_closed _)
  have sr : r.Simple := by have := a.2.2; rwa [jr] at this
  have sr' : r'.Simple := by have := a'.2.2; rwa [jr] at this
  rw [H.ps, H.ps]
  have om : OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) r r' := by
    have h1 := (hm Φ.a).1 Φ.s Φ.i
    cases hj : Φ.i
    · rw [hj] at hi h1
      obtain ⟨-, e1, -, e2⟩ := hi
      have h2 := orderedMatch_rev (e1 ▸ N14_1.simple_rev sr : ((WalkSide Φ.s z.1).2.rev).Simple)
        (e2 ▸ N14_1.simple_rev sr' : ((WalkSide Φ.s t.1).2.rev).Simple) h1
      rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve, ← e1, ← e2] at h2
      exact h2
    · rw [hj] at hi h1
      obtain ⟨-, e1, e2⟩ := hi
      rw [e1, e2]; exact h1
  exact split_match (G.W_closed _) a.1 a'.1 (a.2.1.trans (near_mono (by linarith))) om

end IGBlueprint.Lib.N11_4Sdj

end
