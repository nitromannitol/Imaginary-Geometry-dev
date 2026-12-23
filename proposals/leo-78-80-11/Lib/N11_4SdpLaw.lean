import IGBlueprint.Lib.N11_4SdpChd
import IGBlueprint.Lib.N11_4RdpLaw
import IGBlueprint.Lib.S2_N11_4Front
import IGBlueprint.Lib.N11_4CrlDep

/-!
# Node 11.4, the departure of a walk at a boxed end: the law of the fronts

`front_rec`: crossing and first part of a walk, read from the record of the front in the coordinates of the box. `boxed_law`: their law is
the picture of the law of the fronts of the first chord. `meets_of_law`: if it is not zero, the domain meets the box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Strokes IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4ProtectedStroke (meas_zoom zoom_cancel_neg zoom_neg_cancel cont_zoom)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y c : Curve} {n : ℕ} {B : ℝ} {μ : Measure Curve} {w : Wall} {φ : SphereMap} {V : Region}

/-! ### First hits and homeomorphic pictures -/

theorem seg_zoom (e : End) (h : ℝ) {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    zoomEnd e h (seg F a b) = seg (fun u => zm e h (F u)) a b := zseg e h hF ha hb

/-- The first hit in the picture. -/
theorem zoom_thr (e : End) (h : ℝ) {S W : Set Sph} (hS : IsClosed S) (hW : IsClosed W) (hSW : ∀ q, q ∈ W ↔ zm e h q ∈ S) {F : ℝ → Sph}
    (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : ∃ t ∈ I, (seg F a b).through W = seg F a t ∧
      (seg (fun u => zm e h (F u)) a b).through S = seg (fun u => zm e h (F u)) a t ∧ ∃ x ∈ I, t = a + (b - a) * x := by
  obtain ⟨x, hx, h1, h2, h3⟩ := seg_through hF ha hb hW
  have cG : ContinuousOn (fun u => zm e h (F u)) I := zcont e h hF
  refine ⟨a + (b - a) * x, mid_mem ha hb hx, h3, ?_, x, hx, rfl⟩
  rcases hx.2.lt_or_eq with h4 | h4
  · exact seg_through_eq cG ha hb hS hx (fun y hy hyx k => h1 y hy hyx ((hSW _).2 k)) ((hSW _).1 (h2 h4))
  · obtain ⟨x', hx', k1, k2, k3⟩ := seg_through cG ha hb hS
    rw [k3]
    rcases hx'.2.lt_or_eq with h5 | h5
    · exact absurd ((hSW _).2 (k2 h5)) (h1 x' hx' (h4 ▸ h5))
    · rw [h5, h4]

/-- The rest after a first hit. -/
theorem seg_rest {F : ℝ → Sph} (hF : ContinuousOn F I) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ I) :
    (seg F a b).after (seg F a (a + (b - a) * x)) = seg F (a + (b - a) * x) b := seg_after hF ha hb hx

/-! ### The front of a walk in the coordinates of the box -/

/-- Back from the coordinates of the box. -/
def unz (e : End) (h : ℝ) (r : BoxRecord) : Curve × Curve := (zoomEnd e (-h) r.1, zoomEnd e (-h) r.2.1.rev)

theorem meas_unz (e : End) (h : ℝ) : Measurable (unz e h) :=
  ((meas_zoom e (-h)).comp measurable_fst).prodMk ((meas_zoom e (-h)).comp (measurable_curveRev.comp measurable_snd.fst))

/-- The box, its gates in the strip, and the strand. -/
structure BoxOf (Φ : Strand A) (F : BoxData) : Prop where
  val : F.box.valid
  memV : ∀ q, q ∈ Φ.V Φ.a ↔ zm Φ.a (Φ.h Φ.a) q ∈ F.box.v
  memW : ∀ q, q ∈ Φ.W Φ.a ↔ zm Φ.a (Φ.h Φ.a) q ∈ F.box.w

/-- **Crossing and first part, read from the record of the front.** -/
theorem front_rec (H : Geo Φ) {F : BoxData} (hF : BoxOf Φ F) (c : Curve) :
    zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c) = F.box.toW (zoomEnd Φ.a (Φ.h Φ.a) c) ∧
      Φ.front c = unz Φ.a (Φ.h Φ.a) (rec0 F (F.box.toW (zoomEnd Φ.a (Φ.h Φ.a) c))) := by
  set e := Φ.a
  set h := Φ.h Φ.a
  have cr := N11_3Fin.run_cont c
  have hw : IsClosed F.box.w := N11_3Fin.w_closed hF.val
  have hv : IsClosed F.box.v := N11_3Fin.v_closed hF.val
  have ec : c = seg c.run 0 1 := seg_run c
  have zc : zoomEnd e h c = seg (fun u => zm e h (c.run u)) 0 1 := by conv_lhs => rw [ec]; exact seg_zoom e h cr I0 I1
  obtain ⟨T, hT, p1, p2, -⟩ := zoom_thr e h hw (H.W_closed e) hF.memW cr I0 I1
  have q1 : Φ.path c = seg c.run 0 T := by show c.through _ = _; rw [← p1, ← ec]
  have q2 : F.box.toW (zoomEnd e h c) = seg (fun u => zm e h (c.run u)) 0 T := by show (zoomEnd e h c).through _ = _; rw [zc]; exact p2
  have cG : ContinuousOn (fun u => zm e h (c.run u)) I := zcont e h cr
  obtain ⟨σ, hσ, r1, r2, x, hx, ex⟩ := zoom_thr e h hv (H.V_closed e) hF.memV cr hT I0
  have s1 : (Φ.path c).rev.through (Φ.V e) = seg c.run T σ := by rw [q1, seg_rev cr I0 hT]; exact r1
  have s2 : (F.box.toW (zoomEnd e h c)).rev.through F.box.v = seg (fun u => zm e h (c.run u)) T σ := by rw [q2, seg_rev cG I0 hT]; exact r2
  have back : ∀ {a b : ℝ}, a ∈ I → b ∈ I → zoomEnd e (-h) (seg (fun u => zm e h (c.run u)) a b) = seg c.run a b := fun ha hb => by
    rw [← seg_zoom e h cr ha hb, zoom_cancel_neg]
  have t1 : Φ.cross c = seg c.run σ T := by show ((Φ.path c).rev.through (Φ.V e)).rev = _; rw [s1, seg_rev cr hT hσ]
  have t2 : Φ.out c = seg c.run 0 σ := by
    show ((Φ.path c).rev.after ((Φ.path c).rev.through (Φ.V e))).rev = _
    rw [s1, q1, seg_rev cr I0 hT]
    have := seg_rest cr hT I0 hx
    rw [← ex] at this
    rw [this, seg_rev cr hσ I0]
  have k1 : F.box.crossing (zoomEnd e h c) = seg (fun u => zm e h (c.run u)) σ T := by
    show ((F.box.toW _).rev.through F.box.v).rev = _; rw [s2, seg_rev cG hT hσ]
  have k2 : F.box.toV (zoomEnd e h c) = seg (fun u => zm e h (c.run u)) 0 σ := by
    show ((F.box.toW _).rev.after (F.box.crossing _).rev).rev = _
    rw [k1, seg_rev cG hσ hT, q2, seg_rev cG I0 hT]
    have := seg_rest cG hT I0 hx
    rw [← ex] at this
    rw [this, seg_rev cG hσ I0]
  refine ⟨by rw [q1, q2, seg_zoom e h cr I0 hT], ?_⟩
  show (Φ.cross c, Φ.out c) = (zoomEnd e (-h) (F.box.crossing (F.box.toW (zoomEnd e h c))),
    zoomEnd e (-h) (F.box.toV (F.box.toW (zoomEnd e h c))).rev.rev)
  rw [N11_3Fin.crossing_toW hF.val, N11_3Fin.toV_toW hF.val, N14_1.rev_rev_curve, k1, k2, back hσ hT, back I0 hσ, t1, t2]

/-- The departure at a boxed end is the event of a front. -/
theorem dep_box (H : Geo Φ) (hF : BoxOf Φ Φ.F₀.F) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (y c : Curve) :
    Φ.Dep y c ↔ zoomEnd Φ.a (Φ.h Φ.a) c ∈ Φ.F₀.F.startEvent := by
  have e1 := (front_rec H hF c).1
  constructor
  · intro h
    show Φ.F₀.F.front (Φ.F₀.F.box.toW _)
    rw [← e1]; exact h.boxed hb
  · intro h
    have h1 : Φ.F₀.F.front (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c)) := by rw [e1]; exact h
    refine ⟨?_, fun _ => h1, fun h2 => absurd (act_box hb).1 (act_flat h2), fun h2 => ?_⟩
    · refine (hF.memW _).2 ?_
      have h2 := h1.2.1
      have cr := N11_3Fin.run_cont (Φ.path c)
      rw [seg_run (Φ.path c), seg_zoom _ _ cr I0 I1, (seg_ends (zcont _ _ cr) I0 I1).2] at h2
      exact h2
    · unfold N11_4Sde.Boxed at hb; rw [h2.1, ite_eq_right Bool.false_ne_true] at hb
      exact absurd h2.2 (not_lt.2 hb.le)

/-- The records of the fronts of a law of walks, back in the strip. -/
theorem law_rec (H : Geo Φ) (hF : BoxOf Φ Φ.F₀.F) {N : ℕ} {h : ℝ} (hv : Φ.F₀.F.valid N h) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (x y : Curve) :
    Φ.law₀ x y = (((((Φ.run x y).map (zoomEnd Φ.a (Φ.h Φ.a))).restrict Φ.F₀.F.startEvent).map Φ.F₀.F.box.toW).map (rec0 Φ.F₀.F)).map
      (unz Φ.a (Φ.h Φ.a)) := by
  have mz := meas_zoom Φ.a (Φ.h Φ.a)
  have m1 := meas_toW' hv
  have m2 := meas_rec0 hv
  have m3 := meas_unz Φ.a (Φ.h Φ.a)
  have e1 : {c | Φ.Dep y c} = zoomEnd Φ.a (Φ.h Φ.a) ⁻¹' Φ.F₀.F.startEvent := by ext c; exact dep_box H hF hb y c
  unfold Strand.law₀
  rw [e1, Measure.restrict_map mz (meas_start hv), Measure.map_map m1 mz, Measure.map_map m2 (m1.comp mz), Measure.map_map m3 (m2.comp (m1.comp mz))]
  exact congrArg (Measure.map · _) (funext fun c => (front_rec H hF c).2)

end IGBlueprint.Lib.N11_4Sdp
