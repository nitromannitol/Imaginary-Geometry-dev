import IGBlueprint.Lib.N62_6FinQRc
import IGBlueprint.Lib.N62_6FinQRd
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N62_3FinMir
import IGBlueprint.Lib.N60_1FinRun

/-!
# Node 62.6, the mirror: the mirrored arrival

`mirA a`: the arrival with the mirrored data, seed and field, and the opposite angle. When its stem is the mirrored stem and both land regularly, its right
side is the left side of `a`: `fits_mir`, `local_mir`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_flip mirror_realPt sym_mirror)
open IGBlueprint.Lib.N63_6Fin (mst mem_mst mst_valid flip_shift)
open IGBlueprint.Lib.N62_3Fin (hp_of corners_mir corners_unique mark_mir mir_chart mir_hp hydro_flip)

attribute [-instance] curveTopology

theorem trn_closure (y : ℝ) : MapsTo (translate (y : ℂ)) (closure half) (closure half) := by
  refine MapsTo.closure (fun p hp => ?_) (N5_2.continuous_translate _)
  obtain ⟨z, hz, rfl⟩ := hp
  exact ⟨z + y, (N27_3K4.add_mem y).2 hz, rfl⟩

theorem base_closure (r : ℝ) : EndChart.base r ⊆ closure half := by
  refine (image_closure_subset_closure_image OnePoint.continuous_coe).trans (closure_mono (image_mono inter_subset_left))

/-- The mirrored arrival. -/
def mirA (a : Arrival) : Arrival := ⟨a.k, -a.θ, mst a.b, -star a.z, flip a.h⟩

variable {a : Arrival}

theorem mirA_field (a : Arrival) : (mirA a).angleField = flip a.angleField := by
  show shift (flip a.h) (-a.θ * chi a.k) = flip (shift a.h (a.θ * chi a.k))
  rw [flip_shift, neg_mul]

theorem mirA_x (hs : (mirA a).stem = a.stem.map mirror) : (mirA a).x = -a.x := by
  show (value (mirA a).stem.finish).re = -(value a.stem.finish).re
  rw [hs, sym_mirror.finish, N44_2Fin.value_mirror]

theorem mirA_c (hs : (mirA a).stem = a.stem.map mirror) : (mirA a).c = -a.c := by
  show -a.b.value (-(mirA a).x) + -a.θ * chi a.k = -(a.b.value a.x + a.θ * chi a.k)
  rw [mirA_x hs, neg_neg]; ring

theorem mirA_changes (hs : (mirA a).stem = a.stem.map mirror) : (mirA a).x ∈ (mirA a).b.changes ↔ a.x ∈ a.b.changes := by
  show (mirA a).x ∈ (mst a.b).changes ↔ _
  rw [mem_mst, mirA_x hs, neg_neg]

/-- **A joint and the mirror.** -/
theorem through_mir {A C Y : Curve} (h : throughJoint A C Y) : throughJoint (A.map mirror) (C.map mirror) (Y.map mirror) := by
  have hm : ∀ c : Curve, ContinuousOn mirror c.trace := fun c => N3_2.continuous_mirror.continuousOn
  have hp : ∀ (c : Curve) {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → (c.part p q).map mirror = (c.map mirror).part p q := fun c p q h0 h1 h2 => by
    rw [N60_4Fin.part_map h0 h1 h2 (hm c)]
    unfold Curve.part
    congr 1; funext s
    exact (sym_mirror.run c _).symm
  obtain ⟨h1, t, ht, v, hv, h2⟩ := h
  refine ⟨by rw [sym_mirror.finish, sym_mirror.start, h1], t, ht, v, hv, ?_⟩
  have h3 := N60_1Fin.subarc_map h2 (hm Y)
  rwa [N44_2Fin.map_joinM (by rw [N1_1J.part_finish, N1_1J.part_start]; exact h1), hp A ht.1.le ht.2.le le_rfl, hp C le_rfl hv.1.le hv.2.le] at h3

/-- The arrival and its mirror image have landed. -/
structure Both (a : Arrival) : Prop where
  hz : a.z ∈ IGBlueprint.H
  stem : (mirA a).stem = a.stem.map mirror
  land : a.landed
  land' : (mirA a).landed
  cor : a.atCorners a.corners.1 a.corners.2

namespace Both

variable (B : Both a)
include B

theorem hp : N62_3Fin.Hp a.stem := hp_of B.hz B.land B.cor.2.1

theorem corners' : (mirA a).corners.1 = -a.corners.2 ∧ (mirA a).corners.2 = -a.corners.1 := by
  have h4 := corners_mir B.hz B.stem B.land (mirA_x B.stem) B.cor
  exact corners_unique (Classical.epsilon_spec (p := fun p : ℝ × ℝ => (mirA a).atCorners p.1 p.2) ⟨(_, _), h4⟩) h4

theorem port' (s : Side) : (mirA a).port s = -a.port s.opp := by
  cases s
  · exact B.corners'.1
  · exact B.corners'.2

theorem width' : (mirA a).width = a.width := by
  unfold Arrival.width; rw [B.corners'.1, B.corners'.2]; ring

theorem unz : (mirA a).unzipped = flip a.unzipped := by
  unfold Arrival.unzipped
  rw [mirA_field, B.stem]; exact hydro_flip B.hp _ _

theorem view : N62_7Fin.viewed flip (mirA a) .right = N62_7Fin.viewed flip a .left := by
  show moveField hWin (((mirA a).port .right : ℝ) : ℂ) 0 (mirA a).unzipped = flip (moveField hWin ((a.port .left : ℝ) : ℂ) 0 a.unzipped)
  rw [B.unz, B.port']; exact move_flip _ _

theorem reg' (h : a.regularHit) : (mirA a).regularHit := ⟨B.land', fun h1 => h.2 ((mirA_changes B.stem).1 h1)⟩

theorem idx (h : a.regularHit) (J : a.jumpLaw) (J' : (mirA a).jumpLaw) : (mirA a).index = 1 - a.index := by
  refine (J'.2.1 _ ?_).symm
  refine mark_mir (d := 0) B.hz B.stem rfl ?_ (mirA_x B.stem) (B.reg' h) (by rw [mirA_c B.stem, zero_sub]) (fun s => ?_) J.1
  · rw [mirA_field, N25_2Pin.shift_zero]
  · unfold arriveHeight
    cases s <;> (simp only [Side.select, Side.opp]; push_cast; ring)

theorem shiftL (h : a.regularHit) (J : a.jumpLaw) (J' : (mirA a).jumpLaw) : (mirA a).cornerShift .right = -a.cornerShift .left := by
  unfold Arrival.cornerShift
  rw [B.idx h J J']
  show -(1:ℝ) * lam a.k - (-lam a.k + ((1 - a.index : ℤ) : ℝ) * period a.k) = -(-(-1:ℝ) * lam a.k - (lam a.k - period a.k + a.index * period a.k))
  push_cast; ring

theorem weight (h : a.regularHit) (J : a.jumpLaw) (J' : (mirA a).jumpLaw) : (mirA a).forwardWeight .right = a.forwardWeight .left := by
  unfold Arrival.forwardWeight
  rw [B.shiftL h J J', mirA_c B.stem]
  show (1:ℝ) * (-a.c + -a.cornerShift .left) / lam a.k - 1 = (-1:ℝ) * (a.c + a.cornerShift .left) / lam a.k - 1
  congr 2; ring

/-- **The place of the right side.** -/
theorem place' {w : Sph} (hw : w ∈ closure half) : (mirA a).place .right w = mirror (a.place .left w) := by
  show (mirA a).stem.hydroChart (translate ((mirA a).port .right : ℝ) w) = mirror (a.stem.hydroChart (translate (a.port .left : ℝ) (mirror w)))
  have h1 : translate ((mirA a).port .right : ℝ) w ∈ closure half := trn_closure _ hw
  rw [B.stem, mir_chart B.hp h1, B.port']
  show mirror (a.stem.hydroChart (mirror (translate _ w))) = _
  congr 2
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show mirror (pt (z + ((-a.port .left : ℝ) : ℂ))) = translate _ (mirror (pt z))
    rw [N1_1.mirror_pt, N1_1.mirror_pt]
    show _ = pt (-star z + ((a.port .left : ℝ) : ℂ))
    congr 1
    rw [star_add, show star ((-a.port .left : ℝ) : ℂ) = (starRingEnd ℂ) ((-a.port .left : ℝ) : ℂ) from rfl, Complex.conj_ofReal]; push_cast; ring

/-- **The hypotheses of the rule.** -/
theorem fits {b r : ℝ} {A C : HeldStage} {F' G' : EndChart} {Q Q' : ℕ → ℝ} (J' : (mirA a).jumpLaw) (hQ : ∀ n, Q' n = -Q n)
    (hf : fitsJoint flip a .left b r A C F' G' Q) : fitsJoint flip (mirA a) .right b r A C F' G' Q' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hf
  have ew := B.weight f1 f2 J'
  have ev : shift (N62_7Fin.viewed flip (mirA a) .right) ((Side.right).sign * (mirA a).cornerShift .right - b) =
      shift (N62_7Fin.viewed flip a .left) ((Side.left).sign * a.cornerShift .left - b) := by
    rw [B.view, B.shiftL f1 f2 J']
    congr 1
    show (1:ℝ) * -a.cornerShift .left - b = (-1:ℝ) * a.cornerShift .left - b
    ring
  refine ⟨B.reg' f1, J', f3, ?_, ?_, f6, ?_, f8, f9, f10, ?_, ?_, ?_⟩
  · rw [ew]; exact f4
  · rw [ew]; exact f5
  · rw [ew]; exact f7
  · rw [ev, B.width']; exact f11
  · rw [ev]; exact f12
  · refine f13.trans (closure_mono fun x hx => ⟨hx.1, ?_⟩)
    obtain ⟨_, ⟨n, rfl⟩, h2⟩ := hx.2
    have h2 : realPt (Q n) = a.place .left (realPt (-a.width - x)) := h2
    refine ⟨Q' n, ⟨n, rfl⟩, ?_⟩
    show realPt (Q' n) = (mirA a).place .right (realPt (-(mirA a).width - x))
    rw [B.width', B.place' (real_closure _), ← h2, mirror_realPt, hQ]

theorem cont_place : ContinuousOn (a.place .left) (closure half) := by
  refine B.hp.hy.hydro.1.2.comp ((N5_2.continuous_translate _).comp N3_2.continuous_mirror).continuousOn fun w hw => ?_
  exact trn_closure _ (N3_2.mapsTo_mirror hw)

/-- An arc read in a chart, seen from the two sides. -/
theorem arc {X : Curve} {F : EndChart} {r : ℝ} (hX : X.trace ⊆ F.f '' EndChart.base r) (hc : ContinuousOn F.f (EndChart.base r)) (hi : InjOn F.f (EndChart.base r))
    {T : SphereMap} (hT : Continuous T) (hT' : MapsTo T (closure half) (closure half)) :
    X.map ((mirA a).place .right ∘ T ∘ F.inv r) = (X.map (a.place .left ∘ T ∘ F.inv r)).map mirror := by
  have hK : IsCompact (F.f '' EndChart.base r) := (base_compact r).image_of_continuousOn hc
  have hm : MapsTo (F.inv r) (F.f '' EndChart.base r) (closure half) := by
    rintro _ ⟨p, hp, rfl⟩; rw [inv_of hi hp]; exact base_closure r hp
  have h1 : ContinuousOn (a.place .left ∘ T ∘ F.inv r) (F.f '' EndChart.base r) :=
    B.cont_place.comp (hT.comp_continuousOn (cont_inv hc hi)) fun p hp => hT' (hm hp)
  rw [N17_2Chart.map_map hK isCompact_univ hX h1 (mapsTo_univ _ _) N3_2.continuous_mirror.continuousOn]
  exact N17_2Chart.map_congr hX fun p hp => B.place' (hT' (hm hp))

/-- **The conclusion of the rule.** -/
theorem loc {b r : ℝ} {A C : HeldStage} {F' G' : EndChart} {Q : ℕ → ℝ} (J' : (mirA a).jumpLaw)
    (hL : ∀ (n : ℤ) (y : ℚ), (mst a.b).line a.k (-(y:ℝ)) (-(a.θ + (lam a.k - arriveHeight a.k n .left + b)/chi a.k)) (flip a.h) =
      (a.b.line a.k y (a.θ + (lam a.k - arriveHeight a.k n .left + b)/chi a.k) a.h).map mirror)
    (hf : fitsJoint flip a .left b r A C F' G' Q) (h : localWitness (mirA a) .right b r A C F' G') : localWitness a .left b r A C F' G' := by
  obtain ⟨f1, f2, -, -, -, -, -, -, f9, f10, -, -, -⟩ := hf
  obtain ⟨t, ht, v, hv, h1, h2, h3⟩ := h
  refine ⟨t, ht, v, hv, h1, h2, fun ε hε => ?_⟩
  obtain ⟨y, hy, hyd, hj⟩ := h3 ε hε
  have e1 := B.arc (F := F') h1.1 f9.2.2.1 f9.2.2.2.1 (N5_2.continuous_translate ((-a.width : ℝ) : ℂ)) (trn_closure _)
  have e2 := B.arc (F := G') h2.1 f10.2.2.1 f10.2.2.2.1 (T := id) continuous_id (mapsTo_id _)
  have ew : translate (-((mirA a).width : ℂ)) = translate ((-a.width : ℝ) : ℂ) := by rw [B.width']; push_cast; rfl
  have ep : probe (mirA a) .right b y = (probe a .left b ((-y : ℚ) : ℝ)).map mirror := by
    have h4 := hL a.index (-y)
    have e3 : (mirA a).cornerShift .right - (Side.right).sign * b = -(lam a.k - arriveHeight a.k a.index .left + b) := by
      rw [B.shiftL f1 f2 J']
      show -(-(-1:ℝ) * lam a.k - arriveHeight a.k a.index .left) - 1 * b = _
      ring
    have e4 : a.cornerShift .left - (Side.left).sign * b = lam a.k - arriveHeight a.k a.index .left + b := by
      show -(-1:ℝ) * lam a.k - arriveHeight a.k a.index .left - (-1:ℝ) * b = _
      ring
    unfold probe
    dsimp only
    rw [e3, e4, ← h4]
    show (mst a.b).line a.k y (-a.θ + _ / chi a.k) (flip a.h) = _
    congr 1
    · push_cast; ring
    · ring
  refine ⟨-y, ?_, ?_, ?_⟩
  · have h5 : (1:ℝ) * ((mirA a).x - y) ∈ Ioo 0 ε := hy
    rw [mirA_x B.stem] at h5
    show (-1:ℝ) * (a.x - ((-y : ℚ) : ℝ)) ∈ Ioo 0 ε
    convert h5 using 1; push_cast; ring
  · intro h5
    refine hyd ?_
    show (y:ℝ) ∈ (mst a.b).changes
    rw [mem_mst]
    push_cast at h5; exact h5
  · have h6 := through_mir hj
    rw [ep, sym_mirror.map_map] at h6
    rw [ew] at h6
    have e1' : (A.X.path.part t 1).map ((mirA a).place .right ∘ translate ((-a.width : ℝ) : ℂ) ∘ F'.inv r) = _ := e1
    have e2' : (C.X.path.part 0 v).map ((mirA a).place .right ∘ G'.inv r) = ((C.X.path.part 0 v).map (a.place .left ∘ G'.inv r)).map mirror := e2
    rw [e1', e2', sym_mirror.map_map, sym_mirror.map_map] at h6
    have e5 : translate (-(a.width : ℂ)) = translate ((-a.width : ℝ) : ℂ) := by push_cast; rfl
    rw [e5]; exact h6

end Both

end IGBlueprint.Lib.N62_6Fin
