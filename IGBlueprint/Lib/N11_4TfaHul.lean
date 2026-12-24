import IGBlueprint.Lib.N11_4TfaShd
import IGBlueprint.Lib.N10_9CtFinFlat
import IGBlueprint.Lib.N10_9FinWn
import IGBlueprint.Lib.N11_4SdpLnc
import IGBlueprint.Lib.N5_2FinN

/-! # Node 11.4, the third gate: the hull in the coordinates of the shields

`core0 J`: what lies behind the cuts, a set which does not depend on the height. `core0_closed`, `core0_conn`, `core0_lev`: it is closed, connected as soon as
a way exists for each shield, and lies up to the level `4L`. `hull_eq`: the hull in the picture. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

variable (J : Junction)

/-- **A set which is a star about the end is connected.** -/
theorem star_conn {S : Set Sph} (h : ∀ p ∈ S, p ≠ farPt J ∧ ∀ r ∈ Ico (0 : ℝ) 1, J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ S) (_h0 : endPt J ∈ S) :
    IsPreconnected S := by
  refine isPreconnected_of_forall (endPt J) fun p hp => ?_
  obtain ⟨h1, h2⟩ := h p hp
  set f : ℝ → Sph := fun r => J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) with hf
  have hc : Continuous f := (N11_4Rfl.turn_cont J.e).comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const))
  have e1 : f 1 = p := by
    show J.e.turn (pt (((1 : ℝ) : ℂ) * _)) = p
    rw [Complex.ofReal_one, one_mul, ← turn_pt J h1, turn_turn]
  have e0 : f 0 = endPt J := by
    show J.e.turn (pt (((0 : ℝ) : ℂ) * _)) = _
    rw [Complex.ofReal_zero, zero_mul]; rfl
  refine ⟨f '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, e0⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, e1⟩, isPreconnected_Icc.image _ hc.continuousOn⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.2.eq_or_lt with rfl | h
  · rw [e1]; exact hp
  · exact h2 r ⟨hr.1, h⟩

theorem rad_shrink (p : Sph) {r : ℝ} (hr : 0 ≤ r) : rad J (J.e.turn (pt ((r : ℂ) * value (J.e.turn p)))) = r * rad J p ∧
    J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ≠ farPt J := by
  constructor
  · unfold rad
    rw [turn_turn]
    show ‖(r : ℂ) * _‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  · rw [Ne, ← turn_pole_iff, turn_turn]; exact OnePoint.coe_ne_infty _

theorem cl_shrink {p : Sph} (hp : p ∈ closure half) (hf : p ≠ farPt J) {r : ℝ} (hr : 0 ≤ r) : J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ closure half := by
  have hm : ∀ q ∈ closure half, J.e.turn q ∈ closure half := fun q hq => by
    cases J.e
    · exact hq
    · exact N3_2.mapsTo_exchange hq
  refine hm _ (N6_1.pt_mem_closure_half' ?_)
  have h1 := hm p hp
  rw [turn_pt J hf] at h1
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg hr (N11_4.im_nonneg_of_mem_closure_half h1)

theorem turn_ray_iff (e : End) (t : Side) : ∃ t' : Side, ∀ p, e.turn p ∈ closure t'.physicalRay ↔ p ∈ closure t.physicalRay := by
  cases e
  · exact ⟨t, fun p => Iff.rfl⟩
  · exact ⟨t.opp, fun p => N11_4Sdp.ray_exch t⟩

theorem ray_shrink {t : Side} {p : Sph} (hp : p ∈ closure t.physicalRay) (hf : p ≠ farPt J) {r : ℝ} (hr : 0 ≤ r) :
    J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ closure t.physicalRay := by
  obtain ⟨t', ht⟩ := turn_ray_iff J.e t
  rw [← ht, turn_turn]
  have h1 := (ht p).2 hp
  rw [turn_pt J hf] at h1
  rcases N14_1.closure_physicalRay t' h1 with h2 | ⟨x, hx, h2⟩
  · exact absurd h2 (OnePoint.coe_ne_infty _)
  · have h3 : value (J.e.turn p) = (x : ℂ) := (OnePoint.coe_injective h2).symm
    rcases hr.eq_or_lt with rfl | h0
    · rw [Complex.ofReal_zero, zero_mul]; exact N14_1.zero_mem_closure_ray t'
    · have h4 : pt ((r : ℂ) * value (J.e.turn p)) = realPt (r * x) := by
        rw [h3, ← Complex.ofReal_mul]; rfl
      rw [h4]
      rcases (show 0 ≤ t'.sign * x from hx).eq_or_lt with h5 | h5
      · have : x = 0 := by cases t' <;> simp [Side.sign] at h5 <;> linarith
        rw [this, mul_zero]; exact N14_1.zero_mem_closure_ray t'
      · exact subset_closure ⟨_, show r * x ∈ t'.ray by cases t' <;> simp [Side.sign, Side.ray] at h5 ⊢ <;> nlinarith, rfl⟩

/-- The levels near the end which the hull holds. -/
def low0 : Set Sph := closure (J.e.near (8 * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L))

/-- **What lies behind the cuts, in the closed half plane.** -/
def core0 : Set Sph := low0 J ∩ closure half ∪ ⋃ t, hid J t

variable {J}

theorem near_closure {d : ℝ} {p : Sph} (h : p ∈ closure (J.e.near d)) (hL : 0 < J.L) : p ≠ farPt J ∧ rad J p ≤ Real.exp (-d) := by
  have e : (-d / J.L) * J.L = -d := div_mul_cancel₀ _ hL.ne'
  have h1 : J.e.near d ⊆ cap J (-d / J.L) := fun q hq => by
    have := (mem_near J).1 hq
    exact ⟨this.1, by rw [e]; exact this.2.le⟩
  have := closure_minimal h1 (cap_closed J _) h
  exact ⟨this.1, e ▸ this.2⟩

theorem low_star (hL : 0 < J.L) : ∀ p ∈ low0 J ∩ closure half, p ≠ farPt J ∧
    ∀ r ∈ Ico (0 : ℝ) 1, J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ low0 J ∩ closure half := fun p hp => by
  obtain ⟨h1, h2⟩ := near_closure hp.1 hL
  refine ⟨h1, fun r hr => ⟨subset_closure ((mem_near J).2 ⟨(rad_shrink J p hr.1).2, ?_⟩), cl_shrink J hp.2 h1 hr.1⟩⟩
  rw [(rad_shrink J p hr.1).1]
  have := norm_nonneg (value (J.e.turn p))
  have h0 := Real.exp_pos (-(8 * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L))
  have h3 : r * rad J p ≤ r * Real.exp (-(8 * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)) := mul_le_mul_of_nonneg_left h2 hr.1
  nlinarith [hr.2]

theorem hid_star (hL : 0 < J.L) {t : Side} : ∀ p ∈ closure t.physicalRay ∩ closure (lev J 0), p ≠ farPt J ∧
    ∀ r ∈ Ico (0 : ℝ) 1, J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ closure t.physicalRay ∩ closure (lev J 0) := fun p hp => by
  obtain ⟨h1, h2⟩ := near_closure hp.2 hL
  refine ⟨h1, fun r hr => ⟨ray_shrink J hp.1 h1 hr.1, subset_closure ((mem_near J).2 ⟨(rad_shrink J p hr.1).2, ?_⟩)⟩⟩
  rw [(rad_shrink J p hr.1).1]
  have h0 := Real.exp_pos (-(-(0 * J.L)))
  have h3 : r * rad J p ≤ r * Real.exp (-(-(0 * J.L))) := mul_le_mul_of_nonneg_left h2 hr.1
  nlinarith [hr.2]

theorem end_ray (e : End) (t : Side) : e.turn (pt 0) ∈ closure t.physicalRay := by
  cases e
  · exact N14_1.zero_mem_closure_ray t
  · show exchange (pt 0) ∈ _
    rw [N17_2Ends.exchange_pt_zero]; exact N14_1.pole_mem_closure_ray t

theorem end_cl (e : End) : e.turn (pt 0) ∈ closure half := by
  cases e
  · exact N11_4.zero_mem_closure_half
  · show exchange (pt 0) ∈ _
    rw [N17_2Ends.exchange_pt_zero]; exact N4_5.pole_mem_closure_half

theorem end_hid (t : Side) (hw : J.e.wallValue (J.p.wall t) ≠ 0 → ∃ r, Way (J.A.edge J.h t) J.e r) : endPt J ∈ hid J t := by
  unfold hid
  split_ifs with h
  · exact ⟨end_ray _ _, subset_closure (N11_4Rfl.end_near _ _)⟩
  · obtain ⟨r, hr⟩ := hw h
    refine Or.inr (subset_closure (mem_biUnion hr ?_))
    exact ⟨1, I1, hr.2.2.1⟩

/-- A way which starts in the middle of the gate. -/
def Go (J : Junction) (t : Side) : Prop := ∃ r, Way (J.A.edge J.h t) J.e r ∧ r.start ∈ (J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1}

theorem gate_compact (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) :
    IsCompact ((J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1}) := by
  have hP := (hJ.valid.2.1 J.h t h).1
  refine IsCompact.image_of_continuousOn ?_ (hP.1.mono fun _ h => h.1)
  exact frame_compact.inter_right ((isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))

theorem hid_closed (hJ : J.OK) (t : Side) : IsClosed (hid J t) := by
  unfold hid
  split_ifs with h
  · exact isClosed_closure.inter isClosed_closure
  · exact (gate_compact hJ h).isClosed.union isClosed_closure

theorem hid_conn (hJ : J.OK) (t : Side) (hw : J.e.wallValue (J.p.wall t) ≠ 0 → Go J t) : IsPreconnected (hid J t) := by
  have h0 := end_hid t fun h => (hw h).imp fun _ h => h.1
  unfold hid at h0 ⊢
  split_ifs at h0 ⊢ with h
  · exact star_conn J (hid_star hJ.pos) h0
  · obtain ⟨r, hr, hs⟩ := hw h
    have hP := (hJ.valid.2.1 J.h t h).1
    have h1 : IsPreconnected ((J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1}) := by
      have hc : Convex ℝ {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} := by
        intro z hz w hw a b ha hb hab
        obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4, z5⟩ := hz
        obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4, w5⟩ := hw
        rw [abs_le] at z3 z5 w3 w5
        have e1 : (a • z + b • w).re = 0 := by simp [z4, w4]
        have e2 : (a • z + b • w).im = a * z.im + b * w.im := by simp
        have e3 : |(a • z + b • w).im| ≤ 1 := by rw [e2, abs_le]; constructor <;> nlinarith
        exact ⟨⟨⟨by rw [e1]; norm_num, by rw [e1]; norm_num⟩, e3.trans (by norm_num)⟩, e1, e3⟩
      exact hc.isPreconnected.image _ (hP.1.mono fun _ h => h.1)
    have h2 : IsPreconnected (⋃ r ∈ {r | Way (J.A.edge J.h t) J.e r}, r.trace) := by
      refine isPreconnected_of_forall (endPt J) fun p hp => ?_
      obtain ⟨r, hr, hpr⟩ := mem_iUnion₂.1 hp
      exact ⟨r.trace, subset_biUnion_of_mem (u := Curve.trace) (show r ∈ {r | Way (J.A.edge J.h t) J.e r} from hr), ⟨1, I1, hr.2.2.1⟩, hpr, isPreconnected_Icc.image _ (N11_3Fin.run_cont r)⟩
    exact h1.union _ hs (subset_closure (mem_biUnion hr ⟨0, I0, rfl⟩)) h2.closure

theorem hid_sub (hJ : J.OK) (t : Side) : hid J t ⊆ closure half := by
  unfold hid
  split_ifs with h
  · exact fun p hp => N5_2Fin.ray_closure_half t hp.1
  · refine union_subset ?_ (closure_minimal (iUnion₂_subset fun r hr => hr.1) isClosed_closure)
    exact (image_mono fun z hz => hz.1).trans ((hJ.valid.2.1 J.h t h).1.2.2.trans subset_closure)

theorem way_near (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) {r : Curve} (hr : Way (J.A.edge J.h t) J.e r) : r.trace ⊆ lev J 4 := fun _ hp =>
  N11_4Rdn.follows_near (hJ.models.edgeThrough J.h t h).banks hr.2.2.2.1 hr.1 hp

theorem hid_cap (hJ : J.OK) (t : Side) : hid J t ⊆ cap J 4 := by
  have hL := hJ.pos
  unfold hid
  split_ifs with h
  · refine fun p hp => ?_
    have h1 := near_closure hp.2 hL
    refine ⟨h1.1, h1.2.trans (Real.exp_le_exp.2 ?_)⟩
    linarith
  · refine union_subset ?_ (closure_minimal (iUnion₂_subset fun r hr => (way_near hJ h hr).trans (lev_cap J 4)) (cap_closed J 4))
    refine (image_mono fun z hz => hz.1).trans (((hJ.valid.2.1 J.h t h).2.1.trans (band_sub J.e ?_)).trans (lev_cap J 4))
    linarith

theorem core0_closed (hJ : J.OK) : IsClosed (core0 J) :=
  (isClosed_closure.inter isClosed_closure).union (isClosed_iUnion_of_finite fun t => hid_closed hJ t)

theorem end_core0 : endPt J ∈ core0 J := Or.inl ⟨subset_closure (N11_4Rfl.end_near _ _), end_cl _⟩

theorem core0_conn (hJ : J.OK) (hw : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Go J t) : IsPreconnected (core0 J) := by
  have h0 : endPt J ∈ low0 J ∩ closure half := ⟨subset_closure (N11_4Rfl.end_near _ _), end_cl _⟩
  have h1 := fun t => end_hid t fun h => (hw t h).imp fun _ h => h.1
  exact (star_conn J (low_star hJ.pos) h0).union _ h0 (mem_iUnion.2 ⟨.left, h1 .left⟩)
    (isPreconnected_iUnion ⟨endPt J, mem_iInter.2 h1⟩ fun t => hid_conn hJ t (hw t))

theorem core0_sub (hJ : J.OK) : core0 J ⊆ closure half := union_subset inter_subset_right (iUnion_subset fun t => hid_sub hJ t)

theorem low_cap (hJ : J.OK) : low0 J ⊆ cap J 4 := fun p hp => by
  have hL := hJ.pos
  have h1 := near_closure hp hL
  have h : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  exact ⟨h1.1, h1.2.trans (Real.exp_le_exp.2 (by nlinarith))⟩

theorem core0_lev (hJ : J.OK) : core0 J ⊆ lev J 5 :=
  (union_subset (inter_subset_left.trans (low_cap hJ)) (iUnion_subset fun t => hid_cap hJ t)).trans (cap_lev hJ.pos (by norm_num))

/-! ### The hull in the picture -/

theorem up_homeo (J : Junction) (D : ℝ) : ∃ H : Sph ≃ₜ Sph, ∀ p, H p = up J D p :=
  ⟨⟨⟨up J D, dn J D, dn_up J D, up_dn J D⟩, N17_2Rev.continuous_dilation (Real.exp_pos _), N17_2Rev.continuous_dilation (Real.exp_pos _)⟩, fun _ => rfl⟩

theorem up_closure (J : Junction) (D : ℝ) (A : Set Sph) : up J D '' closure A = closure (up J D '' A) := by
  obtain ⟨H, h⟩ := up_homeo J D
  have e : (up J D : Sph → Sph) = H := funext fun p => (h p).symm
  rw [e]; exact H.image_closure A

theorem up_near_eq (J : Junction) (D d : ℝ) : up J D '' J.e.near d = J.e.near (d + J.deep D) := by
  ext p
  rw [mem_up, dn_near]

theorem up_ray (J : Junction) (D : ℝ) (t : Side) (p : Sph) : up J D p ∈ closure t.physicalRay ↔ p ∈ closure t.physicalRay := by
  have e : up J D = N10_9Fin.dl (-(J.e.sign * J.deep D)) := by unfold up N10_9Fin.dl; rw [neg_neg]
  rw [e]; exact N10_9Fin.dl_ray

/-- **The hull in the picture.** -/
theorem hull_eq (D : ℝ) : hull J .redraw D = up J D '' (low0 J ∪ ⋃ t, hid J t) := by
  rw [image_union, image_iUnion]
  refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun t => ?_)
  · unfold low0
    rw [up_closure, up_near_eq]
    congr 2
    unfold Junction.deep; ring
  · unfold behind hid
    split_ifs with h
    · rw [flank_none h]
      have e : up J D '' closure (lev J 0) = closure (J.e.near (J.deep D)) := by
        unfold lev
        rw [up_closure, up_near_eq, zero_mul, neg_zero, zero_add]
      ext p
      rw [mem_up, ← e]
      show _ ↔ dn J D p ∈ closure t.physicalRay ∧ dn J D p ∈ closure (lev J 0)
      rw [← up_ray J D t, up_dn, ← mem_up (A := closure (lev J 0))]
      rfl
    · rw [flank_some h]; rfl

end IGBlueprint.Lib.N11_4Tfa
