import IGBlueprint.Lib.N11_4TgeSep
import IGBlueprint.Lib.N11_4TgeWal
import IGBlueprint.Lib.N11_4TgeTgt
import IGBlueprint.Lib.N11_4RdpAgr

/-! # Node 11.4, `HullStep`: what is seen before and what may follow

In base coordinates. `b ∈ KH J t` is a cut arc of the shield `t`, `a` a crossing of the middle box (in the frame of the box). `eb_near`: what `b` has before a visit of the hull lies within `-8L`;
`lb_off`: what may follow `b` is off `-6L`. `mid_far J z c v a`: from the tip of `a` to the far arc `c`, and what may follow `a`; it lies in `tgt J`. Then: the parts before are off the parts after. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl
open IGBlueprint.Lib.N11_4Tga (farC)
open IGBlueprint.Lib.N11_4R (Crosses)
open IGBlueprint.Lib.N11_4Sqg (inner outer)
open IGBlueprint.Lib.N11_4Tfa (rad farPt endPt mem_near)

local notation "I" => unitInterval

variable {J : Junction} {t : Side}

theorem two_of (y : Curve) (e : End) (m : ℝ) {r₁ r₂ : ℝ} (h1 : r₁ ∈ I) (h2 : r₂ ∈ I) (h : r₁ ≤ r₂) :
    ∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ ≤ x₂ ∧ dl e m (y.run x₁) = (movedTo e m y).run r₁ ∧ dl e m (y.run x₂) = (movedTo e m y).run r₂ := by
  obtain ⟨φ, f1, -, -, -, -, f6, f7⟩ := N11_1FinFin.clock_exists (F := fun x => dl e m (y.run x)) ((dl_cont e m).comp_continuousOn (N11_3Fin.run_cont y))
  have f7 : ∀ s ∈ I, (movedTo e m y).run (φ s) = dl e m (y.run s) := f7
  obtain ⟨x₁, hx₁, rfl⟩ := f6 r₁ h1
  obtain ⟨x₂, hx₂, rfl⟩ := f6 r₂ h2
  rcases le_total x₁ x₂ with k | k
  · exact ⟨x₁, hx₁, x₂, hx₂, k, (f7 _ hx₁).symm, (f7 _ hx₂).symm⟩
  · have e' : φ x₁ = φ x₂ := le_antisymm h (f1 hx₂ hx₁ k)
    exact ⟨x₁, hx₁, x₁, hx₁, le_rfl, (f7 _ hx₁).symm, by rw [← e']; exact (f7 _ hx₁).symm⟩

theorem finish_late {S : Set Sph} {c : Curve} (hc : c.Simple) {s : ℝ} (hs : s ∈ I) (h : c.run s ∉ S) : c.run s ∉ early S (c.part 0 s) := by
  rintro ⟨u, hu, v, hv, huv, e, hS⟩
  rw [N1_1.part_run c hs hu] at e
  rw [N1_1.part_run c hs hv] at hS
  have h1 : s * u = s := hc (unitInterval.mul_mem hs hu) hs e
  have h2 : s * v = s := le_antisymm (mul_le_of_le_one_right hs.1 hv.2) (h1.symm.le.trans (mul_le_mul_of_nonneg_left huv hs.1))
  exact h (h2 ▸ hS)

/-- What follows a first part meets it in its end only. -/
theorem follow_pt {c a : Curve} (hc : c.Simple) {s u : ℝ} (hs : s ∈ I) (hu : u ∈ I) (hsu : s ≤ u) (e : c.part 0 s = a) (h : c.run u ∈ a.trace) : c.run u = a.finish := by
  rw [← e, N47_3Fin.trace_part c le_rfl hs.1 hs.2] at h
  obtain ⟨w, hw, h⟩ := h
  have : w = u := hc ⟨hw.1, hw.2.trans hs.2⟩ hu h
  subst this
  rw [← e, N47_3Fin.run_part_one, le_antisymm hw.2 hsu]

theorem early_mono (S : Set Sph) (c : Curve) {s : ℝ} (hs : s ∈ I) : early S (c.part 0 s) ⊆ early S c := by
  rintro _ ⟨u, hu, v, hv, huv, rfl, h⟩
  rw [N1_1.part_run c hs hv] at h
  rw [N1_1.part_run c hs hu]
  exact ⟨s * u, unitInterval.mul_mem hs hu, s * v, unitInterval.mul_mem hs hv, mul_le_mul_of_nonneg_left huv hs.1, rfl, h⟩

/-! ### The cut arcs of the shields -/

theorem kh_mem (hJ : J.OK) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) : b.trace ⊆ closure half ∧ b.finish ∉ J.e.near (mm J - 20 * J.L) ∧
    ∃ y ∈ J.edgeK J.h t, y.trace ⊆ closure half ∧ ∃ s ∈ I, (movedTo J.e (mm J) y).part 0 s = b := by
  obtain ⟨⟨c, hc, s, hs, h1, rfl⟩, -⟩ := hb
  obtain ⟨k1, k2⟩ := kr_mem hJ ht c hc
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hc
  have h1 : (movedTo J.e (mm J) y).run s ∉ J.e.near (mm J - 20 * J.L) := h1
  refine ⟨?_, ?_, y, hy, hy', s, hs, rfl⟩
  · exact (N46_1.part_trace_subset _ _ _).trans k2
  · rw [N47_3Fin.run_part_one]; exact h1

theorem kh_finish (hJ : J.OK) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) : b.finish ∉ Hu J := fun h => by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  exact (kh_mem hJ ht hb).2.1 (N11_4Rdn.near_mono (by linarith) (N11_4Sra.not_bey (r' := -(5 * J.L)) (by linarith) (back_cup hJ h).2))

theorem kh_simple (hJ : J.OK) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) : b.Simple := by
  have k := kh_finish hJ ht hb
  obtain ⟨⟨c, hc, s, hs, -, rfl⟩, h2⟩ := hb
  have h2 : (c.part 0 s).start ∈ Hu J := h2
  rw [N47_3Fin.run_part_zero] at h2
  rw [N47_3Fin.run_part_one] at k
  refine N43_4Fin.part_simple (kr_mem hJ ht c hc).1 (lt_of_le_of_ne hs.1 fun h => k (h ▸ h2)) hs.2

theorem hu_edge (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {p : Sph}
    (hp : p ∈ y.trace) (h : dl J.e (mm J) p ∈ Hu J) : p ∈ J.e.near (-(6 * J.L)) := by
  obtain ⟨p', hp', e⟩ := back_box hJ h
  have : p' = p := by simpa only [neg_dl] using congrArg (dl J.e (-mm J)) e
  exact box_arc hJ hM hE ht hy hp (this ▸ hp')

/-- **Before a visit of the hull** a shield arc has not been beyond `-8L`. -/
theorem eb_near (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph}
    (hq : q ∈ early (Hu J) b) : ∃ y ∈ J.edgeK J.h t, ∃ p ∈ y.trace, dl J.e (mm J) p = q ∧ p ∈ J.e.near (-(8 * J.L)) := by
  obtain ⟨-, -, y, hy, -, s, hs, rfl⟩ := kh_mem hJ ht hb
  obtain ⟨u, hu, v, hv, huv, rfl, h⟩ := early_mono _ _ hs hq
  have hK := (hJ.central.edgeCompact J.h t ht).2 y hy
  obtain ⟨x₁, h1, x₂, h2, h12, e1, e2⟩ := two_of y J.e (mm J) hu hv huv
  refine ⟨y, hy, _, mem_image_of_mem _ h1, e1, ?_⟩
  by_contra k
  exact hK.2.2.2.1.2 x₁ h1 x₂ h2 h12 k (hu_edge hJ hM hE ht hy (mem_image_of_mem _ h2) (e2 ▸ h))

/-- **What follows a cut arc** is off `-6L`. -/
theorem lb_off (hJ : J.OK) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph} (hq : q ∈ late (KR J t) univ b) :
    ∃ y ∈ J.edgeK J.h t, ∃ p ∈ y.trace, dl J.e (mm J) p = q ∧ p ∉ J.e.near (-(6 * J.L)) := by
  have hL := hJ.pos
  obtain ⟨_, ⟨y, ⟨hy, -⟩, rfl⟩, s, hs, u, hu, hsu, e, -, rfl⟩ := hq
  have hK := (hJ.central.edgeCompact J.h t ht).2 y hy
  obtain ⟨x₁, h1, x₂, h2, h12, e1, e2⟩ := two_of y J.e (mm J) hs hu hsu
  refine ⟨y, hy, _, mem_image_of_mem _ h2, e2, hK.2.2.2.1.2 x₁ h1 x₂ h2 h12 fun k => ?_⟩
  refine (kh_mem hJ ht hb).2.1 ?_
  rw [← e, N47_3Fin.run_part_one]
  show (movedTo J.e (mm J) y).run s ∈ _
  rw [← e1]
  exact dl_near.2 (N11_4Rdn.near_mono (by linarith) k)

theorem hu_lb (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph}
    (h : q ∈ Hu J) (hq : q ∈ late (KR J t) univ b) : False := by
  obtain ⟨y, hy, p, hp, rfl, h1⟩ := lb_off hJ ht hb hq
  exact h1 (hu_edge hJ hM hE ht hy hp h)

theorem eb_lb (hJ : J.OK) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph} (h : q ∈ early (Hu J) b) (hq : q ∈ late (KR J t) univ b) : False := by
  obtain ⟨c, hc, s, hs, u, hu, hsu, e, -, rfl⟩ := hq
  have k := kh_finish hJ ht hb
  subst e
  rw [N47_3Fin.run_part_one] at k
  have e := follow_pt (kr_mem hJ ht c hc).1 hs hu hsu rfl (early_sub _ _ h)
  rw [e, N47_3Fin.run_part_one] at h
  exact finish_late (kr_mem hJ ht c hc).1 hs k h

/-- The arcs of the two shields have no common point up to `-20L`. -/
theorem arcs_off (hJ : J.OK) {t' : Side} (htt : t ≠ t') (ht : Act J t) (ht' : Act J t') {y y' : Curve} (hy : y ∈ J.edgeK J.h t) (hy' : y' ∈ J.edgeK J.h t') (hc : y.trace ⊆ closure half)
    {p : Sph} (hp : p ∈ y.trace) (hp' : p ∈ y'.trace) (hn : p ∉ bey J.e (-(20 * J.L))) : False := by
  have hL := hJ.pos
  by_cases hh : p ∈ half
  · exact arc_arc hJ htt ht ht' hy hy' hh hp hp' hn
  · have K := (hJ.central.edgeCompact J.h t ht).2 y hy
    have K' := (hJ.central.edgeCompact J.h t' ht').2 y' hy'
    have ho : t.opp = t' := by cases t <;> cases t' <;> first | exact absurd rfl htt | rfl
    have ho' : t'.opp = t := by cases t <;> cases t' <;> first | exact absurd rfl htt | rfl
    have hne : p ≠ endPt J := fun h => disjoint_left.1 K.2.2.2.1.1 hp (subset_closure (h ▸ end_near J.e _))
    have hnf : p ≠ farPt J := fun h => N11_4Rfl.other_not_near J.e (-(21 * J.L)) (show farPt J ∈ _ from h ▸ N11_4Sra.not_bey (by linarith) hn)
    -- which ray
    have ray : ∀ {s : Side} {z : Curve}, WallShape J.p J.e s z → p ∈ z.trace → ∀ s', p ∈ s'.physicalRay → s' = s := by
      intro s z hw hz s' hs'
      unfold WallShape at hw
      split_ifs at hw
      · by_contra q
        have : s' = s.opp := by cases s <;> cases s' <;> first | exact absurd rfl q | rfl
        exact N10_9Fin.rays_disj (hw hz) (this ▸ hs')
      · by_contra q
        have : s' = s.opp := by cases s <;> cases s' <;> first | exact absurd rfl q | rfl
        exact disjoint_left.1 hw.1 hz (this ▸ hs')
    have hep : (p = pole ∨ p = pt 0) → False := by
      rintro (rfl | rfl)
      · cases h : J.e
        · exact hnf (by unfold farPt; rw [h]; rfl)
        · exact hne (by unfold endPt; rw [h]; exact N33_1Fin.exchange_zero.symm)
      · cases h : J.e
        · exact hne (by unfold endPt; rw [h]; rfl)
        · exact hnf (by unfold farPt; rw [h]; exact N33_1Fin.exchange_pole.symm)
    rcases N11_4Rdp.ray_of ⟨hc hp, hh⟩ with h | h | ⟨s, hs⟩
    · exact hep (Or.inl h)
    · exact hep (Or.inr h)
    · exact htt ((ray K.2.1 hp s hs).symm.trans (ray K'.2.1 hp' s hs))

theorem eb_other (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) {t' : Side} (htt : t ≠ t') (ht : Act J t) (ht' : Act J t')
    {b b' : Curve} (hb : b ∈ KH J t) {q : Sph} (h : q ∈ early (Hu J) b) (hq : q ∈ late (KR J t') univ b') : False := by
  have hL := hJ.pos
  obtain ⟨y, hy, p, hp, e, hn⟩ := eb_near hJ hM hE ht hb h
  have hq2 := hq
  obtain ⟨_, ⟨y', ⟨hy', hc'⟩, rfl⟩, s, hs, u, hu, hsu, e', -, h'⟩ := hq
  obtain ⟨x, hx, -, -, -, e1, -⟩ := two_of y' J.e (mm J) hu hu le_rfl
  have : y'.run x = p := by
    have := congrArg (dl J.e (-mm J)) (e1.trans (h'.trans e.symm))
    simpa only [neg_dl] using this
  exact arcs_off hJ (Ne.symm htt) ht' ht hy' hy hc' (this ▸ mem_image_of_mem _ hx) hp (near_bey (N11_4Rdn.near_mono (by linarith) hn))

/-! ### The middle -/

/-- From base coordinates to the frame of the middle box. -/
def bf (J : Junction) (q : Sph) : Sph := dl J.e (-(J.a * J.L)) q

theorem bf_sh (p : Sph) : bf J (dl J.e (mm J) p) = N11_4Rdg.shiftH J p := by unfold bf; rw [← sh_mb, neg_dl]

theorem mem_bf {A : Set Sph} {q : Sph} : q ∈ dl J.e (J.a * J.L) '' A ↔ bf J q ∈ A := mem_dl

/-- The crossing in base coordinates. -/
def ca (J : Junction) (a : Curve) : Curve := movedTo J.e (J.a * J.L) a

theorem ca_trace {a : Curve} {q : Sph} : q ∈ (ca J a).trace ↔ bf J q ∈ a.trace := by
  unfold ca; rw [N11_4Sra.moved_trace]; exact mem_bf

theorem hu_tgt (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) {q : Sph} (h : q ∈ Hu J) (h' : bf J q ∈ tgt J) : False := by
  obtain ⟨p, hp, rfl⟩ := back_box hJ h
  rw [bf_sh] at h'
  exact box_tgt hJ hE hp h'

theorem eb_tgt (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph}
    (hq : q ∈ early (Hu J) b) (h' : bf J q ∈ tgt J) : False := by
  have hL := hJ.pos
  obtain ⟨y, hy, p, hp, rfl, hn⟩ := eb_near hJ hM hE ht hb hq
  rw [bf_sh] at h'
  exact arc_tgt hJ hM ht hy hp (near_bey (N11_4Rdn.near_mono (by linarith) hn)) h'

theorem hu_far (hJ : J.OK) {q : Sph} (h : q ∈ Hu J) (h' : q ∈ farC J) : False := by
  have hL := hJ.pos
  exact h'.2 (N11_4Rdn.near_mono (by linarith) (N11_4Sra.not_bey (r' := -(5 * J.L)) (by linarith) (back_cup hJ h).2))

theorem eb_far (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ht : Act J t) {b : Curve} (hb : b ∈ KH J t) {q : Sph}
    (hq : q ∈ early (Hu J) b) (h' : q ∈ farC J) : False := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  obtain ⟨y, hy, p, hp, rfl, hn⟩ := eb_near hJ hM hE ht hb hq
  exact h'.2 (dl_near.2 (N11_4Rdn.near_mono (by linarith) hn))

/-- What a crossing of the middle is. -/
theorem mid_cross (hJ : J.OK) {a : Curve} (ha : a ∈ (J.mid J.i).K) : Crosses (J.mid J.i).box a := (hJ.models.midBox J.i).valid.2.2.2.2.2.2.2.1 a ha

theorem cross_area {F : BoxData} {a : Curve} (ha : Crosses F.box a) : a.trace ⊆ F.box.area := fun q hq => by
  obtain ⟨w, hw, -, -, e⟩ := cross_re ha hq
  exact ⟨w, hw, e⟩

theorem ca_far (hJ : J.OK) {a : Curve} (ha : a ∈ (J.mid J.i).K) {q : Sph} (h : q ∈ (ca J a).trace) (h' : q ∈ farC J) : False := by
  have hL := hJ.pos
  obtain ⟨a0, a1⟩ := aa_mem hJ
  have h1 := cross_area (mid_cross hJ ha) (ca_trace.1 h)
  rw [(hJ.models.midBox J.i).box] at h1
  have h2 := area_near hL ((hJ.valid.1 J.i).2.1 h1) (r := 2 * J.L) (by linarith)
  have h3 : dl J.e (J.a * J.L) (bf J q) ∈ J.e.near (-(14 * J.L)) := dl_near.2 (N11_4Rdn.near_mono (by linarith) h2)
  rw [show dl J.e (J.a * J.L) (bf J q) = q from dl_neg _ _ _] at h3
  exact h'.2 h3

theorem ca_edge (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (ht : Act J t) {a : Curve} (ha : a ∈ (J.mid J.i).K) {y : Curve} (hy : y ∈ J.edgeK J.h t) {p : Sph} (hp : p ∈ y.trace)
    (h : dl J.e (mm J) p ∈ (ca J a).trace) : False := by
  have h1 := cross_area (mid_cross hJ ha) (ca_trace.1 h)
  rw [bf_sh, (hJ.models.midBox J.i).box] at h1
  exact arc_box hJ hM ht hy hp h1

/-- **From the tip on.** -/
def midFar (J : Junction) (z : ℂ) (c : Curve) (v : ℝ) (a : Curve) : Set Sph := lnk (J.mid J.i) z a ∪ fol c v ∪ late (J.midK J.i) (outer (J.mid J.i))ᶜ a

/-- What is used of the far arc. -/
structure FarPt (J : Junction) (z : ℂ) (c : Curve) (v : ℝ) : Prop where
  mem : c ∈ J.midK J.i
  time : v ∈ I
  frame : z ∈ EndBox.frame
  line : z.re = 9 / 4
  mid : |z.im| < 1
  eq : (J.mid J.i).box.F z = c.run v
  far : c.finish ∉ J.e.near (-(20 * J.L))

theorem mid_straight (hJ : J.OK) {c : Curve} (hc : c ∈ J.midK J.i) : Straight (J.mid J.i).box c := by
  rw [(hJ.models.midBox J.i).box]; exact ((hJ.central.midCompact J.i).2 c hc).2.2.2.2.2

theorem exists_far (hJ : J.OK) (h : J.FarArc .redraw) : ∃ z c v, FarPt J z c v := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have hc : c ∈ J.midK J.i := hc
  obtain ⟨v, hv, z, k1, k2, k3, k4⟩ := far_visit (mid_valid hJ) (mid_straight hJ hc) h1
  exact ⟨z, c, v, hc, hv, k1, k2, k3, k4, h2⟩

variable {z : ℂ} {c : Curve} {v : ℝ} {a : Curve}

theorem FarPt.on (H : FarPt J z c v) : c.run v ∈ (J.mid J.i).box.line (9 / 4) := ⟨z, ⟨H.frame, H.line⟩, H.eq⟩

theorem tip_inner (hJ : J.OK) (ha : a ∈ (J.mid J.i).K) : a.finish ∈ inner (J.mid J.i) := by
  obtain ⟨w, ⟨hw, w1, w2⟩, e⟩ := tip_of (mid_valid hJ) (mid_cross hJ ha)
  exact ⟨w, ⟨hw, by rw [w1]; norm_num, by rw [w1]; norm_num, w2.trans (by norm_num)⟩, e⟩

theorem mid_tgt (hJ : J.OK) (H : FarPt J z c v) (ha : a ∈ (J.mid J.i).K) : midFar J z c v a ⊆ tgt J := by
  rintro q ((h | h) | ⟨d, hd, s, hs, u, hu, hsu, e, ho, rfl⟩)
  · exact Or.inl (lnk_inner H.line H.mid h)
  · exact Or.inr (fol_aft H.mem H.time H.on h)
  · have h1 : d.start ∈ (J.mid J.i).box.v := by
      have := (mid_cross hJ ha).2.1
      rw [← e, N47_3Fin.run_part_zero] at this; exact this
    have h2 : d.run s ∈ inner (J.mid J.i) := by
      have := tip_inner hJ ha
      rw [← e, N47_3Fin.run_part_one] at this; exact this
    exact N11_4Sra.piece_in (mid_valid hJ) (mid_straight hJ hd) h1 hs ⟨hs.2, le_rfl⟩ h2
      (fun r hr => ho (by rw [N15_1.trace_part d hs.1 hs.2 le_rfl]; exact mem_image_of_mem _ hr)) hd u ⟨hsu, hu.2⟩

theorem mid_only (hJ : J.OK) (H : FarPt J z c v) (ha : a ∈ (J.mid J.i).K) {q : Sph} (h : q ∈ midFar J z c v a) (h' : q ∈ a.trace) : q = a.finish := by
  have hc := mid_cross hJ ha
  rcases h with (h | h) | ⟨d, hd, s, hs, u, hu, hsu, e, ho, rfl⟩
  · exact lnk_cross (mid_valid hJ) hc H.line H.mid h h'
  · exact absurd h' (fol_cross (mid_straight hJ H.mem) H.time H.on hc h)
  · exact follow_pt ((hJ.central.midCompact J.i).2 d hd).1 hs hu hsu e h'

/-- What a crossing has before a visit of the hull is off what follows the tip. -/
theorem ea_mid (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (H : FarPt J z c v) (ha : a ∈ (J.mid J.i).K) {q : Sph} (h : q ∈ early (Hu J) (ca J a))
    (h' : bf J q ∈ midFar J z c v a) : False := by
  have e := mid_only hJ H ha h' (ca_trace.1 (early_sub _ _ h))
  obtain ⟨u, hu, w, hw, huw, e1, h2⟩ := h
  obtain ⟨x₁, k1, x₂, k2, k12, e2, e3⟩ := two_of a J.e (J.a * J.L) hu hw huw
  have e4 : a.run x₁ = bf J q := by
    rw [← e1]; show _ = dl J.e _ _; rw [show (ca J a).run u = _ from e2.symm, neg_dl]
  have h1 : x₁ = 1 := (mid_cross hJ ha).1 k1 ⟨zero_le_one, le_rfl⟩ (e4.trans e)
  have h3 : x₂ = 1 := le_antisymm k2.2 (h1 ▸ k12)
  subst h3
  refine hu_tgt hJ hE (q := (ca J a).run w) h2 ?_
  rw [show (ca J a).run w = _ from e3.symm]
  unfold bf; rw [neg_dl]
  exact Or.inl (tip_inner hJ ha)

end IGBlueprint.Lib.N11_4Tge
