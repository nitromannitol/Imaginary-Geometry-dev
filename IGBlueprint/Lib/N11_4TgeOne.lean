import IGBlueprint.Lib.N11_4TgeKey
import IGBlueprint.Lib.N11_4TgeCon
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N11_4ShgWay

/-! # Node 11.4, `HullStep`: the clauses of `Hull` about the crossing

`cross_arc`: the crossing after its last visit of the hull. `goes_in`: its continuations lie in what may follow. `exit_of`: the way out. `turns_in`: what may follow the cut arcs. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tga (farC tailOf Goes cutB flankB)
open IGBlueprint.Lib.N11_4Sqg (inner outer)
open IGBlueprint.Lib.N11_3Fin (seg)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {J : Junction} {z : ℂ} {c : Curve} {v : ℝ} {a : Curve}

theorem J0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem J1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem moved_start (e : End) (m : ℝ) (c : Curve) : (movedTo e m c).start = dl e m c.start := N62_6Fin.start_map' (dl_cont e m).continuousOn
theorem moved_finish (e : End) (m : ℝ) (c : Curve) : (movedTo e m c).finish = dl e m c.finish := N62_6Fin.finish_map' (dl_cont e m).continuousOn

theorem bf_ca (q : Sph) : bf J (dl J.e (J.a * J.L) q) = q := neg_dl _ _ _

/-- The crossing starts in the middle of the side `v`. -/
theorem start_mid (hJ : J.OK) (ha : a ∈ (J.mid J.i).K) : a.start ∈ vMid (J.A.mid J.i).B := by
  rw [← (hJ.models.midBox J.i).box]
  obtain ⟨-, ⟨z, ⟨hz, z0⟩, e⟩, -, c3⟩ := mid_cross hJ ha
  obtain ⟨w, hw, e'⟩ := c3 (mem_image_of_mem a.run J0)
  have := (mid_valid hJ).2.1 hz hw.1.1 (e.trans e'.symm)
  exact ⟨z, ⟨hz, z0, by rw [this]; exact le_of_lt hw.1.2⟩, e⟩

theorem start_hu (hJ : J.OK) (ha : a ∈ (J.mid J.i).K) : (ca J a).start ∈ Hu J := by
  rw [show (ca J a).start = _ from moved_start _ _ _]
  exact subset_closure (Or.inl (Or.inr (mem_image_of_mem _ (Or.inl (start_mid hJ ha)))))

theorem tip_off (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ha : a ∈ (J.mid J.i).K) : (ca J a).finish ∉ Hu J := fun h => by
  refine hu_tgt hJ hE h (Or.inl ?_)
  rw [show (ca J a).finish = _ from moved_finish _ _ _, bf_ca]
  exact tip_inner hJ ha

theorem ca_half (hJ : J.OK) (ha : a ∈ (J.mid J.i).K) : (ca J a).trace ⊆ half := fun _ hq =>
  dl_half.1 ((mid_valid hJ).2.2 (cross_area (mid_cross hJ ha) (ca_trace.1 hq)))

/-- The tails of the crossings. -/
def KA (J : Junction) : Set Curve := tails (ca J '' (J.mid J.i).K) (Hu J)

theorem ka_compact (hJ : J.OK) : compactCurves (KA J) := by
  refine tails_compact (N10_9Fin.compact_curves ?_) (by rintro _ ⟨a, ha, rfl⟩; exact ca_simple hJ ha) (hu_closed J)
  exact (N11_4Ar.isCompact_of_compactCurves (hJ.models.midBox J.i).valid.2.2.2.2.2.2.1).image (ca_cont J)

theorem tail_simple {K : Set Curve} {S : Set Sph} (hK : ∀ c ∈ K, c.Simple ∧ c.trace ⊆ closure half ∧ c.finish ∉ S) {b : Curve} (hb : b ∈ tails K S) :
    b.Simple ∧ b.trace ⊆ closure half ∧ ∃ c ∈ K, b.trace ⊆ c.trace := by
  obtain ⟨c, hc, s, hs, h, rfl⟩ := hb
  obtain ⟨k1, k2, k3⟩ := hK c hc
  have h1 : s < 1 := lt_of_le_of_ne hs.2 fun e => k3 (e ▸ h : c.run 1 ∈ S)
  have h2 := N46_1.part_trace_subset c s 1
  exact ⟨N4_5B.simple_part k1 hs.1 h1 le_rfl, h2.trans k2, c, hc, h2⟩

theorem ka_mem (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) {b : Curve} (hb : b ∈ KA J) :
    b.Simple ∧ b.trace ⊆ closure half ∧ ∃ a ∈ (J.mid J.i).K, b.trace ⊆ (ca J a).trace := by
  obtain ⟨h1, h2, _, ⟨a, ha, rfl⟩, h3⟩ := tail_simple (K := ca J '' (J.mid J.i).K)
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨ca_simple hJ ha, (ca_half hJ ha).trans subset_closure, tip_off hJ hE ha⟩) hb
  exact ⟨h1, h2, a, ha, h3⟩

/-- **The arc of the crossing.** -/
theorem cross_arc (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) (ha : a ∈ (J.mid J.i).K) :
    let b := tailOf (Hu J) (ca J a)
    b.Simple ∧ b.trace ⊆ closure half ∧ b.start ∈ Hu J ∧ b.finish = (ca J a).finish ∧ (∀ r ∈ Ioc (0 : ℝ) 1, b.run r ∉ Hu J) ∧
      (ca J a).trace ⊆ early (Hu J) (ca J a) ∪ b.trace ∧ N11_4Sqg.Ini (KA J) b := by
  intro b
  set G := (ca J a).run with hG
  have cG : ContinuousOn G I := N11_3Fin.run_cont _
  have e : seg G 0 1 = ca J a := (N11_3Fin.seg_run _).symm
  obtain ⟨σ, hσ, s1, s2, s3, s4, s5, s6, s7, s8, s, hs, s9, s10⟩ := tail_pack cG (ca_simple hJ ha) (hu_closed J) J0 J1 le_rfl ⟨0, J0, start_hu hJ ha⟩ (tip_off hJ hE ha)
  rw [e] at s2 s8 s9 s10
  have eb : b = seg G σ 1 := s2
  rw [eb]
  refine ⟨s3, fun q hq => ?_, s5 ▸ s1, s6, s7, fun q hq => ?_, _, ⟨_, mem_image_of_mem _ ha, s, hs, s9, rfl⟩, s10⟩
  · obtain ⟨u, hu, rfl⟩ := (s4 q).1 hq
    exact subset_closure (ca_half hJ ha (mem_image_of_mem _ ⟨hσ.1.trans hu.1, hu.2⟩))
  · obtain ⟨u, hu, rfl⟩ := hq
    rcases le_total u σ with h | h
    · exact Or.inl (s8 u ⟨hu.1, h⟩)
    · exact Or.inr ((s4 _).2 ⟨u, ⟨h, hu.2⟩, rfl⟩)

theorem open_half {m : Curve} (h : m.openTrace ⊆ half) : m.trace ⊆ closure half := by
  have h1 : ContinuousOn m.run (closure (Ioo 0 1)) := by rw [closure_Ioo zero_ne_one]; exact N11_3Fin.run_cont m
  have h2 := h1.image_closure
  rw [closure_Ioo zero_ne_one] at h2
  exact h2.trans (closure_mono h)

/-- **The continuations of the crossing.** -/
theorem goes_in (hJ : J.OK) (ha : a ∈ (J.mid J.i).K) {m : Curve} (g : Goes J .redraw a m) {q : Sph} (hq : q ∈ (movedTo J.e (J.a * J.L) m).trace) :
    q ∈ farC J ∪ dl J.e (J.a * J.L) '' midFar J z c v a := by
  have hL := hJ.pos
  obtain ⟨a0, a1⟩ := aa_mem hJ
  rw [N11_4Sra.moved_trace] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨F, cF, e1, e2, e3, -⟩ := N11_4Shg.join_seg g.start.symm
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk cF J0 J1 zero_lt_one
  rw [← e1] at p1 p5
  set P := a.join m with hP
  have hh : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  set β := ψ (1 / 2) with hβ
  have hβI : β ∈ I := (p1 _ hh).1
  have q1 : P.part 0 β = a := by rw [← p3, p5 0 J0 _ hh, e2]
  have q2 : P.part β 1 = m := by rw [← p4, p5 _ hh 1 J1, e3]
  obtain ⟨t, ht, k1, k2, k3⟩ := g.central
  have k1 : P.part 0 t ∈ J.midK J.i := k1
  have tipnear : P.run β ∈ J.e.near (-(2 * J.L)) := by
    have : P.run β = a.finish := by rw [← q1, N47_3Fin.run_part_one]
    rw [this]
    have h1 := cross_area (mid_cross hJ ha) (mem_image_of_mem a.run J1)
    rw [(hJ.models.midBox J.i).box] at h1
    exact area_near hL ((hJ.valid.1 J.i).2.1 h1) (by linarith)
  have hβt : β < t := by
    by_contra q
    exact k3 β ⟨not_lt.1 q, hβI.2⟩ (N11_4Rdn.near_mono (by linarith) tipnear)
  have t0 : 0 < t := hβI.1.trans_lt hβt
  rw [← q2, N15_1.trace_part P hβI.1 hβI.2 le_rfl] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have hrI : r ∈ I := ⟨hβI.1.trans hr.1, hr.2⟩
  have hm : ∀ w ∈ Icc β 1, P.run w ∈ m.trace := fun w hw => by
    rw [← q2, N15_1.trace_part P hβI.1 hβI.2 le_rfl]; exact mem_image_of_mem _ hw
  rcases le_total r t with h | h
  · right
    refine mem_image_of_mem _ (Or.inr ⟨P.part 0 t, k1, β / t, ⟨div_nonneg hβI.1 t0.le, (div_le_one t0).2 hβt.le⟩, r / t, ⟨div_nonneg hrI.1 t0.le, (div_le_one t0).2 h⟩,
      div_le_div_of_nonneg_right hr.1 t0.le, ?_, ?_, ?_⟩)
    · rw [N1_1.part_part P ht ⟨div_nonneg hβI.1 t0.le, (div_le_one t0).2 hβt.le⟩, mul_div_cancel₀ _ t0.ne', q1]
    · rw [N15_1.trace_part _ (div_nonneg hβI.1 t0.le) ((div_le_one t0).2 hβt.le) le_rfl]
      rintro _ ⟨w, hw, rfl⟩ ho
      have hwI : w ∈ I := ⟨(div_nonneg hβI.1 t0.le).trans hw.1, hw.2⟩
      rw [N1_1.part_run P ht hwI] at ho
      refine disjoint_left.1 g.center (hm (t * w) ⟨?_, (unitInterval.mul_mem ht hwI).2⟩) ho
      have := mul_le_mul_of_nonneg_left hw.1 t0.le
      rwa [mul_div_cancel₀ _ t0.ne'] at this
    · rw [N1_1.part_run P ht ⟨div_nonneg hrI.1 t0.le, (div_le_one t0).2 h⟩, mul_div_cancel₀ _ t0.ne']
  · left
    refine ⟨dl_cl.2 (open_half g.inside (hm r hr)), fun q => k3 r ⟨h, hr.2⟩ ?_⟩
    exact N11_4Rdn.near_mono (by linarith) (dl_near.1 q)

/-- **What may follow a cut arc.** -/
theorem turns_in {t : Side} (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) (hh : y.trace ⊆ closure half) {r : ℝ} (hr : r ∈ I) {b : Curve}
    (e : movedTo J.e (mm J) (y.part 0 r) = b) : (movedTo J.e (mm J) (y.part r 1)).trace ⊆ LB J t b := by
  have cy := N11_3Fin.run_cont y
  have cF : ContinuousOn (fun x => dl J.e (mm J) (y.run x)) I := (dl_cont _ _).comp_continuousOn cy
  obtain ⟨φ, f1, f2, f3, f4, f5, f6, f7⟩ := N11_1FinFin.clock_exists cF
  have e1 : ∀ x ∈ I, ∀ x' ∈ I, (movedTo J.e (mm J) y).part (φ x) (φ x') = movedTo J.e (mm J) (y.part x x') := fun x hx x' hx' =>
    (N11_3Fin.part_seg f1 f2 f3 f7 hx hx').trans (moved_seg J.e (mm J) cy hx hx').symm
  intro q hq
  rw [← e1 r hr 1 J1, f5, N15_1.trace_part _ (f3 hr).1 (f3 hr).2 le_rfl] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  refine ⟨ht, _, ⟨y, ⟨hy, hh⟩, rfl⟩, φ r, f3 hr, u, ⟨(f3 hr).1.trans hu.1, hu.2⟩, hu.1, ?_, subset_univ _, rfl⟩
  rw [← f4, e1 0 J0 r hr, e]

/-- **The way out.** -/
theorem exit_of (hJ : J.OK) (H : FarPt J z c v) (ha : a ∈ (J.mid J.i).K) : ∃ q : Curve, q.start = (ca J a).finish ∧
    (∀ p ∈ q.trace, p ∈ half ∧ p ∈ dl J.e (J.a * J.L) '' midFar J z c v a) ∧ q.finish ∉ J.e.near (mm J - 20 * J.L) ∧ ∀ r ∈ Ioc (0 : ℝ) 1, q.run r ∉ (ca J a).trace := by
  have hL := hJ.pos
  obtain ⟨m, h1, h2, h3, h4⟩ := way_out (mid_valid hJ) (mid_cross hJ ha) (mid_straight hJ H.mem) H.time H.frame H.line H.mid H.eq
  have am : (J.a : ℝ) * J.L ≤ mm J := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left J.a J.b) hL.le
  refine ⟨movedTo J.e (J.a * J.L) m, ?_, fun p hp => ?_, fun k => H.far ?_, fun r hr k => ?_⟩
  · rw [moved_start, h1]; exact (moved_finish _ _ _).symm
  · rw [N11_4Sra.moved_trace] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have hp' : p ∈ midFar J z c v a := Or.inl (h3 hp)
    exact ⟨dl_half.2 (tgt_half hJ (mid_tgt hJ H ha hp')), mem_image_of_mem _ hp'⟩
  · rw [moved_finish, h2] at k
    exact N11_4Rdn.near_mono (by linarith) (dl_near.1 k)
  · obtain ⟨φ, -, -, -, f4, -, f6, f7⟩ := N11_1FinFin.clock_exists (F := fun x => dl J.e (J.a * J.L) (m.run x)) ((dl_cont _ _).comp_continuousOn (N11_3Fin.run_cont m))
    obtain ⟨x, hx, rfl⟩ := f6 r ⟨hr.1.le, hr.2⟩
    have hx0 : x ≠ 0 := fun h => by rw [h, f4] at hr; exact lt_irrefl _ hr.1
    rw [show (movedTo J.e (J.a * J.L) m).run (φ x) = _ from f7 x hx, ca_trace, bf_ca] at k
    exact h4 x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩ k

end IGBlueprint.Lib.N11_4Tge
