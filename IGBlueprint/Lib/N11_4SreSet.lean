import IGBlueprint.Lib.N11_4SreSta
import IGBlueprint.Lib.N11_4ShgOvr

/-! # Node 11.4, the order for the gate `0`: the crossing on the line of the chart

`par`: a path along the wall in the parameter of a chart. `cross_at`: the crossing is seen in order from the launch point on, on the side of the wall, and all that is
left out of the domain besides comes after it. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Src (zt)
open IGBlueprint.Lib.N11_4Srg (sign_sq)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg)
open IGBlueprint.Lib.N12_2Fin (tip)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)

local notation "I" => unitInterval

/-- **A path along the wall in the parameter of a chart.** -/
theorem par {φ : SphereMap} (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) {F : ℝ → Sph} (cF : ContinuousOn F I) (iF : InjOn F I)
    {t : Side} (h : ∀ s ∈ I, ∃ r : ℝ, 0 ≤ r ∧ φ (realPt (t.sign * r)) = F s) (h0 : F 0 = φ (pt 0)) :
    ∃ k : ℝ → ℝ, ContinuousOn k I ∧ StrictMonoOn k I ∧ ∀ s ∈ I, 0 ≤ k s ∧ φ (realPt (t.sign * k s)) = F s := by
  choose! k k0 kF using h
  have ri : ∀ a b : ℝ, realPt a = realPt b → a = b := fun a b h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have ts := sign_sq t
  have tc : ∀ a b : ℝ, t.sign * a = t.sign * b → a = b := fun a b e => by
    have := congrArg (t.sign * ·) e
    simpa only [← mul_assoc, ts, one_mul] using this
  have ik : InjOn k I := fun a ha b hb hab => iF ha hb (by rw [← kF a ha, ← kF b hb, hab])
  have k00 : k 0 = 0 := by
    have : realPt (t.sign * k 0) = pt 0 := iφ (realPt_mem _) (N7_3Fin.realPt_zero ▸ realPt_mem 0) ((kF 0 I0).trans h0)
    rw [← N7_3Fin.realPt_zero] at this
    exact tc _ _ ((ri _ _ this).trans (mul_zero _).symm)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have emb : IsClosedEmbedding (Set.domRestrict (closure half) φ) := (continuousOn_iff_continuous_domRestrict.1 cφ).isClosedEmbedding (injOn_iff_injective.1 iφ)
  have c1 : Continuous fun s : I => (⟨realPt (t.sign * k s), realPt_mem _⟩ : closure half) := by
    refine emb.isInducing.continuous_iff.2 ?_
    have : (Set.domRestrict (closure half) φ ∘ fun s : I => (⟨realPt (t.sign * k s), realPt_mem _⟩ : closure half)) = Set.domRestrict I F := by
      funext s; exact kF s s.2
    rw [this]; exact continuousOn_iff_continuous_domRestrict.1 cF
  have c2 : Continuous fun s : I => t.sign * k s := N14_1.isEmbedding_realPt.isInducing.continuous_iff.2 (continuous_subtype_val.comp c1)
  have ck : ContinuousOn k I := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : Set.domRestrict I k = fun s : I => t.sign * (t.sign * k s) := by funext s; show k s = _; rw [← mul_assoc, ts, one_mul]
    rw [this]; exact continuous_const.mul c2
  refine ⟨k, ck, ?_, fun s hs => ⟨k0 s hs, kF s hs⟩⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one ck ik with h1 | h1
  · exact h1
  · have := h1 I0 I1 zero_lt_one
    rw [k00] at this
    exact absurd (k0 1 I1) (not_le.2 this)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- What is left out of the domain besides the crossing. -/
def rst (Φ : Strand A) (z : Pt) : Set Sph := ((halfᶜ ∪ wal Φ z.y) ∪ z.x.trace) ∪ z.u.2.trace

theorem compl_conn : IsPreconnected halfᶜ :=
  IGBlueprint.R11w.Rrd.below_conn.subset_closure (fun _ hq h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (subset_closure h1)) IGBlueprint.R11w.Rrd.compl_below

theorem tr_conn (c : Curve) : IsPreconnected c.trace := isPreconnected_Icc.image _ (N11_3Fin.run_cont c)
theorem tr_cl (c : Curve) : IsClosed c.trace := (N4_1.isCompact_trace c).isClosed
theorem turn_off (e : End) : e.turn (pt 0) ∉ half := fun k => (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0 : pt 0 ∉ half) ((N11_4F.turn_mem_half _ _).1 k)

section
variable (T : N11_4Src.Sit Φ N₀ B₀ z N C) (hz : z.μ = .fresh)
include T hz

theorem u_half : ∀ p ∈ z.u.1.trace, p ∈ half := (T.box (hbox T hz)).half

omit hz in
theorem goal_ne : z.d.goal ∉ half := T.r.1.goal ▸ turn_off _

theorem goal_off : z.d.goal ∉ z.P.trace :=
  N11_4Sqq.goal_off T.S.b₀ T.S.b₁ (Dm := 1000 * Φ.L) (by linarith [T.L0]) T.S.ok T.r.1 (busy hz)

omit T hz in
theorem rst_cl : IsClosed (rst Φ z) := ((N11_4Srh.compl_cl.union (tr_cl _)).union (tr_cl _)).union (tr_cl _)

omit hz in
theorem u2_start : z.u.2.start = Φ.a.turn (pt 0) := by
  have h := T.r.1
  rw [← h.way.start]
  have l := N11_4Ssn.way_links h
  exact ((N8_2Arc.tail_join_start l.2).trans (N8_2Arc.tail_join_start l.1)).symm

theorem rst_conn : IsPreconnected (rst Φ z) := by
  obtain ⟨φ, V, Ln, -⟩ := T.r.1.lane
  have w0 : (flk Φ z.x z.y Φ.s).start ∉ half := by
    rw [Ln.chord.1]; exact (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0 : pt 0 ∉ half)
  have x0 : z.x.start ∉ half := by
    rw [Ln.mid.1.1]; exact (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0 : pt 0 ∉ half)
  have w1 : (flk Φ z.x z.y Φ.s).start ∈ wal Φ z.y := by rw [← N11_4Scw.wal_flk z.x]; exact ⟨0, I0, rfl⟩
  have x1 : z.x.start ∈ z.x.trace := ⟨0, I0, rfl⟩
  have u0 : z.u.2.start ∉ half := by rw [u2_start T]; exact turn_off _
  have u1 : z.u.2.start ∈ z.u.2.trace := ⟨0, I0, rfl⟩
  have c1 : IsPreconnected (halfᶜ ∪ wal Φ z.y) := compl_conn.union _ w0 w1 (tr_conn _)
  have c2 : IsPreconnected ((halfᶜ ∪ wal Φ z.y) ∪ z.x.trace) := c1.union z.x.start (Or.inl x0) x1 (tr_conn _)
  exact c2.union z.u.2.start (Or.inl (Or.inl u0)) u1 (tr_conn _)

theorem rst_R : Disjoint (rst Φ z) z.d.region := by
  refine disjoint_right.2 fun p hp k => ?_
  have := N11_4Ssn.comp_sub T.r.1.region hp
  rw [N11_4Ssn.flks] at this
  rcases k with ((k | k) | k) | k
  · exact k this.1
  · exact this.2 (Or.inl (Or.inl k))
  · exact this.2 (Or.inl (Or.inr k))
  · exact this.2 (Or.inr (by rw [P_tr T hz]; exact Or.inl k))

/-- The wall meets the path on the line only. -/
theorem wal_off {p : Sph} (hp : p ∈ z.P.trace) (hw : p ∈ wal Φ z.y) : p ∉ half := by
  have L0 := T.L0
  exact N11_4Sqq.ray_flat (wal_ray T hz hw (near_mono (by linarith) (P_near T hz p hp)))

/-- The crossing meets the rest at its start only. -/
theorem u_rst {p : Sph} (hp : p ∈ z.u.1.trace) (hr : p ∈ rst Φ z) : p = z.u.1.start := by
  have h := T.r.1
  have hh := u_half T hz p hp
  have pP : p ∈ z.P.trace := by rw [P_tr T hz]; exact Or.inr hp
  rcases hr with ((k | k) | k) | k
  · exact absurd hh k
  · exact absurd hh (wal_off T hz pP k)
  · refine absurd ?_ (disjoint_left.1 (N11_4Scw.mid_way h) pP)
    by_contra q
    rcases N11_4Scw.mid_ends h k q with e | e
    · exact turn_off _ (e ▸ hh)
    · exact turn_off _ (e ▸ hh)
  · have l := N11_4Ssn.way_links h
    have hs := h.way.simple
    rcases (N11_4Shg.join_cases l.2 hs).1 with q | q
    · exact N7_4Fin.join_meet l.1 q k hp
    · have t1 := congrArg Curve.trace q
      rw [N7_3Fin.trace_join l.1, N7_3Base.curve_trace_const] at t1
      have a := t1.subset (Or.inr hp)
      have b := t1.subset (Or.inr (show z.u.1.start ∈ z.u.1.trace from ⟨0, I0, rfl⟩))
      exact (mem_singleton_iff.1 a).trans (mem_singleton_iff.1 b).symm

/-- The banks on the side of the wall. -/
theorem bank_at {t : Side} (ht : departSide Φ.a t = Φ.s) {y : ℝ} (hy : 0 ≤ y) : z.d.f (realPt (t.sign * y)) ∈ wal Φ z.y ∪ z.P.trace := by
  rcases hy.eq_or_lt with rfl | hy
  · right
    rw [mul_zero, N7_3Fin.realPt_zero]
    show z.d.launch ∈ _
    rw [← P_fin T hz]; exact ⟨1, I1, rfl⟩
  · have := T.r.1.banks t ⟨_, ⟨t.sign * y, (by show 0 < t.sign * (t.sign * y); rw [← mul_assoc, sign_sq, one_mul]; exact hy), rfl⟩, rfl⟩
    rwa [ht, N11_4Scw.wal_flk] at this

/-- **The crossing on the line of the chart.** -/
theorem cross_at {t : Side} (ht : departSide Φ.a t = Φ.s) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ StrictAntiOn g (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) ∧ g 1 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, z.d.f (realPt (t.sign * g s)) = up Φ Φ.a ((zoomEnd Φ.a (Φ.h Φ.a) z.u.1).run s)) ∧
      (∀ y, g 0 ≤ y → z.d.f (realPt (t.sign * y)) ∈ rst Φ z) ∧ ∀ y, 0 ≤ y → z.d.f (realPt (t.sign * y)) ∈ rst Φ z → g 0 ≤ y := by
  have h := T.r.1
  have hb := hbox T hz
  have bx := T.box hb
  set c := zoomEnd Φ.a (Φ.h Φ.a) z.u.1 with hc
  have ct : c.trace = zt Φ '' z.u.1.trace := N11_4Srd.zoom_trace _ _ _
  have zi : Function.Injective (zt Φ) := zm_inj _ _
  have zc : Continuous (zt Φ) := zm_cont _ _
  have hfe : Extended (zt Φ ∘ z.d.f) half (zt Φ '' z.d.region) := (N16_1Fin.mob_dilation (Real.exp_pos _) : N16_1Fin.Mob (zt Φ)).post h.good.2.2 h.good.2.1
  have hh : ∀ q, zt Φ q ∈ half ↔ q ∈ half := dilationHomeo_mem_half (Real.exp_pos _)
  have lf : z.d.launch = z.u.1.finish := (h.fresh hz).2.2
  have cs : c.start = zt Φ z.u.1.start := N62_6Fin.start_map' zc.continuousOn
  have cf : c.finish = zt Φ z.u.1.finish := N62_6Fin.finish_map' zc.continuousOn
  have l := N11_4Ssn.way_links h
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7⟩ := cross_order (t := t) hfe (by rintro _ ⟨q, hq, rfl⟩; exact (hh q).2 (h.good.2.2 hq)) bx.arc.simple
    (K := zt Φ '' rst Φ z) ((rst_cl).isCompact.image zc).isClosed ((rst_conn T hz).image _ zc.continuousOn) ((disjoint_image_iff zi).2 (rst_R T hz))
    (by rw [cf, ← lf]; rfl) (fun q hq e => N11_4Srh.launch_once h (busy hz) hq (by rw [cf, ← lf] at e; exact zi e))
    (by rw [cs]; exact mem_image_of_mem _ (Or.inr (by rw [← l.1]; exact ⟨1, I1, rfl⟩)))
    (fun s hs k => by
      obtain ⟨q, hq, e⟩ := k
      have sI : s ∈ I := ⟨hs.1.le, hs.2⟩
      have m : c.run s ∈ c.trace := ⟨s, sI, rfl⟩
      rw [ct, ← e] at m
      obtain ⟨q', hq', e'⟩ := m
      rw [zi e'] at hq'
      have : c.run s = c.run 0 := by rw [← e, u_rst T hz hq' hq]; exact cs.symm
      exact hs.1.ne' (bx.arc.simple sI I0 this))
    (by
      rw [ct]
      refine (disjoint_image_iff zi).2 (disjoint_right.2 fun p hp k => ?_)
      exact (N11_4Ssn.comp_sub h.region hp).2 (Or.inr (by rw [P_tr T hz]; exact Or.inr k)))
    (by
      rw [ct]; rintro ⟨q, hq, e⟩
      exact N15_6P.pole_not_half (e ▸ (hh q).2 (u_half T hz q hq)))
    (mem_image_of_mem _ (Or.inl (Or.inl (Or.inl (goal_ne T)))))
    (by
      rw [ct]; rintro ⟨q, hq, e⟩
      exact goal_ne T ((zi e : q = z.d.goal) ▸ u_half T hz q hq))
    (fun y hy => by
      rw [ct, ← image_union]
      refine mem_image_of_mem _ ?_
      rcases bank_at T hz ht hy with k | k
      · exact Or.inl (Or.inl (Or.inl (Or.inr k)))
      · rw [P_tr T hz] at k
        rcases k with k | k
        exacts [Or.inl (Or.inr k), Or.inr k])
  refine ⟨g, g1, g2, g3, g4, fun s hs => ?_, fun y hy => (zi.mem_set_image).1 (g6 y hy), fun y hy k => g7 y hy (mem_image_of_mem _ k)⟩
  rw [← g5 s hs]
  exact (N11_4Srd.up_zm Φ _ _).symm

end

end IGBlueprint.Lib.N11_4Sre
