import IGBlueprint.Lib.N11_4SreSet
import IGBlueprint.Lib.N11_4SreWal

/-! # Node 11.4, the middle of the two walks: `OrderStep₀`

The order for the gate `0`, before the first stroke: from the launch point on, on the side of the wall, the chart shows first the crossing, backwards, then only `N`, up to
the last point where the path touches the wall, and from there on the wall, up to the goal. The far ends of the two arcs, the launch point and the goal are joined over `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Src (zt)
open IGBlueprint.Lib.N11_4Srg (sign_sq)
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg seg_ends seg_trace)
open IGBlueprint.Lib.N12_2Fin (tip)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

theorem side_chart (Φ : Strand A) : sideOf Φ 0 = N11_4Sdp.chartSide Φ.i Φ.s ∧ departSide Φ.a (sideOf Φ 0) = Φ.s := by
  unfold sideOf Strand.a N11_4Sdp.chartSide endA departSide
  cases Φ.i <;> cases Φ.s <;> exact ⟨rfl, rfl⟩

/-- The arc of the wall. -/
theorem ray_arc (S : Sound Φ) : (rayArc Φ.J₀ Φ.s).Simple ∧ (rayArc Φ.J₀ Φ.s).start = tip Φ.a ∧ (rayArc Φ.J₀ Φ.s).run 1 ∈ extendedLevel Φ.a (-(20 * Φ.L)) ∧
    (∀ p ∈ (rayArc Φ.J₀ Φ.s).trace, p ∈ closure Φ.s.physicalRay ∧ p ∈ Φ.a.near (-(21 * Φ.L))) ∧
      ∀ p ∈ closure Φ.s.physicalRay, p ∈ Φ.a.near (-(6 * Φ.L)) → p ∈ (rayArc Φ.J₀ Φ.s).trace := by
  have L0 := N11_4Srb.pos_of S
  have bas := S.b₀
  obtain ⟨x, B⟩ := N11_4Src.ray_bank bas.ok.pos (J := Φ.J₀) Φ.s
  rw [bas.at_, bas.len] at B
  obtain ⟨cF, iF, F0, F1, tr⟩ := N11_4Src.ray_dir Φ.a Φ.s
  set F := N11_4Sdj.dir true Φ.a (alongRay Φ.s).run with hF
  have mem : ∀ q, q ∈ (rayArc Φ.J₀ Φ.s).trace ↔ ∃ u ∈ Icc 0 x, F u = q := fun q => by
    rw [B.eq, seg_trace cF I0 B.hi, uIcc_of_le B.lt.le]; exact Iff.rfl
  refine ⟨?_, ?_, ?_, fun p hp => ?_, fun p hp hn => ?_⟩
  · rw [B.eq]; exact N11_4Sdj.simple_part iF cF I0 B.hi B.lt
  · rw [B.eq, (seg_ends cF I0 B.hi).1, F0]
  · show (rayArc Φ.J₀ Φ.s).finish ∈ _
    rw [B.eq, (seg_ends cF I0 B.hi).2]; exact B.lev
  · obtain ⟨u, hu, rfl⟩ := (mem p).1 hp
    exact ⟨tr ▸ mem_image_of_mem F (N11_4Sdj.mem_I I0 B.hi hu), B.first u hu⟩
  · rw [← tr] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact (mem _).2 ⟨u, ⟨hu.1, not_lt.1 fun k => B.late u ⟨k.le, hu.2⟩ hn⟩, rfl⟩

section
variable (T : N11_4Src.Sit Φ N₀ B₀ z N C) (hz : z.μ = .fresh)
include T hz

/-- **The wall on the line of the chart**: from the last point where the path touches it. -/
theorem wall_at : ∃ s₁ ∈ Ico (0 : ℝ) 1, up Φ Φ.a ((rayArc Φ.J₀ Φ.s).run s₁) ∈ z.P.trace ∧ up Φ Φ.a ((rayArc Φ.J₀ Φ.s).run s₁) ∈ wal Φ z.y ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc s₁ 1) ∧ StrictMonoOn g (Icc s₁ 1) ∧ (∀ s ∈ Icc s₁ 1, 0 ≤ g s) ∧
      (∀ s ∈ Icc s₁ 1, z.d.f (realPt ((sideOf Φ 0).sign * g s)) = up Φ Φ.a ((rayArc Φ.J₀ Φ.s).run s)) ∧
        ∀ y, 0 ≤ y → y ≤ g s₁ → z.d.f (realPt ((sideOf Φ 0).sign * y)) ∈ wal Φ z.y → z.d.f (realPt ((sideOf Φ 0).sign * y)) ∈ z.P.trace := by
  have L0 := T.L0
  have h := T.r.1
  have hb := hbox T hz
  obtain ⟨a1, a2, a3, a4, a5⟩ := ray_arc T.S
  set c := rayArc Φ.J₀ Φ.s with hc
  obtain ⟨φ, V, Ln, hw, hr⟩ := h.lane
  have S := N11_4Sqq.sit_of h (busy hz) (goal_off T hz) Ln hw hr
  rw [← (side_chart Φ).1] at S
  set t := sideOf Φ 0 with ht
  have wi : wal Φ z.y = φ '' (alongRay t).trace := by rw [ht, (side_chart Φ).1]; exact N11_4Sqq.wal_img Ln
  have eg : z.d.f pole = φ pole := by
    rw [Ln.goal, N11_4Ssn.ends_turn, ← h.goal]; rfl
  have hW : ∀ p ∈ wal Φ z.y, p ≠ φ pole → ∃ r : ℝ, 0 ≤ t.sign * r ∧ φ (realPt r) = p := fun p hp hn => by
    rw [wi, N7_3Fin.alongRay_trace] at hp
    obtain ⟨q, rfl | ⟨r, h1, rfl⟩, rfl⟩ := hp
    · exact absurd rfl hn
    · exact ⟨r, h1, rfl⟩
  have ts := sign_sq t
  obtain ⟨r₀, r1, r2, r3, g, g1, g2, g3, g4, g5⟩ := wall_order S h.good.2.1 eg (by
    show z.d.launch ∈ _
    rw [← P_fin T hz]; exact ⟨1, I1, rfl⟩) hW
  -- the arc in the parameter of the chart
  have uc : Continuous (up Φ Φ.a) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have ui : Function.Injective (up Φ Φ.a) := N6_5.dilation_inj (Real.exp_pos _).ne'
  have zu : ∀ p, zt Φ (up Φ Φ.a p) = p := N11_4Srd.zm_up Φ _
  have onw : ∀ s ∈ I, up Φ Φ.a (c.run s) ∈ wal Φ z.y := fun s hs => by
    obtain ⟨k1, k2⟩ := a4 _ ⟨s, hs, rfl⟩
    refine ((N11_4Sha.ray_wal h.around.first (N11_4Sqq.boxed_le hb)).symm.subset ⟨N11_4Src.ray_zm.1 (?_ : zt Φ _ ∈ _), ?_⟩).1
    · rw [zu]; exact k1
    · refine near_mono (by linarith) ((N11_4Src.zt_near Φ _ (-(21 * Φ.L))).1 ?_)
      rw [zu]; exact k2
  have npole : ∀ s ∈ I, up Φ Φ.a (c.run s) ≠ φ pole := fun s hs k => by
    have k2 := (a4 _ ⟨s, hs, rfl⟩).2
    have k3 : c.run s = tip Φ.b := by
      rw [← zu (c.run s), k, Ln.goal, N11_4Ssn.ends_turn, N11_4Sdj.turn_zero]; exact N11_4Src.zt_tip _ _
    rw [k3] at k2
    have := N11_4Ssa.tip_far Φ.b (-(21 * Φ.L))
    rw [show oth Φ.b = Φ.a from N11_4Sdj.oth_B _] at this
    exact this k2
  obtain ⟨k, k1, k2, k3⟩ := par (t := t) S.chart.2 S.inj (F := fun s => up Φ Φ.a (c.run s)) (uc.comp_continuousOn (N11_3Fin.run_cont c))
    (fun a ha b hb e => a1 ha hb (ui e)) (fun s hs => by
      obtain ⟨r, h1, h2⟩ := hW _ (onw s hs) (npole s hs)
      exact ⟨t.sign * r, h1, by rw [← mul_assoc, ts, one_mul]; exact h2⟩) (by
      show up Φ Φ.a c.start = _
      have := N11_4Srd.up_zm Φ Φ.a (tip Φ.a)
      rw [show zm Φ.a (Φ.h Φ.a) (tip Φ.a) = tip Φ.a from N11_4Src.zt_tip Φ Φ.a] at this
      rw [a2, Ln.launch, N11_4Sdj.turn_zero]; exact this)
  -- the point of contact
  have q1 : φ (realPt (t.sign * r₀)) ∈ wal Φ z.y := S.own _ (by rw [← mul_assoc, ts, one_mul]; exact r1)
  have q2 := P_near T hz _ r2
  obtain ⟨s₁, s1, s2⟩ : zt Φ (φ (realPt (t.sign * r₀))) ∈ c.trace :=
    a5 _ (N11_4Src.ray_zm.2 (wal_ray T hz q1 (near_mono (by linarith) q2))) (near_mono (by linarith) q2)
  have s3 : up Φ Φ.a (c.run s₁) = φ (realPt (t.sign * r₀)) := by rw [s2]; exact N11_4Srd.up_zm Φ _ _
  have s4 : s₁ < 1 := lt_of_le_of_ne s1.2 fun e => by
    rw [e] at s2
    rw [← s2] at q2
    exact N11_4Srb.not_level (near_mono (by linarith) q2) a3
  have s5 : k s₁ = r₀ := by
    have := S.inj (realPt_mem _) (realPt_mem _) ((k3 s₁ s1).2.trans s3)
    have := congrArg (t.sign * ·) (Complex.ofReal_injective (OnePoint.coe_injective this))
    simpa only [← mul_assoc, ts, one_mul] using this
  have sub : ∀ s ∈ Icc s₁ 1, s ∈ I := fun s hs => ⟨s1.1.trans hs.1, hs.2⟩
  have km : ∀ s ∈ Icc s₁ 1, k s ∈ Ici r₀ := fun s hs => by
    rw [← s5]; exact k2.monotoneOn s1 (sub s hs) hs.1
  refine ⟨s₁, ⟨s1.1, s4⟩, s3 ▸ r2, s3 ▸ q1, fun s => g (k s), g1.comp (k1.mono sub) km, fun a ha b hb hab => g2 (km a ha) (km b hb) (k2 (sub a ha) (sub b hb) hab),
    fun s hs => g3.trans (g2.monotoneOn self_mem_Ici (km s hs) (km s hs)), fun s hs => (g4 _ (km s hs)).trans (k3 s (sub s hs)).2, fun y h1 h2 h3 => ?_⟩
  simp only [s5] at h2
  exact g5 y h1 h2 h3

/-- **The order for the gate `0`.** -/
theorem order_at : Order Φ z 0 N C (rayArc Φ.J₀ Φ.s) (zoomEnd Φ.a (Φ.h Φ.a) z.u.1) := by
  have L0 := T.L0
  have h := T.r.1
  have hb := hbox T hz
  have bx := T.box hb
  have ts := sign_sq (sideOf Φ 0)
  have sq : ∀ r : ℝ, (sideOf Φ 0).sign * ((sideOf Φ 0).sign * r) = r := fun r => by rw [← mul_assoc, ts, one_mul]
  obtain ⟨-, -, a3, -, -⟩ := ray_arc T.S
  obtain ⟨s₁, s1, p1, p2, g, g1, g2, g3, g4, g5⟩ := wall_at T hz
  obtain ⟨u, u1, u2, u3, u4, u5, u6, u7⟩ := cross_at T hz (side_chart Φ).2
  have m1 : s₁ ∈ Icc s₁ 1 := ⟨le_rfl, s1.2.le⟩
  have m2 : (1 : ℝ) ∈ Icc s₁ 1 := ⟨s1.2.le, le_rfl⟩
  have toN : ∀ p ∈ z.P.trace, p ∈ rst Φ z → p ∈ up Φ Φ.a '' N := fun p hp hr => by
    refine ⟨zt Φ p, bx.out p ?_, N11_4Srd.up_zm Φ _ p⟩
    rw [P_tr T hz] at hp
    rcases hp with hp | hp
    · exact hp
    · rw [u_rst T hz hp hr, ← (N11_4Ssn.way_links h).1]; exact ⟨1, I1, rfl⟩
  have wr : ∀ p ∈ wal Φ z.y, p ∈ rst Φ z := fun p hp => Or.inl (Or.inl (Or.inr hp))
  have le : u 0 ≤ g s₁ := u7 _ (g3 _ m1) (by rw [g4 _ m1]; exact wr _ p2)
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := spine_at T hz (B := {pole, realPt ((sideOf Φ 0).sign * g 1)})
    (by rintro p (rfl | rfl); exacts [N17_2Chart.pole_mem, realPt_mem _]) (by
      rintro p (rfl | rfl)
      · have : z.d.f pole = tip Φ.b := (h.goal : z.d.f pole = _).trans (N11_4Sdj.turn_zero _)
        rw [this, N11_4Src.zt_tip, show oth Φ.a = Φ.b from N11_4Sdj.oth_A _]
        exact N12_2Fin.tip_near _ _
      · rw [g4 _ m2, show zt Φ (up Φ Φ.a _) = _ from N11_4Srd.zm_up Φ _ _]
        exact N11_4Srl.far_near (d' := 20 * Φ.L) (by linarith) fun k => N11_4Srb.not_level k a3)
  refine ⟨s₁, 0, fun s => (sideOf Φ 0).sign * g s, fun s => (sideOf Φ 0).sign * u s, ?_, bx.arc.start, ?_, D, d1, d2, ?_, d4, d5 (Or.inr rfl), ?_, fun _ => d5 (Or.inl rfl)⟩
  · obtain ⟨q, hq, e⟩ := toN _ p1 (wr _ p2)
    exact N6_5.dilation_inj (Real.exp_pos _).ne' e ▸ hq
  · rw [ite_eq_right (by decide)]
    refine ⟨⟨s1, continuousOn_const.mul g1, fun s hs => ?_, ?_, g4⟩, ⟨⟨le_rfl, zero_lt_one⟩, continuousOn_const.mul u1, fun s hs => ?_, ?_, u5⟩, ?_, fun r h1 h2 => ?_⟩
    · rw [sq]; exact g3 s hs
    · simp only [sq, ite_true]; exact g2
    · rw [sq]; exact u3 s hs
    · simp only [sq]; exact u2
    · rw [sq, sq]; exact le
    · rw [sq] at h1 h2
      have h0 : 0 ≤ (sideOf Φ 0).sign * r := (u3 0 ⟨le_rfl, zero_le_one⟩).trans h1
      have k1 := u6 _ h1
      have k2 := bank_at T hz (side_chart Φ).2 h0
      have k3 := g5 _ h0 h2
      rw [sq] at k1 k2 k3
      exact toN _ (k2.elim k3 id) k1
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, d3 p hp, N11_4Srd.up_zm Φ _ _⟩
  · simp only [u4, mul_zero, N7_3Fin.realPt_zero]; exact d4

end

/-- **`OrderStep₀`: the order for the gate `0`.** -/
theorem orderStep₀ : N11_4Sqg.OrderStep₀ := by
  intro A Φ N₀ B₀ z N C S H r hz
  have e2 : arc₂ Φ 0 (key Φ z) = zoomEnd Φ.a (Φ.h Φ.a) z.u.1 := by unfold arc₂ arcY; exact ite_eq_left (r.1.fresh hz).1
  rw [e2, show arc₁ Φ 0 (key Φ z) = rayArc Φ.J₀ Φ.s from ite_eq_left rfl]
  exact order_at ⟨S, H, r⟩ hz

end IGBlueprint.Lib.N11_4Sre
