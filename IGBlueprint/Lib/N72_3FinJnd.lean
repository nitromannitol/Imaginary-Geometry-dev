import IGBlueprint.Lib.N72_3FinPai

/-!
# Node 72.3: the joined band

`Pair.joined`: for the time `n` of the foot on the right old bank the joined pair is a band, its closed band is the union of the image and of the old band, and the
complement is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem disk_closed edge_times)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

/-- The time of the foot on the right old bank. -/
structure AtFoot (E : SphereMap) (W : BankPair) (q n : ℝ) : Prop where
  mem : n ∈ Ioo (0 : ℝ) 1
  run : (W .right).run n = E (realPt q)
  img : (W .right).run '' Icc 0 n = E '' (realPt '' Icc q 0)

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n : ℝ} {V : Chamber}
  (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem PT (s : Side) : ∃ χ, Trk E (filled Z q s) 0 1 (push E Z q s) 0 1 χ :=
  Trk.of_map (h.root.weak.simple s) (h.Ec.mono (h.f_cl s)) (h.old.inj.mono (h.f_cl s))

theorem push_facts : Weak (push E Z q) ∧ (push E Z q).disks = (fun B => B.image E) '' (filled Z q).disks ∧
    (push E Z q).closed = E '' (filled Z q).closed ∧ (push E Z q).contacts = E '' (filled Z q).contacts ∧
    ∀ B ∈ (filled Z q).disks, ∀ s, ((push E Z q).across (B.image E) s).openTrace = E '' ((filled Z q).across B s).openTrace := by
  choose χ T using h.PT
  exact push_band h.root.weak h.root.disks h.strip h.poleU h.root.inside T

theorem ends (s : Side) : (filled Z q s).run 0 = pole ∧ (filled Z q s).run 1 = realPt 0 := by
  have a := h.root.weak.start s
  have b := h.root.weak.finish s
  exact ⟨a.trans (h.root.walls .left).1, b.trans h.root.endL⟩

/-- The time of the foot on the right side of the band from the root. -/
theorem exists_p : ∃ p ∈ Ioo (0 : ℝ) 1, (filled Z q .right).run p = realPt q ∧ (filled Z q .right).run '' Icc 0 p = (Z .right).trace ∧
    (filled Z q .right).run '' Icc p 1 = realPt '' Icc q 0 := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lineZ
  have hs := h.root.weak.simple .right
  rw [filled_right] at hs ⊢
  obtain ⟨p, hp, χ, ψ, T1, T2⟩ := Trk.of_join h.jointR (by rw [(h.root.walls .right).1, h.root.endR]; exact (real_ne q).symm)
    (by rw [l2, l3]; exact fun e1 => h.q0.ne (real_inj e1)) hs
  have i1 := T1.imageC
  have i2 := T2.imageC
  rw [image_id] at i1 i2
  exact ⟨p, hp, T1.runR.trans h.root.endR, i1, i2.trans l4⟩

theorem disj_left {z : Sph} (hz : z ∈ (Z .left).trace) (hW : E z ∈ W.closed) : z = realPt 0 := by
  obtain ⟨y, hy, rfl⟩ := h.common (h.wall_cl _ hz) hW
  exact (h.wall_real hy hz).trans h.root.endL

theorem disj_right {z : Sph} (hz : z ∈ (Z .right).trace) (hW : E z ∈ W.closed) : z = realPt q := by
  obtain ⟨y, hy, rfl⟩ := h.common (h.wall_cl _ hz) hW
  exact (h.wall_real hy hz).trans h.root.endR

/-- The common points of the image and the old band. -/
theorem inter : (push E Z q).closed ∩ W.closed = E '' (realPt '' Icc q 0) := by
  rw [h.push_facts.2.2.1]
  apply Subset.antisymm
  · rintro _ ⟨⟨z, hz, rfl⟩, h2⟩
    obtain ⟨y, hy, rfl⟩ := h.common (h.root.inside hz) h2
    exact ⟨_, ⟨y, h.closed_real hy hz, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨_, Or.inr (rim_of (s := .right) ?_), rfl⟩, h.lap_old ⟨h.q1.le.trans hy.1, hy.2⟩⟩
    rw [h.fr_trace]; exact Or.inr ⟨y, hy, rfl⟩

end

section
variable (hn : AtFoot E W q n)
include h hn

omit h hn in
theorem nI (h : AtFoot E W q n) : n ∈ I := ⟨h.mem.1.le, h.mem.2.le⟩

omit h in
theorem tail_tr : ((W .right).part n 1).trace = (W .right).run '' Icc n 1 := N15_1.trace_part _ hn.mem.1.le hn.mem.2.le le_rfl
theorem tail_ends : ((W .right).part n 1).start = E (realPt q) ∧ ((W .right).part n 1).finish = pole := by
  exact ⟨(N60_4Fin.part_start _ _ _).trans hn.run, (N60_4Fin.part_finish _ _ _).trans (h.W1 _)⟩

theorem tail_simple : ((W .right).part n 1).Simple := by
  obtain ⟨χ, T⟩ := Trk.of_part (h.hW.1 .right).1 (nI hn) mem1 hn.mem.2
  intro u hu v hv huv
  obtain ⟨u', hu', rfl⟩ := T.surj hu
  obtain ⟨v', hv', rfl⟩ := T.surj hv
  rw [T.run _ hu', T.run _ hv'] at huv
  rw [(h.hW.1 .right).1 (T.inI hu') (T.inI hv') huv]

omit h in
theorem tail_sub {z : Sph} (hz : z ∈ (W .right).run '' Icc n 1) : z ∈ (W .right).trace := by
  obtain ⟨u, hu, rfl⟩ := hz; exact run_mem _ ⟨hn.mem.1.le.trans hu.1, hu.2⟩

/-- **The joined walks.** -/
theorem J_facts : (∀ s, (join E Z W n s).Simple ∧ (join E Z W n s).run 0 = pt 0 ∧ (join E Z W n s).run 1 = pole) ∧
    (join E Z W n .left).trace = E '' (Z .left).trace ∪ (W .left).trace ∧
    (join E Z W n .right).trace = E '' (Z .right).trace ∪ (W .right).run '' Icc n 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := h.mapF .left
  obtain ⟨b1, b2, b3, b4⟩ := h.mapF .right
  obtain ⟨t1, t2⟩ := h.tail_ends hn
  have e1 : ((Z .left).map E).finish = (W .left).start := by rw [a2, h.root.endL]; exact (h.W0 .left).symm
  have e2 : ((Z .right).map E).finish = ((W .right).part n 1).start := by rw [b2, h.root.endR, t1]
  have s1 := N7_3Fin.simple_join e1 a4 (h.hW.1 .left).1 fun p hp hp' => by
    rw [a3] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [h.disj_left hz (bank_closed hp')]; exact (h.W0 .left).symm
  have s2 := N7_3Fin.simple_join e2 b4 (h.tail_simple hn) fun p hp hp' => by
    rw [b3] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [tail_tr hn] at hp'
    rw [h.disj_right hz (bank_closed (tail_sub hn hp')), t1]
  obtain ⟨p1, -, _, _, T1, T2⟩ := Trk.of_join e1 (by rw [a1, a2, h.root.endL]; exact fun e3 => (real_ne 0).symm (h.old.inj N17_2Chart.pole_mem (real_cl 0) e3))
    (by rw [show (W .left).start = _ from h.W0 _, show (W .left).finish = _ from h.W1 _]; exact fun e3 => (h.hW.1 .left).1.ne mem0 mem1 zero_ne_one ((h.W0 _).trans (e3.trans (h.W1 _).symm))) s1
  obtain ⟨p2, -, _, _, T3, T4⟩ := Trk.of_join e2 (by rw [b1, b2, h.root.endR]; exact fun e3 => (real_ne q).symm (h.old.inj N17_2Chart.pole_mem (real_cl q) e3))
    (by rw [t1, t2, ← hn.run, ← h.W1 .right]; exact fun e3 => hn.mem.2.ne ((h.hW.1 .right).1 (nI hn) mem1 e3)) s2
  refine ⟨fun s => ?_, ?_, ?_⟩
  · cases s
    · exact ⟨s1, T1.runL.trans (a1.trans h.old.pole), T2.runR.trans (h.W1 _)⟩
    · exact ⟨s2, T3.runL.trans (b1.trans h.old.pole), T4.runR.trans t2⟩
  · rw [join_left, N7_3Fin.trace_join e1, a3]
  · rw [join_right, N7_3Fin.trace_join e2, b3, tail_tr hn]

end

end Pair

end IGBlueprint.Lib.N72_3Fin
