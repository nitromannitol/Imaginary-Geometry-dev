import IGBlueprint.Lib.N72_3FinJnd
import IGBlueprint.Lib.N64_5FinRes

/-!
# Node 72.3: the joined band

`Pair.joined`: the joined pair is a band, its closed band is the union of the image and of the old band, and the complement is connected. By the plane theorem of 64.5
(`N64_5Fin.Glu.main`).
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

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n : ℝ} {V : Chamber}
  (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem V_disk : V ∈ (filled Z q).disks := by rw [h.root.split]; exact mem_insert _ _

/-- The edges of the last disk go up to the root. -/
theorem V_edge (s : Side) : ∃ l ∈ Ico (0 : ℝ) 1, (filled Z q s).run l = V.leave ∧ ((filled Z q).across V s).openTrace = (filled Z q s).run '' Ioo l 1 := by
  obtain ⟨l, hl, u, hu, hlu, e1, e2, e3⟩ := edge_times (h.root.weak.simple s) h.V_disk
  have : u = 1 := h.root.weak.simple s hu mem1 (e2.trans (h.root.enter.trans (h.ends s).2.symm))
  subst this
  exact ⟨l, ⟨hl.1, hlu⟩, e1, e3⟩

theorem V_before {l p : ℝ} (hl : l ∈ Ico (0 : ℝ) 1) (e1 : (filled Z q .right).run l = V.leave)
    (h1 : (filled Z q .right).run '' Icc p 1 = realPt '' Icc q 0) : l < p := by
  by_contra hn
  have h2 : V.leave ∈ realPt '' Icc q 0 := by rw [← h1, ← e1]; exact ⟨l, ⟨not_lt.1 hn, hl.2.le⟩, rfl⟩
  obtain ⟨y, hy, ey⟩ := h2
  have h3 : V.leave ∈ (Z .left).trace := h.V_disk.2.1.1
  have h4 := h.wall_real (s := .left) ⟨h.q1.le.trans hy.1, hy.2⟩ (ey ▸ h3)
  rw [ey, h.root.endL, ← (h.ends .right).2, ← e1] at h4
  exact hl.2.ne (h.root.weak.simple .right ⟨hl.1, hl.2.le⟩ mem1 h4)

theorem push_conn : IsPreconnected (push E Z q).closedᶜ := by
  rw [h.push_facts.2.2.1]
  exact image_conn h.strip (p := north (-1)) (fun h1 => south_out (h.imgcl (h.clU ▸ h1))) (band_closed _) h.root.inside
    (Or.inr (rim_of (s := .left) ((h.ends .left).1 ▸ run_mem _ mem0))) h.root.conn

end

section
variable (hn : AtFoot E W q n)
include h hn

theorem glu : ∃ l' o D M N a χ ψ, Glu .right (push E Z q) W (join E Z W n) l' o D M N a χ ψ := by
  choose χ T using h.PT
  obtain ⟨hw, hd, hc, hk, hed⟩ := h.push_facts
  obtain ⟨p, hp, p1, p2, p3⟩ := h.exists_p
  have hpI : p ∈ I := ⟨hp.1.le, hp.2.le⟩
  obtain ⟨l, hl, l1, l2⟩ := h.V_edge .right
  obtain ⟨o, ho, o1, o2⟩ := h.V_edge .left
  have hlI : l ∈ I := ⟨hl.1, hl.2.le⟩
  have hoI : o ∈ I := ⟨ho.1, ho.2.le⟩
  have hlp := h.V_before hl l1 p3
  obtain ⟨hJ, tL, tR⟩ := h.J_facts hn
  have hP0 : ∀ s, (push E Z q s).run 0 = pt 0 := fun s => (T s).runL.trans ((congrArg E (h.ends s).1).trans h.old.pole)
  have hP1 : ∀ s, (push E Z q s).run 1 = E (realPt 0) := fun s => (T s).runR.trans (congrArg E (h.ends s).2)
  have lt1 : ∀ s, ∀ r ∈ I, r < 1 → χ s r ∈ Ico (0 : ℝ) 1 := fun s r hr hr1 =>
    ⟨((T s).mem hr).1, by have := (T s).mono hr mem1 hr1; rwa [(T s).right] at this⟩
  have edge : ∀ s, ∀ r ∈ I, r < 1 → ((filled Z q).across V s).openTrace = (filled Z q s).run '' Ioo r 1 →
      ((push E Z q).across (V.image E) s).openTrace = (push E Z q s).run '' Ioo (χ s r) 1 := fun s r hr hr1 e1 => by
    have h2 := ((T s).sub hr mem1 hr1).image
    rw [(T s).right] at h2
    rw [hed V h.V_disk, e1, h2]
  have mlt : χ .right p < 1 := (lt1 .right p hpI hp.2).2
  have m0 : 0 < χ .right p := by have := (T .right).mono mem0 hpI hp.1; rwa [(T .right).left] at this
  have mE : (push E Z q .right).run (χ .right p) = E (realPt q) := by rw [(T .right).run _ hpI, p1]
  have imgR : (push E Z q .right).run '' Icc 0 (χ .right p) = E '' (Z .right).trace := by
    have := ((T .right).sub mem0 hpI hp.1).imageC
    rwa [(T .right).left, p2] at this
  have imgS : (push E Z q .right).run '' Icc (χ .right p) 1 = E '' (realPt '' Icc q 0) := by
    have := ((T .right).sub hpI mem1 hp.2).imageC
    rwa [(T .right).right, p3] at this
  have imgL : (push E Z q .left).run '' Icc 0 1 = E '' (Z .left).trace := (T .left).imageC
  -- the lid
  have hlid : Lid .right (push E Z q) (χ .right l) (χ .left o) (V.image E) := by
    refine ⟨hw, band_closed _, h.push_conn, lt1 _ _ hlI hl.2, lt1 _ _ hoI ho.2, ?_, by rw [hd]; exact ⟨V, h.V_disk, rfl⟩, ?_, ?_, edge _ _ hlI hl.2 l2,
      edge _ _ hoI ho.2 o2⟩
    · show _ = (push E Z q .left).run (χ .left o)
      rw [(T _).run _ hlI, (T _).run _ hoI, l1, o1]
    · rw [(T _).run _ hlI, l1]; rfl
    · rw [hP1]; exact congrArg E h.root.enter
  -- the times of the two joints
  obtain ⟨a, ha, ea⟩ : E (realPt q) ∈ (join E Z W n .right).trace := by rw [tR]; exact Or.inr ⟨n, ⟨le_rfl, hn.mem.2.le⟩, hn.run⟩
  obtain ⟨b, hb, eb⟩ : E (realPt 0) ∈ (join E Z W n .left).trace := by rw [tL]; exact Or.inr (h.W0 .left ▸ run_mem _ mem0)
  have ne0 : ∀ y, E (realPt y) ≠ pt 0 := fun y e1 => real_ne y (h.old.inj (real_cl y) N17_2Chart.pole_mem (e1.trans h.old.pole.symm))
  have a0 : 0 < a := ha.1.lt_of_ne fun e1 => ne0 q (by rw [← ea, ← e1, (hJ _).2.1])
  have b0 : 0 < b := hb.1.lt_of_ne fun e1 => ne0 0 (by rw [← eb, ← e1, (hJ _).2.1])
  have a1 : a < 1 := ha.2.lt_of_ne fun e1 => by
    rw [e1, (hJ _).2.2, ← h.W1 .right, ← hn.run] at ea
    exact hn.mem.2.ne' ((h.hW.1 .right).1 mem1 (nI hn) ea)
  have b1 : b < 1 := hb.2.lt_of_ne fun e1 => by
    rw [e1, (hJ _).2.2, ← h.W1 .left, ← h.W0 .left] at eb
    exact one_ne_zero ((h.hW.1 .left).1 mem1 mem0 eb)
  obtain ⟨φ₁, S₁⟩ := Trk.of_sub (F := id) (hw.simple .right) (hJ .right).1 mem0 ((T .right).mem hpI) m0 mem0 ha a0 continuousOn_id (injOn_id _)
    (by rw [image_id, imgR, tR]; exact subset_union_left) ((hP0 _).trans (hJ _).2.1.symm) (mE.trans ea.symm)
  obtain ⟨φ₂, S₂⟩ := Trk.of_sub (F := id) (h.hW.1 .right).1 (hJ .right).1 (nI hn) mem1 hn.mem.2 ha mem1 a1 continuousOn_id (injOn_id _)
    (by rw [image_id, tR]; exact subset_union_right) (hn.run.trans ea.symm) ((h.W1 _).trans (hJ _).2.2.symm)
  obtain ⟨φ₃, S₃⟩ := Trk.of_sub (F := id) (hw.simple .left) (hJ .left).1 mem0 mem1 zero_lt_one mem0 hb b0 continuousOn_id (injOn_id _)
    (by rw [image_id, imgL, tL]; exact subset_union_left) ((hP0 _).trans (hJ _).2.1.symm) ((hP1 _).trans eb.symm)
  obtain ⟨φ₄, S₄⟩ := Trk.of_sub (F := id) (h.hW.1 .left).1 (hJ .left).1 mem0 mem1 zero_lt_one hb mem1 b1 continuousOn_id (injOn_id _)
    (by rw [image_id, tL]; exact subset_union_right) ((h.W0 _).trans eb.symm) ((h.W1 _).trans (hJ _).2.2.symm)
  have hT₁ : ∀ s, ∃ φ, Trk id (push E Z q s) 0 (pick .right (χ .right p) 1 s) (join E Z W n s) 0 (pick .right a b s) φ := fun s => by
    cases s
    exacts [⟨φ₃, S₃⟩, ⟨φ₁, S₁⟩]
  have hT₂ : ∀ s, ∃ φ, Trk id (W s) (pick .right n 0 s) 1 (join E Z W n s) (pick .right a b s) 1 φ := fun s => by
    cases s
    exacts [⟨φ₄, S₄⟩, ⟨φ₂, S₂⟩]
  choose Φ₁ T₁ using hT₁
  choose Φ₂ T₂ using hT₂
  refine ⟨_, _, _, pick .right (χ .right p) 1, pick .right n 0, pick .right a b, Φ₁, Φ₂, hlid, weak_of h.hW, h.hW.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected, ?_, h.old.enc.2.2.1,
    h.W1 _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, fun u hu h1 => ?_, fun s => (hJ s).1, T₁, T₂⟩
  · rw [hc]; exact (image_mono h.root.inside).trans h.imgcl
  · rw [pick_self]; exact (T .right).mono hlI hpI hlp
  · rw [pick_self]; exact mlt
  · rw [pick_self]; exact hn.mem.1
  · rw [pick_self, imgS, h.inter]
  · rw [pick_self, hn.img, h.inter]
  · change (push E Z q .left).run u ∈ W.closed at h1
    obtain ⟨v, hv, rfl⟩ := (T .left).surj ⟨hu.1, hu.2.le⟩
    rw [(T .left).run _ hv] at h1
    have h2 := h.disj_left (run_mem (Z .left) hv) h1
    have h3 : v = 1 := (h.root.walls .left).2.1 hv mem1 (h2.trans h.root.endL.symm)
    rw [h3, (T .left).right] at hu
    exact lt_irrefl _ hu.2

/-- **The joined band.** -/
theorem joined : Weak (join E Z W n) ∧ (join E Z W n).closed = E '' (filled Z q).closed ∪ W.closed ∧ IsPreconnected (join E Z W n).closedᶜ := by
  obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := h.glu hn
  have := hg.main
  rwa [h.push_facts.2.2.1] at this

theorem joined_cl : (join E Z W n).closed ⊆ closure half := by
  rw [(h.joined hn).2.1]; exact union_subset ((image_mono h.root.inside).trans h.imgcl) h.old.enc.2.2.1

end

end Pair

end IGBlueprint.Lib.N72_3Fin
