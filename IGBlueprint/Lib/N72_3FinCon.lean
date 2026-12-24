import IGBlueprint.Lib.N72_3FinClk

/-!
# Node 72.3: contacts and disks of the joined band

A contact of the joined band is new (the image of a contact of the walls, visited after the collision) or old (an old contact on the retained part of the right bank).
`img_disk`, `old_disk`: disks of the walls and retained old disks are disks. `new_kind`, `old_kind`: a disk whose entrance is new is an image; a disk whose exit is old is
an old disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run disk_closed edge_times edge_free prec_iff disk_ne contact_on contact_of strip_after)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ : ℝ} {V C D B : Chamber}
  {z w : Sph} (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem z0 : realPt 0 ∉ (Z .right).trace := fun h1 => by
  have := h.wall_real (s := .right) (y := 0) ⟨by norm_num, le_rfl⟩ h1
  rw [h.root.endR] at this; exact h.q0.ne' (real_inj this)
theorem zq : realPt q ∉ (Z .left).trace := fun h1 => by
  have := h.wall_real (s := .left) ⟨h.q1.le, h.q0.le⟩ h1
  rw [h.root.endL] at this; exact h.q0.ne (real_inj this)

/-- The images of the contacts of the walls are off the old band. -/
theorem con_off (hw : w ∈ Z.contacts) : E w ∉ W.closed := fun h1 => by
  have a := h.disj_left hw.1 h1
  rw [a] at hw; exact h.z0 hw.2

theorem con_offX (hw : w ∈ Z.contacts) : E w ∉ X.trace := fun h1 => h.con_off hw (h.X_closed h1)

theorem con_filled (hw : w ∈ Z.contacts) : w ∈ (filled Z q).contacts := ⟨hw.1, h.wall_sub .right hw.2⟩

theorem V_leave : V.leave ∈ Z.contacts := by
  have h1 := h.V_disk.2.1
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  rw [h.fr_trace] at h2
  rcases h2 with h2 | ⟨y, hy, ey⟩
  · exact h2
  · have h3 := h.wall_real (s := .left) ⟨h.q1.le.trans hy.1, hy.2⟩ (ey ▸ h1.1)
    exact absurd (ey.symm.trans (h3.trans (h.root.endL.trans h.root.enter.symm))) (disk_ne h.V_disk)

/-- No contact of the walls is visited before the exit of the last disk. -/
theorem V_free (hw : w ∈ Z.contacts) : ft Y V.leave ≤ ft Y w := by
  by_contra hlt
  have hb := h.bkZ
  obtain ⟨l, hl, l1, l2⟩ := h.V_edge .left
  obtain ⟨m, hm, rfl⟩ := hw.1
  have h1 := (hb.prec (s := .left) h.V_leave.1 (run_mem _ hm)).2 (not_le.1 hlt).le
  have hs := (h.root.walls .left).2.1
  change (Z .left).run l = V.leave at l1
  rw [← l1, prec_iff hs ⟨hl.1, hl.2.le⟩ hm] at h1
  have h2 : l < m := h1.lt_of_ne fun e1 => by rw [← l1, e1] at hlt; exact hlt le_rfl
  have h3 : m < 1 := hm.2.lt_of_ne fun e1 => by
    rw [e1] at hw
    exact h.z0 (h.root.endL ▸ hw.2)
  exact edge_free h.root.weak.simple h.root.weak.order h.V_disk (s := .left) (by rw [l2]; exact ⟨m, ⟨h2, h3⟩, rfl⟩) (h.con_filled hw)

end

section
variable (hk : Two (whole X Y E) X Y E θ) (hn : AtFoot E W q n)

theorem AtFoot.on (hn : AtFoot E W q n) : E (realPt q) ∈ (W .right).trace := hn.run ▸ run_mem _ (nI hn)

/-- The retained part of the right bank is the part visited before the foot. -/
theorem tail_iff (h : Pair K e r r' t E W X R Y Z q V) (hn : AtFoot E W q n) (hz : z ∈ (W .right).trace) :
    z ∈ (W .right).run '' Icc n 1 ↔ ft X z ≤ ft X (E (realPt q)) := by
  have hs := (h.hW.1 .right).1
  have hb := h.bkW
  obtain ⟨u, hu, rfl⟩ := hz
  rw [← hb.prec (AtFoot.on hn) (run_mem _ hu), ← hn.run, prec_iff hs (nI hn) hu]
  constructor
  · rintro ⟨u', hu', e1⟩
    rw [← hs ⟨hn.mem.1.le.trans hu'.1, hu'.2⟩ hu e1]; exact hu'.1
  · exact fun h1 => ⟨u, ⟨h1, hu.2⟩, rfl⟩

include h hn

theorem con_cases (hz : z ∈ (join E Z W n).contacts) :
    (∃ w ∈ Z.contacts, E w = z) ∨ (z ∈ W.contacts ∧ z ∈ (W .right).run '' Icc n 1) := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  obtain ⟨h1, h2⟩ := hz
  rw [tL] at h1; rw [tR] at h2
  rcases h1 with ⟨a, ha, rfl⟩ | h1
  · rcases h2 with ⟨b, hb, e1⟩ | h2
    · have := h.old.inj (h.wall_cl _ hb) (h.wall_cl _ ha) e1
      exact Or.inl ⟨a, ⟨ha, this ▸ hb⟩, rfl⟩
    · exfalso
      have e1 := h.disj_left ha (bank_closed (tail_sub hn h2))
      rw [e1, ← h.W0 .right] at h2
      obtain ⟨u, hu, e2⟩ := h2
      have := (h.hW.1 .right).1 ⟨hn.mem.1.le.trans hu.1, hu.2⟩ mem0 e2
      linarith [hu.1, hn.mem.1]
  · rcases h2 with ⟨b, hb, rfl⟩ | h2
    · have e1 := h.disj_right hb (bank_closed h1)
      rw [e1] at h1; exact absurd h1 h.foot
    · exact Or.inr ⟨⟨h1, tail_sub hn h2⟩, h2⟩

theorem con_new (hw : w ∈ Z.contacts) : E w ∈ (join E Z W n).contacts := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  refine ⟨?_, ?_⟩
  · rw [tL]; exact Or.inl ⟨w, hw.1, rfl⟩
  · rw [tR]; exact Or.inl ⟨w, hw.2, rfl⟩

theorem con_old (h1 : z ∈ (W .left).trace) (h2 : z ∈ (W .right).run '' Icc n 1) : z ∈ (join E Z W n).contacts := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  refine ⟨?_, ?_⟩
  · rw [tL]; exact Or.inr h1
  · rw [tR]; exact Or.inr h2

/-- The points of the joined walks on the old path are on the old banks. -/
theorem side_old {s : Side} (hz : z ∈ (join E Z W n s).trace) (hX : z ∈ X.trace) : z ∈ (W s).trace := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  cases s
  · rw [tL] at hz
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · rw [h.wall_off hw (h.X_closed hX)]; exact h.end_bank .left
    · exact hz
  · rw [tR] at hz
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · rw [h.wall_off hw (h.X_closed hX)]; exact h.end_bank .right
    · exact tail_sub hn hz

theorem side_new {s : Side} (hz : z ∈ (join E Z W n s).trace) (hX : z ∉ X.trace) : ∃ w ∈ (Z s).trace, E w = z := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  cases s
  · rw [tL] at hz
    rcases hz with hz | hz
    exacts [hz, absurd (h.bank_X _ hz) hX]
  · rw [tR] at hz
    rcases hz with hz | hz
    exacts [hz, absurd (h.bank_X _ (tail_sub hn hz)) hX]

theorem side_img {s : Side} (hw : w ∈ (Z s).trace) : E w ∈ (join E Z W n s).trace := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  cases s
  · rw [tL]; exact Or.inl ⟨w, hw, rfl⟩
  · rw [tR]; exact Or.inl ⟨w, hw, rfl⟩

include hk

/-- **A disk of the walls gives a disk.** -/
theorem img_disk (hB : B ∈ Z.disks) : B.image E ∈ (join E Z W n).disks := by
  have hb := h.bkA hk hn
  have hz := h.bkZ
  have o1 := h.con_offX hB.1; have o2 := h.con_offX hB.2.1
  have y1 := h.wall_Y _ hB.1.1; have y2 := h.wall_Y _ hB.2.1.1
  have hlt := (hk.lt_new y1 y2 o1 o2).2 (hz.lt hB)
  have c1 := h.con_new hn hB.1; have c2 := h.con_new hn hB.2.1
  have hpr : ∀ s, (join E Z W n s).precedes (E B.leave) (E B.enter) := fun s => (hb.prec (contact_on s c2) (contact_on s c1)).2 hlt.le
  obtain ⟨f, hf, hfb⟩ := hB.2.2.2
  have hBh : B.U ⊆ half := h.root.disks B (by rw [h.root.split]; exact mem_insert_of_mem _ hB)
  have hcl : closure B.U ⊆ closure half := closure_mono hBh
  refine ⟨c1, c2, hpr, E ∘ f, strip_after hf (fun h2 => pole_not_half (hBh h2)) (h.Ec.mono hcl) (h.old.inj.mono hcl) fun z hz => ?_, fun s => ?_⟩
  · have h2 : E (pt z) ≠ pole := fun e1 => h.poleU ⟨_, hBh hz, e1⟩
    exact ⟨h2, h.old.ext.1.2.2.2.2 z (hBh hz) h2⟩
  · show (E ∘ f) '' s.physicalRay = _
    rw [image_comp, show f '' s.physicalRay = _ from hfb s]
    ext z
    refine Iff.trans ?_ (hb.mem_open (hpr s) fun e1 => hlt.ne' (congrArg _ e1)).symm
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hz.mem_edge hB).1 hw
      have ho : E w ∉ X.trace := fun h4 => by
        have h5 := h.wall_off h1 (h.X_closed h4)
        have h6 := (hz.prec (s := s) h1 (contact_on s hB.1)).1
        obtain ⟨u, hu, eu⟩ := contact_on s hB.1
        have h7 : (Z s).precedes B.enter w := by
          rw [h5, ← eu]; exact (prec_iff (h.root.walls s).2.1 hu mem1).2 hu.2
        exact absurd ((hz.prec (contact_on s hB.1) h1).1 h7) (not_le.2 h2)
      exact ⟨h.side_img hn h1, (hk.lt_new y1 (h.wall_Y s h1) o1 ho).2 h2, (hk.lt_new (h.wall_Y s h1) y2 ho o2).2 h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hzX : z ∉ X.trace := fun h4 => absurd (hk.ft_old h4).2 (not_le.2 ((hk.ft_new (hk.subY y1) o1).trans h2))
      obtain ⟨w, hw, rfl⟩ := h.side_new hn h1 hzX
      exact ⟨w, (hz.mem_edge hB).2 ⟨hw, (hk.lt_new y1 (h.wall_Y s hw) o1 hzX).1 h2, (hk.lt_new (h.wall_Y s hw) y2 hzX o2).1 h3⟩, rfl⟩

/-- **A retained old disk is a disk.** -/
theorem old_disk (hD : D ∈ W.disks) (ht : ft X D.leave ≤ ft X (E (realPt q))) : D ∈ (join E Z W n).disks := by
  have hbW : Bk (whole X Y E) W := ⟨fun s => (h.hW.1 s).1, fun s => (h.dnW hk s).back fun z hz => hk.subX (h.bank_X s hz)⟩
  have hl := h.bank_X _ hD.2.1.1
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  refine N60_4Fin.disk_same (t := ft (whole X Y E) D.leave) hbW (h.bkA hk hn) (fun s z _ hz hs => ?_) (fun s z hzA hz hs => ?_) hD le_rfl
  · cases s
    · rw [tL]; exact Or.inr hs
    · rw [tR]
      exact Or.inr ((h.tail_iff hn hs).2 (((hk.le_old (h.bank_X _ hs) hl).1 hz).trans ht))
  · refine h.side_old hn hs ?_
    by_contra hX
    exact absurd (hz.trans (hk.ft_old hl).2) (not_le.2 (hk.ft_new hzA hX))

end

end Pair

end IGBlueprint.Lib.N72_3Fin
