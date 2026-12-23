import IGBlueprint.Lib.N50_2FinStd
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 50.2: the image of the late part of a strip path is a band, second part

`Bbd.pre`: the image of the late path runs through the images of the late lenses in the order of the banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N47_2Fin (Pre)
open IGBlueprint.Lib.N48_4Fin (stp sig_mem i0 i1 lt_sig sig_lt)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

local notation "I" => unitInterval

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} {Φ : SphereMap} {H : Wls a c T B φ S Z u w P} {V l l' : Lens} {s s' : Side} {r r' y y' : ℝ}

/-- The closed time interval of a lens. -/
theorem Wls.tile (H : Wls a c T B φ S Z u w P) (hl : l ∈ T) (hr : r ∈ Icc (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l 1))) :
    ∃ v ∈ I, Real.sigmoid (φ l v) = r := by
  rcases hr.1.eq_or_lt with h | h
  · exact ⟨0, i0, h⟩
  rcases hr.2.eq_or_lt with h' | h'
  · exact ⟨1, i1, h'.symm⟩
  · obtain ⟨v, hv, e⟩ := H.run.toBase.tile hl ⟨h, h'⟩
    exact ⟨v, Ioo_subset_Icc_self hv, e⟩

/-- The walls of a lens are visited in the time of the lens. -/
theorem Wls.wall_time (H : Wls a c T B φ S Z u w P) (hl : l ∈ T) (hy : y ∈ Icc (u s l) (w s l)) :
    ∃ v ∈ I, stp S (Real.sigmoid (φ l v)) = lineArc (wl a c s).pos y := by
  have W := H.wal s
  have hP := H.pst s
  rcases hy.1.eq_or_lt with h | h
  · exact ⟨1, i1, h ▸ (hP.con _ (H.sI _) _ (W.uZ l hl)).2 (hP.at1 l hl)⟩
  rcases hy.2.eq_or_lt with h' | h'
  · exact ⟨0, i0, h' ▸ (hP.con _ (H.sI _) _ (W.wZ l hl)).2 (hP.at0 l hl)⟩
  · obtain ⟨r, hr, e⟩ := H.run.covers W hP ⟨(H.uI hl s).1.trans hy.1, hy.2.trans (H.wI hl s).2⟩
    obtain ⟨v, hv, rfl⟩ := H.run.wall_time W hl ⟨h, h'⟩ hr e
    exact ⟨v, Ioo_subset_Icc_self hv, e⟩

namespace Bbd
variable {M : Pct Φ H V} {Z' : BankPair} {ψ : Side → ℝ → ℝ} {X' : Curve} {χ : ℝ → ℝ} (N : Bbd M Z' ψ X' χ) {z : Sph}
include N

/-- The times of a late lens. -/
theorem firsts (hl : l ∈ lateT T φ V) : X'.firstTime {Φ l.exit} = χ (Real.sigmoid (φ l 0)) ∧ X'.firstTime {Φ l.entry} = χ (Real.sigmoid (φ l 1)) := by
  have hP := H.pst .left
  have W := H.wal .left
  constructor
  · rw [M.ex_s hl.1]
    exact N.path.first_one (M.late_time hl i0) fun r hr e => M.once (M.late_time hl i0) hr (W.wZ l hl.1) ((hP.con _ (H.sI _) _ (W.wZ l hl.1)).2 (hP.at0 l hl.1)) e
  · rw [M.en_s hl.1]
    exact N.path.first_one (M.late_time hl i1) fun r hr e => M.once (M.late_time hl i1) hr (W.uZ l hl.1) ((hP.con _ (H.sI _) _ (W.uZ l hl.1)).2 (hP.at1 l hl.1)) e

theorem sig01 (hl : l ∈ T) : Real.sigmoid (φ l 0) < Real.sigmoid (φ l 1) := H.run.toBase.sig_mono hl i0 i1 one_pos

theorem piece (hl : l ∈ lateT T φ V) : ((cham Φ l).piece X').trace = gs Φ S '' Icc (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l 1)) := by
  show (X'.part (X'.firstTime {Φ l.exit}) (X'.firstTime {Φ l.entry})).trace = _
  rw [(N.firsts hl).1, (N.firsts hl).2]
  exact N.path.part_trace (M.late_time hl i0) (M.late_time hl i1) (N.sig01 hl.1).le

/-- Off the contacts the late path is in a late lens. -/
theorem in_lens (hr : r ∈ Icc (Real.sigmoid (φ V 1)) 1) (hz : gs Φ S r ∉ Z'.contacts) :
    (∃ l ∈ lateT T φ V, ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = r) ∧ pt (stp S r) ∉ a.packedLine.trace ∩ c.packedLine.trace := by
  have hrI := M.subS hr
  have hn : ∀ y ∈ Z .left, stp S r ≠ lineArc (wl a c .left).pos y := fun y hy e => by
    refine hz ((N.con_iff .left).2 ⟨y, hy, ?_, congrArg (fun z => Φ (pt z)) e⟩)
    rw [← ((H.pst .left).con r hrI y hy).1 e, ← (H.pst .left).at1 V M.mem]
    exact (H.pst .left).anti.antitoneOn (H.sI _) hrI hr.1
  constructor
  · obtain ⟨l, hl, v, hv, rfl⟩ := H.off hrI hn
    exact ⟨l, H.late_of M.mem hl hv (Real.sigmoid_le_iff.1 hr.1), v, hv, rfl⟩
  · intro h
    obtain ⟨y, hy, e⟩ := N29_5Fin.packed_point H.run.str.lc h.2
    exact hn y (((H.wal .left).kon y hy).1 (e ▸ h)) (OnePoint.coe_injective e)

theorem covered (hl : l ∈ lateT T φ V) : (cham Φ l).covered X' := by
  have h0 := M.late_time hl i0
  have h1 := M.late_time hl i1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Φ l.exit ∈ _; rw [M.ex_s hl.1]; exact N.path.on h0
  · show Φ l.entry ∈ _; rw [M.en_s hl.1]; exact N.path.on h1
  · show X'.firstTime {Φ l.exit} < X'.firstTime {Φ l.entry}
    rw [(N.firsts hl).1, (N.firsts hl).2]; exact N.path.mono h0 h1 (N.sig01 hl.1)
  · rw [N.piece hl]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨v, hv, rfl⟩ := H.tile hl.1 hr
    show _ ∈ closure (Φ '' l.room)
    rw [M.cl_img hl]
    exact ⟨_, H.run.stp_room hl.1 hv, rfl⟩
  · rw [N.piece hl]
    intro p hp
    have hp' : p ∈ closure (Φ '' l.room) := hp.1
    have hp2 : p ∉ Φ '' l.room := fun h => hp.2 (by
      rw [interior_eq_iff_isOpen.2]; exacts [h, (M.strip l hl).1.1.1.2.1.1])
    rw [M.cl_img hl] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    rcases H.front hl.1 hq with h | ⟨s, y, hy, rfl⟩
    · exact absurd ⟨q, h, rfl⟩ hp2
    · obtain ⟨v, hv, e⟩ := H.wall_time hl.1 hy
      have hm := (H.run.mono l hl.1).monotoneOn
      exact ⟨_, ⟨Real.sigmoid_monotone (hm i0 hv hv.1), Real.sigmoid_monotone (hm hv i1 hv.2)⟩, congrArg (fun z => Φ (pt z)) e⟩

/-- One of two late lenses is before the other. -/
theorem sep (hl : l ∈ T) (hl' : l' ∈ T) (hne : l ≠ l') : w .left l' ≤ u .left l ∨ w .left l ≤ u .left l' := by
  by_contra h
  push Not at h
  exact hne (H.same_gap hl hl' h.1 h.2)

theorem prior_iff (hl : l ∈ lateT T φ V) (hl' : l' ∈ lateT T φ V) : (cham Φ l).prior (cham Φ l') X' ↔ w .left l' ≤ u .left l := by
  show X'.firstTime {Φ l.entry} ≤ X'.firstTime {Φ l'.exit} ↔ _
  rw [(N.firsts hl).2, (N.firsts hl').1, N.path.mono.le_iff_le (M.late_time hl i1) (M.late_time hl' i0), ← (H.pst .left).at0 l' hl'.1,
    ← (H.pst .left).at1 l hl.1, (H.pst .left).anti.le_iff_ge (H.sI _) (H.sI _)]

theorem dense {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : ∃ C ∈ cham Φ '' lateT T φ V, (Ioo s t ∩ C.inside X').Nonempty := by
  obtain ⟨s₀, hs₀, rfl⟩ := N.path.surj ⟨hs, hst.le.trans ht⟩
  obtain ⟨t₀, ht₀, rfl⟩ := N.path.surj ⟨hs.trans hst.le, ht⟩
  have hst₀ := (N.path.mono.lt_iff_lt hs₀ ht₀).1 hst
  obtain ⟨s', h1, h2⟩ := exists_between hst₀
  obtain ⟨t', h3, h4⟩ := exists_between h2
  have hs' : s' ∈ Ioo (0:ℝ) 1 := ⟨(M.subS hs₀).1.trans_lt h1, h2.trans_le ht₀.2⟩
  have ht' : t' ∈ Ioo (0:ℝ) 1 := ⟨hs'.1.trans h3, h4.trans_le ht₀.2⟩
  obtain ⟨l, hl, _, ⟨g1, g2⟩, v, hv, rfl⟩ := H.run.dens _ _ (lt_strictMono hs' ht' h3)
  have hvI := Ioo_subset_Icc_self hv
  have k1 : s' < Real.sigmoid (φ l v) := by rw [← sig_lt hs']; exact Real.sigmoid_lt g1
  have k2 : Real.sigmoid (φ l v) < t' := by rw [← sig_lt ht']; exact Real.sigmoid_lt g2
  have hlt : l ∈ lateT T φ V := H.late_of M.mem hl hv (Real.sigmoid_le_iff.1 (hs₀.1.trans (h1.trans k1).le))
  have hm := M.late_time hlt hvI
  refine ⟨_, ⟨l, hlt, rfl⟩, χ (Real.sigmoid (φ l v)), ⟨N.path.mono hs₀ hm (h1.trans k1), N.path.mono hm ht₀ (k2.trans h4)⟩, ?_⟩
  show _ ∈ Ioo (X'.firstTime {Φ l.exit}) (X'.firstTime {Φ l.entry})
  rw [(N.firsts hlt).1, (N.firsts hlt).2]
  have h5 := H.run.toBase.tile_mem hl hv
  exact ⟨N.path.mono (M.late_time hlt i0) hm h5.1, N.path.mono hm (M.late_time hlt i1) h5.2⟩

theorem back (s : Side) : BackwardsOn X' (Z' s) := by
  have hm : ∀ {y : ℝ}, y ∈ Icc 0 (u s V) → gw Φ a c s y ∈ X'.trace := fun hy => by
    obtain ⟨r, hr, e⟩ := H.cov_late M.mem hy
    rw [← (M.gsw_eq hr hy).2 e]; exact N.path.on hr
  have key : ∀ {y y' : ℝ}, y ∈ Icc 0 (u s V) → y' ∈ Icc 0 (u s V) → y < y' → X'.firstTime {gw Φ a c s y'} < X'.firstTime {gw Φ a c s y} := by
    intro y y' hy hy' h
    obtain ⟨r, hr, e1, e2, -⟩ := N.path.first_eq (hm hy)
    obtain ⟨r', hr', h1, e3⟩ := H.run.order (H.wal s) (H.pst s) hy.1 h (M.subI s hy').2 (M.subS hr) ((M.gsw_eq hr hy).1 e1)
    have hr2 : r' ∈ Icc (Real.sigmoid (φ V 1)) 1 := ⟨H.time_late M.mem hr' hy' e3, hr'.2⟩
    rw [e2, ← (M.gsw_eq hr2 hy').2 e3]
    exact (N.path.first_le hr2).trans_lt (N.path.mono hr2 hr h1)
  constructor
  · rw [(N.bank s).trace]; rintro _ ⟨y, hy, rfl⟩; exact hm hy
  · rw [(N.bank s).trace]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [(N.bank s).prec (M.gw_inj s) hy hy']
    constructor
    · intro h
      refine ⟨hm hy', hm hy, ?_⟩
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (key hy hy' h).le
    · rintro ⟨-, -, h⟩
      exact not_lt.1 fun h' => (key hy' hy h').not_ge h

/-- **The image is a band.** -/
theorem pre : Pre Z' (cham Φ '' lateT T φ V) X' := by
  have hroom : ∀ {l}, l ∈ lateT T φ V → closure l.room ⊆ H.lateK V := fun hl => H.late_cl M.mem hl.1 hl.2
  refine ⟨N.walk, N.order, N.thin, N.edge, ?_, ⟨?_, ?_, fun s t hs hst ht => N.dense hs hst ht⟩, N.back, ?_, ?_, ?_, N.fit⟩
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have hp' := subset_closure hp
    have hq' := subset_closure hq
    have h1 := M.inj (hroom hl' hq') (hroom hl hp') e
    subst h1
    exact hne (by rw [M.one_lens hl.1 hl'.1 hp' hq' (M.room_off hl.1 hp)])
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨⟨_, N15_7Fin.chart_exchange (M.strip l hl)⟩, N.covered hl⟩
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ hne
    rw [N.prior_iff hl hl', N.prior_iff hl' hl]
    exact N.sep hl.1 hl'.1 fun h => hne (by rw [h])
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ -
    rw [N.prior_iff hl hl']
    show _ ↔ (Z' .left).precedes (Φ l'.exit) (Φ l.entry)
    rw [M.ex_w hl'.1 .left, M.en_w hl.1 .left]
    exact ((N.bank .left).prec (M.gw_inj _) (M.late_u hl' _).2 (M.late_u hl _).1).symm
  · intro z hz
    obtain ⟨y, hy, hyu, rfl⟩ := (N.con_iff .left).1 hz
    have hyu' : y ∈ Icc 0 (u .left V) := ⟨((H.wal _).Zs hy).1, hyu⟩
    obtain ⟨r, hr, e⟩ := H.cov_late M.mem hyu'
    rw [← (M.gsw_eq hr hyu').2 e]
    exact N.path.visits hr fun r' hr' e' => M.once hr hr' hy e e'
  · rintro z ⟨hz, hzc⟩
    rw [N.path.trace] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨⟨l, hl, v, hv, rfl⟩, hoff⟩ := N.in_lens hr hzc
    have hcl := H.run.stp_room hl.1 (Ioo_subset_Icc_self hv)
    refine ⟨cham Φ l, ⟨⟨l, hl, rfl⟩, ?_, ?_⟩, ?_⟩
    · show _ ∈ closure (Φ '' l.room)
      rw [M.cl_img hl]; exact ⟨_, hcl, rfl⟩
    · rw [N.path.times]
      rintro _ ⟨r', ⟨hr', e'⟩, rfl⟩
      obtain ⟨⟨l', hl', v', hv', rfl⟩, -⟩ := N.in_lens hr' (e' ▸ hzc)
      have hcl' := H.run.stp_room hl'.1 (Ioo_subset_Icc_self hv')
      rw [(M.gs_eq hr' hr).1 e'] at hcl'
      have := M.one_lens hl.1 hl'.1 hcl hcl' hoff
      subst this
      show _ ∈ Icc (X'.firstTime {Φ l.exit}) (X'.firstTime {Φ l.entry})
      rw [(N.firsts hl).1, (N.firsts hl).2]
      have h5 := H.run.toBase.tile_mem hl.1 hv'
      exact ⟨N.path.mono.monotoneOn (M.late_time hl i0) hr' h5.1.le, N.path.mono.monotoneOn hr' (M.late_time hl i1) h5.2.le⟩
    · rintro _ ⟨⟨l', hl', rfl⟩, h, -⟩
      have h : _ ∈ closure (Φ '' l'.room) := h
      rw [M.cl_img hl'] at h
      obtain ⟨q, hq, e⟩ := h
      have := M.inj (hroom hl' hq) (hroom hl hcl) e
      rw [this] at hq
      rw [M.one_lens hl.1 hl'.1 hcl hq hoff]

/-- The closed band is the image of the late part. -/
theorem closed : Z'.closed = Φ '' H.lateK V := by
  show (⋃ C ∈ Z'.disks, C.U) ∪ ((Z' .left).trace ∪ (Z' .right).trace) = _
  rw [N47_2Fin.disks_eq N.pre, (N.bank _).trace, (N.bank _).trace, union_comm]
  unfold Wls.lateK
  rw [image_union, image_iUnion, image_iUnion₂, biUnion_image]
  congr 1
  ext p
  simp only [mem_union, mem_iUnion, image_image]
  constructor
  · rintro (h | h); exacts [⟨_, h⟩, ⟨_, h⟩]
  · rintro ⟨s, h⟩; cases s; exacts [.inl h, .inr h]

end Bbd

/-- **Every map of the late part gives a band.** -/
theorem exists_bbd (M : Pct Φ H V) {X' : Curve} {χ : ℝ → ℝ} (hX : Pm X' (gs Φ S) (Real.sigmoid (φ V 1)) 1 χ) : ∃ Z' ψ, Bbd M Z' ψ X' χ := by
  choose Z' ψ h using fun s => exists_pm (H.u_pos M.mem s) (M.gw_cont s) (M.gw_inj s)
  exact ⟨Z', ψ, h, hX⟩

end IGBlueprint.Lib.N50_2Fin
