import IGBlueprint.Lib.N49_5FinCut

/-!
# Node 49.5: the outer part of a band is a band

See `N49_5FinCut`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {c x y z w p q : Sph} {X a : Curve} {s : Side} {Z : BankPair} {G : Set Chamber} {C : Chamber}

/-- What is needed of the path and the banks to compare the times of the path with those of its beginning. -/
structure Hd (Z : BankPair) (X : Curve) (c : Sph) : Prop where
  two : Two Z
  mem : c ∈ Z.contacts
  fin : ∀ s, c ≠ (Z s).finish
  time : X.firstTime {c} ∈ Ioc (0 : ℝ) 1
  sub : ∀ s p, (Z s).precedes c p → p ∈ X.trace ∧ X.firstTime {p} ≤ X.firstTime {c}

namespace Hd

variable (h : Hd Z X c)
include h

theorem tr (hp : (Z s).precedes c p) : p ∈ (Xo X c).trace := (head_trace h.time).2 (h.sub s p hp)

theorem ends (hC : ∀ s, (Z s).precedes c C.leave) (hd : C ∈ Z.disks) : C.enter ∈ (Xo X c).trace ∧ C.leave ∈ (Xo X c).trace :=
  ⟨h.tr (s := .left) (N57_2Fin.prec_trans (hC _) (hd.2.2.1 _)), h.tr (hC .left)⟩

theorem first_last (hC : ∀ s, (Z s).precedes c C.leave) (hd : C ∈ Z.disks) :
    X.firstTime {c} * C.first (Xo X c) = C.first X ∧ X.firstTime {c} * C.last (Xo X c) = C.last X :=
  ⟨head_first h.time (h.ends hC hd).1, head_first h.time (h.ends hC hd).2⟩

theorem covered (hC : ∀ s, (Z s).precedes c C.leave) (hd : C ∈ Z.disks) : C.covered (Xo X c) ↔ C.covered X := by
  obtain ⟨e1, e2⟩ := h.ends hC hd
  obtain ⟨f1, f2⟩ := h.first_last hC hd
  have m1 := ((head_trace h.time).1 e1).1
  have m2 := ((head_trace h.time).1 e2).1
  have hlt : C.first (Xo X c) < C.last (Xo X c) ↔ C.first X < C.last X := by
    rw [← f1, ← f2]; exact (mul_lt_mul_iff_of_pos_left h.time.1).symm
  unfold Chamber.covered
  rw [hlt]
  constructor
  · rintro ⟨-, -, h3, h4⟩
    refine ⟨m1, m2, h3, ?_⟩
    rwa [show C.piece (Xo X c) = C.piece X from head_between h.time e1 e2 ⟨m1, m2, h3.le⟩] at h4
  · rintro ⟨-, -, h3, h4⟩
    refine ⟨e1, e2, h3, ?_⟩
    rwa [show C.piece (Xo X c) = C.piece X from head_between h.time e1 e2 ⟨m1, m2, h3.le⟩]

theorem prior {B : Chamber} (hC : ∀ s, (Z s).precedes c C.leave) (hd : C ∈ Z.disks) (hB : ∀ s, (Z s).precedes c B.leave) (hd' : B ∈ Z.disks) :
    C.prior B (Xo X c) ↔ C.prior B X := by
  unfold Chamber.prior
  rw [← (h.first_last hC hd).2, ← (h.first_last hB hd').1]
  exact (mul_le_mul_iff_of_pos_left h.time.1).symm

theorem interval (hC : ∀ s, (Z s).precedes c C.leave) (hd : C ∈ Z.disks) {v : ℝ} :
    (v ∈ C.interval (Xo X c) ↔ X.firstTime {c} * v ∈ C.interval X) ∧ (v ∈ C.inside (Xo X c) ↔ X.firstTime {c} * v ∈ C.inside X) := by
  unfold Chamber.interval Chamber.inside
  rw [← (h.first_last hC hd).2, ← (h.first_last hC hd).1]
  constructor <;> simp only [mem_Icc, mem_Ioo, mul_le_mul_iff_of_pos_left h.time.1, mul_lt_mul_iff_of_pos_left h.time.1]

theorem back_iff (hp : (Z s).precedes c p) (hq : (Z s).precedes c q) :
    ((Zo Z c s).precedes p q ↔ (Xo X c).precedes q p) ↔ ((Z s).precedes p q ↔ X.precedes q p) := by
  rw [(h.two.tail h.mem h.fin s).2.2.2.2 p q hp hq, show (Xo X c).precedes q p ↔ X.precedes q p from head_prec h.time (h.tr hq) (h.tr hp)]

end Hd

/-- The entrance of a disk lies in the band before it, in time. -/
theorem time_dich (h : Pre Z G X) (hc : c ∈ Z.contacts) (hC : C ∈ Z.disks) :
    ((∀ s, (Z s).precedes c C.leave) ∧ C.last X ≤ X.firstTime {c}) ∨ ((∀ s, (Z s).precedes C.enter c) ∧ X.firstTime {c} ≤ C.first X) := by
  rcases (two_of h).dich hc hC with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    exact (((h.back .left).2 c hc.1 C.leave hC.2.1.1).1 (h1 _)).2.2
  · refine Or.inr ⟨h1, ?_⟩
    exact (((h.back .left).2 C.enter hC.1.1 c hc.1).1 (h1 _)).2.2

theorem hd_of (h : Pre Z G X) (hc : c ∈ Z.contacts) (h1 : c ≠ X.start) : Hd Z X c := by
  have hX : c ∈ X.trace := (h.back .left).1 hc.1
  refine ⟨two_of h, hc, fun s => by rw [(h.walk s).2.2]; exact h1, ⟨?_, (first_mem X c).2⟩, fun s p hp => ?_⟩
  · refine lt_of_le_of_ne (first_mem X c).1 fun e => h1 ?_
    rw [← first_run hX, ← e]; rfl
  · have h3 := ((h.back s).2 c hp.1 p hp.2.1).1 hp
    exact ⟨h3.1, h3.2.2⟩

/-- **The outer part of a band is a band.** -/
theorem pre_out (h : Pre Z G X) (hc : c ∈ Z.contacts) (h1 : c ≠ X.start) : Pre (Zo Z c) (Zo Z c).disks (Xo X c) := by
  have H := hd_of h hc h1
  have T := H.two
  have ed := disks_eq h
  have hX : c ∈ X.trace := (h.back .left).1 hc.1
  set τ := X.firstTime {c} with hτ
  have hτI : τ ∈ I := first_mem X c
  have dis : ∀ {C}, C ∈ (Zo Z c).disks ↔ C ∈ Z.disks ∧ ∀ s, (Z s).precedes c C.leave := T.disk_out hc H.fin
  have con : ∀ {p}, p ∈ (Zo Z c).contacts ↔ p ∈ Z.contacts ∧ (Z .left).precedes c p := T.out_contact hc H.fin
  have tl := T.tail hc H.fin
  have time1 : ∀ {p}, p ∈ Z.contacts → ∀ t ∈ X.times p, t = X.firstTime {p} := fun {p} hp t ht => by
    obtain ⟨r, hr⟩ := encard_eq_one.1 (h.once p hp)
    have h2 : X.firstTime {p} ∈ X.times p := ⟨first_mem X p, first_run ((h.back .left).1 hp.1)⟩
    rw [hr] at ht h2
    exact ht.trans h2.symm
  refine ⟨fun s => ⟨(tl s).1, ?_, ?_⟩, (T.out_two hc H.fin).order, fun a ha hs => h.thin a ha fun p hp => (con.1 (hs hp)).1, ?_, ?_,
    ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩, ?_, ?_, ?_, Subset.rfl⟩
  · rw [(tl s).2.1]; exact ((N1_1J.part_finish X 0 τ).trans (first_run hX)).symm
  · rw [(tl s).2.2.1, (h.walk s).2.2]; exact (N1_1J.part_start X 0 τ).symm
  · -- the edges
    rintro s z ⟨hz, hn⟩
    rw [(tl s).2.2.2.1] at hz
    have hz : (Z s).precedes c z := hz
    have hzc : z ∉ Z.contacts := fun h2 => hn (con.2 ⟨h2, T.side hc h2 hz⟩)
    obtain ⟨C, ⟨hC, h2⟩, h3⟩ := h.edge s z ⟨hz.2.1, hzc⟩
    have hd := h.fit hC
    have hl : ∀ s, (Z s).precedes c C.leave := (T.dich hc hd).resolve_right fun h4 => hzc (by
      have h5 := ((mem_arc (T.simple s) (hd.2.2.1 s)).1 (open_sub _ h2)).2
      rw [prec_eq h5 (N57_2Fin.prec_trans (h4 s) hz)]; exact hd.1)
    refine ⟨C, ⟨dis.2 ⟨hd, hl⟩, by rw [T.out_across hc H.fin hd hl]; exact h2⟩, ?_⟩
    rintro B ⟨hB, h4⟩
    obtain ⟨hB, hl'⟩ := dis.1 hB
    rw [T.out_across hc H.fin hB hl'] at h4
    exact h3 B ⟨ed ▸ hB, h4⟩
  · intro C hC B hB hne
    exact h.apart C (ed ▸ (dis.1 hC).1) B (ed ▸ (dis.1 hB).1) hne
  · intro C hC
    obtain ⟨hC, hl⟩ := dis.1 hC
    have h2 := h.tiled.1 C (ed ▸ hC)
    exact ⟨h2.1, (H.covered hl hC).2 h2.2⟩
  · intro C hC B hB hne
    obtain ⟨hC, hl⟩ := dis.1 hC
    obtain ⟨hB, hl'⟩ := dis.1 hB
    rw [show C.prior B (Xo X c) ↔ _ from H.prior hl hC hl' hB, show B.prior C (Xo X c) ↔ _ from H.prior hl' hB hl hC]
    exact h.tiled.2.1 C (ed ▸ hC) B (ed ▸ hB) hne
  · intro r t hr hrt ht
    obtain ⟨C, hC, v, hv, hv'⟩ := h.tiled.2.2 (τ * r) (τ * t) (mul_nonneg hτI.1 hr) (mul_lt_mul_of_pos_left hrt H.time.1)
      (scale_mem hτI ⟨hr.trans hrt.le, ht⟩).2
    have hd := h.fit hC
    have hvτ : v < τ := hv.2.trans_le (mul_le_of_le_one_right hτI.1 ht)
    have hl : ∀ s, (Z s).precedes c C.leave := ((time_dich h hc hd).resolve_right fun h4 => absurd (h4.2.trans hv'.1.le) (not_le.2 hvτ)).1
    refine ⟨C, dis.2 ⟨hd, hl⟩, v / τ, ⟨?_, ?_⟩, (H.interval hl hd).2.2 ?_⟩
    · rw [lt_div_iff₀ H.time.1]; linarith [hv.1]
    · rw [div_lt_iff₀ H.time.1]; linarith [hv.2]
    · rw [mul_div_cancel₀ _ H.time.1.ne']; exact hv'
  · intro p hp
    rw [(tl s).2.2.2.1] at hp
    exact H.tr hp
  · intro p hp q hq
    rw [(tl s).2.2.2.1] at hp hq
    exact (H.back_iff hp hq).2 ((h.back s).2 p hp.2.1 q hq.2.1)
  · intro C hC B hB hne
    obtain ⟨hC, hl⟩ := dis.1 hC
    obtain ⟨hB, hl'⟩ := dis.1 hB
    rw [show C.prior B (Xo X c) ↔ _ from H.prior hl hC hl' hB, h.prior C (ed ▸ hC) B (ed ▸ hB) hne]
    exact ((tl .left).2.2.2.2 _ _ (N57_2Fin.prec_trans (hl' _) (hB.2.2.1 _)) (hl _)).symm
  · intro p hp
    obtain ⟨hp, h2⟩ := con.1 hp
    have h3 := H.tr h2
    refine encard_eq_one.2 ⟨(Xo X c).firstTime {p}, Subset.antisymm (fun v hv => ?_) ?_⟩
    · have h4 := (head_times H.time).1 hv
      have h5 := time1 hp _ h4.2
      rw [← head_first H.time h3] at h5
      exact mul_left_cancel₀ H.time.1.ne' h5
    · rintro _ rfl; exact ⟨first_mem _ _, first_run h3⟩
  · rintro z ⟨hz, hn⟩
    have hz' := (head_trace H.time).1 hz
    have hzc : z ∉ Z.contacts := fun h2 => hn (con.2 ⟨h2, ((h.back .left).2 c hc.1 z h2.1).2 ⟨hz'.1, hX, hz'.2⟩⟩)
    obtain ⟨C, ⟨hC, h2, h3⟩, h4⟩ := h.inside z ⟨hz'.1, hzc⟩
    have hd := h.fit hC
    have h5 := h3 ⟨first_mem X z, first_run hz'.1⟩
    have hlt : X.firstTime {z} < τ := lt_of_le_of_ne hz'.2 fun e => hzc (by
      rw [← first_run hz'.1, e, first_run hX]; exact hc)
    have hl : ∀ s, (Z s).precedes c C.leave := ((time_dich h hc hd).resolve_right fun h6 => absurd (h6.2.trans h5.1) (not_le.2 hlt)).1
    refine ⟨C, ⟨dis.2 ⟨hd, hl⟩, h2, fun v hv => (H.interval hl hd).1.2 (h3 ((head_times H.time).1 hv).2)⟩, ?_⟩
    rintro B ⟨hB, h6, h7⟩
    obtain ⟨hB, hl'⟩ := dis.1 hB
    refine h4 B ⟨ed ▸ hB, h6, ?_⟩
    -- the visits behind `c`
    have h11 : ∀ t ∈ X.times z, t ≤ τ := fun t ht => (h3 ht).2.trans
      ((time_dich h hc hd).resolve_right fun h6 => absurd (h6.2.trans h5.1) (not_le.2 hlt)).2
    intro t ht
    have h12 := div_mem H.time ht.1.1 (h11 t ht)
    have h13 := h7 ((head_times H.time).2 ⟨h12, by rw [mul_div_cancel₀ _ H.time.1.ne']; exact ht⟩)
    have h14 := (H.interval hl' hB).1.1 h13
    rwa [mul_div_cancel₀ _ H.time.1.ne'] at h14

end IGBlueprint.Lib.N49_5Fin
