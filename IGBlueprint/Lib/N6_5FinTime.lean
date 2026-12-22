import IGBlueprint.Lib.N5_3FinHold
import IGBlueprint.Lib.N6_5FinStep

/-!
# Node 6.5: parts of a glued curve

The glued curve `pastedPath hc hY` is read on the clock of the holder through `pasteRun hc Y`.
* `part_ext`: parts of simple curves with the same trace and the same ends are equal;
* `clock_run`, `clock_lt`, `clock_image`: the clock of the glued curve;
* `Front hc Y q`: the first visit of `K` is made inside the disk `q`;
* `front_first`, `through_eq`, `tail_eq`: the part up to that visit and the part after a contact
  time only depend on the pieces before and after.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N3_2 (localTime time_bij)

local notation "I" => unitInterval

/-- **Parts of simple curves with the same trace and the same ends are equal.** -/
theorem part_ext {X X' : Curve} (hX : X.Simple) (hX' : X'.Simple) {a b a' b' : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1)
    (h : X.run '' Icc a b = X'.run '' Icc a' b') (h0 : X.run a = X'.run a')
    (h1 : X.run b = X'.run b') : X.part a b = X'.part a' b' := by
  have hs := N4_5B.simple_part hX ha hab hb
  have hs' := N4_5B.simple_part hX' ha' hab' hb'
  have ht := N15_1.trace_part X ha hab.le hb
  have ht' := N15_1.trace_part X' ha' hab'.le hb'
  have e0 : (X.part a b).start = (X'.part a' b').start := by
    rw [N1_1J.part_start, N1_1J.part_start, h0]
  have e1 : (X.part a b).finish = (X'.part a' b').finish := by
    rw [N1_1J.part_finish, N1_1J.part_finish, h1]
  have hself : ∀ {c : Curve}, c.Simple → c.precedes c.start c.finish := by
    intro c hc
    have m0 : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have m1 : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine ⟨m0, m1, ?_⟩
    have f0 := N17_2Step.firstTime_spec m0
    have f1 := N17_2Step.firstTime_spec m1
    have g1 : c.firstTime {c.finish} = 1 := hc f1.1 ⟨zero_le_one, le_rfl⟩ f1.2
    rw [g1]
    exact f0.1.2
  have hsub : (X'.part a' b').trace ⊆ (X.part a b).trace := by rw [ht, ht', h]
  have h2 := N3_2.between_simple hs hs' hsub (by rw [← e0, ← e1]; exact hself hs)
  have h3 := N3_2.between_simple hs hs subset_rfl (hself hs)
  rw [← h3, e0, e1, h2]

variable {σ : Side} {c : Curve} (hc : Good c) {Y Y' : Disks σ c → Curve}
  (hY : ∀ i, Piece c i (Y i)) (hY' : ∀ i, Piece c i (Y' i))

theorem disk_rep (i : Disks σ c) : diskOf (rep_info i).1 (rep_info i).2.1 = i :=
  Subtype.ext (rep_info i).2.2

/-- The time of the glued curve at the holder time `t`. -/
def clock (X : Curve) (Y : Disks σ c → Curve) (t : ℝ) : ℝ := X.firstTime {pasteRun hc Y t}

include hY in
theorem clock_run {t : ℝ} (ht : t ∈ I) :
    clock hc (pastedPath hc hY) Y t ∈ I ∧
      (pastedPath hc hY).run (clock hc (pastedPath hc hY) Y t) = pasteRun hc Y t :=
  N17_2Step.firstTime_spec ((pasted_trace hc hY).symm ▸ mem_image_of_mem _ ht)

theorem clock_lt {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    clock hc (pastedPath hc hY) Y s < clock hc (pastedPath hc hY) Y t := by
  refine (pasted_precedes hc hY hs ht hst.le).2.2.lt_of_ne fun e => ?_
  have h1 := (clock_run hc hY hs).2
  have h2 := (clock_run hc hY ht).2
  have e' : clock hc (pastedPath hc hY) Y s = clock hc (pastedPath hc hY) Y t := e
  rw [e', h2] at h1
  exact hst.ne' (paste_inj hc hY ht hs h1)

theorem clock_le {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    clock hc (pastedPath hc hY) Y s ≤ clock hc (pastedPath hc hY) Y t :=
  (pasted_precedes hc hY hs ht hst).2.2

/-- Every time of the glued curve is the clock of a holder time. -/
theorem clock_surj {u : ℝ} (hu : u ∈ I) :
    ∃ t ∈ I, clock hc (pastedPath hc hY) Y t = u := by
  have h : (pastedPath hc hY).run u ∈ (pastedPath hc hY).trace := mem_image_of_mem _ hu
  rw [pasted_trace] at h
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨h1, h2⟩ := clock_run hc hY ht
  exact ⟨t, ht, pasted_simple hc hY h1 hu (h2.trans he)⟩

theorem clock_image {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (pastedPath hc hY).run '' Icc (clock hc (pastedPath hc hY) Y s)
      (clock hc (pastedPath hc hY) Y t) = pasteRun hc Y '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huI : u ∈ I :=
      ⟨(clock_run hc hY hs).1.1.trans hu.1, hu.2.trans (clock_run hc hY ht).1.2⟩
    obtain ⟨r, hr, rfl⟩ := clock_surj hc hY huI
    refine ⟨r, ⟨?_, ?_⟩, (clock_run hc hY hr).2.symm⟩
    · by_contra hn
      exact absurd (clock_lt hc hY hr hs (not_le.1 hn)) (not_lt.2 hu.1)
    · by_contra hn
      exact absurd (clock_lt hc hY ht hr (not_le.1 hn)) (not_lt.2 hu.2)
  · rintro ⟨r, hr, rfl⟩
    have hrI : r ∈ I := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    exact ⟨_, ⟨clock_le hc hY hs hrI hr.1, clock_le hc hY hrI ht hr.2⟩, (clock_run hc hY hrI).2⟩

theorem clock_zero : clock hc (pastedPath hc hY) Y 0 = 0 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht, he⟩ := clock_surj hc hY h0
  exact le_antisymm ((clock_le hc hY h0 ht ht.1).trans he.le) (clock_run hc hY h0).1.1

theorem clock_one : clock hc (pastedPath hc hY) Y 1 = 1 := by
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, he⟩ := clock_surj hc hY h1
  exact le_antisymm (clock_run hc hY h1).1.2 (he.ge.trans (clock_le hc hY ht h1 ht.2))

/-- The first visit of `K`, on the clock of the holder. -/
theorem first_eq {K : Set Sph} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h : pasteRun hc Y t₀ ∈ K)
    (hb : ∀ s ∈ Ico 0 t₀, pasteRun hc Y s ∉ K) :
    (pastedPath hc hY).firstTime K = clock hc (pastedPath hc hY) Y t₀ := by
  obtain ⟨h1, h2⟩ := clock_run hc hY ht₀
  refine le_antisymm (csInf_le (N15_4Fin.ft_bdd K _) (mem_insert_of_mem _ ⟨h1, h2 ▸ h⟩)) ?_
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, hxK⟩)
  · exact h1.2
  · obtain ⟨t, ht, rfl⟩ := clock_surj hc hY hx
    have hK : pasteRun hc Y t ∈ K := (clock_run hc hY ht).2 ▸ hxK
    by_contra hn
    refine hb t ⟨ht.1, ?_⟩ hK
    by_contra hge
    exact hn (clock_le hc hY ht₀ ht (not_lt.1 hge))

/-! ### The pieces -/

include hY in
/-- The run inside the disk `i`. -/
theorem run_piece (i : Disks σ c) {t : ℝ}
    (ht : t ∈ Icc (representative i).first (representative i).last) :
    pasteRun hc Y t = (Y i).run (localTime (representative i) t) := by
  have h := paste_closed hc hY (rep_info i).1 (rep_info i).2.1 ht
  rwa [disk_rep] at h

include hY in
theorem trace_piece (i : Disks σ c) :
    (Y i).trace = pasteRun hc Y '' Icc (representative i).first (representative i).last := by
  have h := in_pasted hc hY (rep_info i).1 (rep_info i).2.1
  rwa [disk_rep] at h

theorem rep_mem (i : Disks σ c) :
    (representative i).first ∈ I ∧ (representative i).last ∈ I ∧
      (representative i).first < (representative i).last := by
  have h := (rep_info i).1
  exact ⟨⟨h.1, h.2.1.le.trans h.2.2.1⟩, ⟨h.1.trans h.2.1.le, h.2.2.1⟩, h.2.1⟩

include hc in
/-- A time is a contact time or falls inside a disk. -/
theorem time_cases {t : ℝ} (ht : t ∈ I) : t ∈ contacts σ c ∨
    ∃ i : Disks σ c, t ∈ Ioo (representative i).first (representative i).last := by
  by_cases h : t ∈ contacts σ c
  · exact Or.inl h
  · obtain ⟨p, hp, hs, hu⟩ := interval_exists hc ht h
    refine Or.inr ⟨diskOf hp hs, ?_⟩
    obtain ⟨h1, h2⟩ := times_of_dom hc hp (rep_info (diskOf hp hs)).1 (rep_info (diskOf hp hs)).2.2.symm
    rwa [← h1, ← h2]

include hc in
/-- An open pocket interval does not cross a contact time. -/
theorem contact_side (i : Disks σ c) {T : ℝ} (hT : T ∈ contacts σ c) :
    T ≤ (representative i).first ∨ (representative i).last ≤ T := by
  by_contra! h
  exact disjoint_left.1 (gap_left hc (rep_info i).1 (rep_info i).2.1) h hT

include hc in
theorem disk_eq {i j : Disks σ c} {t : ℝ}
    (hi : t ∈ Ioo (representative i).first (representative i).last)
    (hj : t ∈ Ioo (representative j).first (representative j).last) : i = j := by
  have h := dom_of_overlap hc (rep_info i).1 (rep_info i).2.1 (rep_info j).1 (rep_info j).2.1 hi hj
  rw [(rep_info i).2.2, (rep_info j).2.2] at h
  exact Subtype.ext h

/-- The run on an interval of holder times depends on the pieces there. -/
theorem run_congr {a b : ℝ} (ha : a ∈ contacts σ c) (hb : b ∈ contacts σ c)
    (h : ∀ i : Disks σ c, a ≤ (representative i).first → (representative i).last ≤ b → Y i = Y' i) :
    EqOn (pasteRun hc Y) (pasteRun hc Y') (Icc a b) := by
  intro t ht
  have htI : t ∈ I := ⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩
  rcases time_cases (σ := σ) hc htI with hct | ⟨i, hi⟩
  · rw [paste_contact hc hct, paste_contact hc hct]
  · have h1 : a ≤ (representative i).first := by
      rcases contact_side hc i ha with h1 | h1
      · exact h1
      · exact absurd (h1.trans ht.1) (not_le.2 hi.2)
    have h2 : (representative i).last ≤ b := by
      rcases contact_side hc i hb with h2 | h2
      · exact absurd (ht.2.trans h2) (not_le.2 hi.1)
      · exact h2
    have e := paste_open hc (Y := Y) (rep_info i).1 (rep_info i).2.1 hi
    have e' := paste_open hc (Y := Y') (rep_info i).1 (rep_info i).2.1 hi
    rw [disk_rep] at e e'
    rw [e, e', h i h1 h2]

/-- **The part after a contact time** depends on the later pieces only. -/
theorem tail_eq {T : ℝ} (hT : T ∈ contacts σ c) (hT1 : T < 1)
    (h : ∀ i : Disks σ c, T ≤ (representative i).first → Y i = Y' i) :
    (pastedPath hc hY).part ((pastedPath hc hY).firstTime {c.run T}) 1 =
      (pastedPath hc hY').part ((pastedPath hc hY').firstTime {c.run T}) 1 := by
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e : c.run T = pasteRun hc Y T := (paste_contact hc hT).symm
  have e' : c.run T = pasteRun hc Y' T := (paste_contact hc hT).symm
  have hr := run_congr (Y := Y) (Y' := Y') hc hT (end_contacts hc.2).2 fun i hi _ => h i hi
  have k : ∀ {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i)),
      0 ≤ clock hc (pastedPath hc hY) Y T ∧ clock hc (pastedPath hc hY) Y T < 1 := by
    intro Y hY
    refine ⟨(clock_run hc hY hT.1).1.1, ?_⟩
    have := clock_lt hc hY hT.1 h1I hT1
    rwa [clock_one] at this
  have im : ∀ {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i)),
      (pastedPath hc hY).run '' Icc (clock hc (pastedPath hc hY) Y T) 1 =
        pasteRun hc Y '' Icc T 1 := by
    intro Y hY
    have := clock_image hc hY hT.1 h1I
    rwa [clock_one] at this
  have en : ∀ {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i)),
      (pastedPath hc hY).run 1 = pasteRun hc Y 1 := by
    intro Y hY
    have := (clock_run hc hY h1I).2
    rwa [clock_one] at this
  rw [show (pastedPath hc hY).firstTime {c.run T} = clock hc (pastedPath hc hY) Y T by
      rw [clock, ← e],
    show (pastedPath hc hY').firstTime {c.run T} = clock hc (pastedPath hc hY') Y' T by
      rw [clock, ← e']]
  refine part_ext (pasted_simple hc hY) (pasted_simple hc hY') (k hY).1 (k hY).2 le_rfl (k hY').1
    (k hY').2 le_rfl ?_ ?_ ?_
  · rw [im hY, im hY', hr.image_eq]
  · rw [(clock_run hc hY hT.1).2, (clock_run hc hY' hT.1).2, ← e, ← e']
  · rw [en hY, en hY']
    exact hr ⟨hT1.le, le_rfl⟩

end IGBlueprint.Lib.N6_5Fin
