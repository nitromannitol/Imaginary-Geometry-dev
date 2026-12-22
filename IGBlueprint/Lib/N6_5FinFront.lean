import IGBlueprint.Lib.N6_5FinArm

/-!
# Node 6.5: the glued curve at its first visit of a set inside the half-plane

`Front K Y q`: the glued curve makes its first visit of `K` inside the disk `q`.
* `front_exists`: this happens for some disk before the contact time `T`;
* `front_through`: the part up to the visit is fixed by the pieces before `q` and the part of the
  piece in `q`;
* `front_middle`: the part between the visit and the contact time `T` is off the far shore, if the
  pieces there are.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N3_2 (localTime time_bij)
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

variable {σ : Side} {c : Curve} (hc : Good c) {K : Set Sph} {Y Y' : Disks σ c → Curve}
  (hY : ∀ i, Piece c i (Y i)) (hY' : ∀ i, Piece c i (Y' i)) {q : Disks σ c}

def Front (K : Set Sph) (Y : Disks σ c → Curve) (q : Disks σ c) : Prop :=
  (Y q).firstTime K < 1 ∧
    ∀ i : Disks σ c, (representative i).last ≤ (representative q).first → Disjoint (Y i).trace K

def frontTime (K : Set Sph) (Y : Disks σ c → Curve) (q : Disks σ c) : ℝ :=
  (representative q).first +
    (Y q).firstTime K * ((representative q).last - (representative q).first)

theorem contact_off (hKh : K ⊆ half) {t : ℝ} (ht : t ∈ contacts σ c) : c.run t ∉ K := fun h =>
  disjoint_left.1 (shore_half (σ := σ)) ht.2 (hKh h)

theorem first_contact (i : Disks σ c) : (representative i).first ∈ contacts σ c :=
  (left_contacts (rep_info i).1 (rep_info i).2.1).1

theorem last_contact (i : Disks σ c) : (representative i).last ∈ contacts σ c :=
  (left_contacts (rep_info i).1 (rep_info i).2.1).2

include hY in
theorem piece_start (i : Disks σ c) : (Y i).run 0 = c.run (representative i).first := (hY i).2.1

include hY in
theorem front_local (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) :
    localTime (representative q) (frontTime K Y q) = (Y q).firstTime K ∧
    frontTime K Y q ∈ Ioo (representative q).first (representative q).last := by
  have hd := sub_pos.2 (rep_mem q).2.2
  have hpos : 0 < (Y q).firstTime K := by
    refine lt_of_le_of_ne (ft_mem K _).1 fun he => ?_
    have h1 := first_spec hK h.1
    rw [← he, piece_start hY] at h1
    exact contact_off hKh (first_contact q) h1
  refine ⟨?_, ?_, ?_⟩
  · rw [localTime, frontTime, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne']
  · have := mul_pos hpos hd
    rw [frontTime]; linarith
  · have := mul_lt_mul_of_pos_right h.1 hd
    rw [frontTime]; linarith

include hY in
/-- The first visit of `K` in holder time. -/
theorem front_spec (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) :
    pasteRun hc Y (frontTime K Y q) ∈ K ∧ ∀ s ∈ Ico 0 (frontTime K Y q), pasteRun hc Y s ∉ K := by
  obtain ⟨hl, hm⟩ := front_local hY hK hKh h
  refine ⟨?_, fun s hs => ?_⟩
  · rw [run_piece hc hY q (Ioo_subset_Icc_self hm), hl]
    exact first_spec hK h.1
  · have hsI : s ∈ I := ⟨hs.1, (hs.2.trans hm.2).le.trans (rep_mem q).2.1.2⟩
    rcases time_cases (σ := σ) hc hsI with hct | ⟨i, hi⟩
    · rw [paste_contact hc hct]
      exact contact_off hKh hct
    · rcases contact_side hc i (first_contact q) with h1 | h1
      · -- `i` is the disk `q`
        have hsq : s ∈ Ioo (representative q).first (representative q).last :=
          ⟨h1.trans_lt hi.1, hs.2.trans hm.2⟩
        rw [run_piece hc hY q (Ioo_subset_Icc_self hsq)]
        refine first_min ((time_bij (rep_info q).1).1 (Ioo_subset_Icc_self hsq)).1 ?_
        rw [← hl, localTime, localTime]
        exact div_lt_div_of_pos_right (sub_lt_sub_right hs.2 _) (sub_pos.2 (rep_mem q).2.2)
      · intro hsK
        refine disjoint_left.1 (h.2 i h1) ?_ hsK
        rw [trace_piece hc hY i]
        exact mem_image_of_mem _ (Ioo_subset_Icc_self hi)

include hY in
theorem front_mem (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) :
    frontTime K Y q ∈ I :=
  have hm := (front_local hY hK hKh h).2
  ⟨(rep_mem q).1.1.trans hm.1.le, hm.2.le.trans (rep_mem q).2.1.2⟩

theorem front_first (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) :
    (pastedPath hc hY).firstTime K = clock hc (pastedPath hc hY) Y (frontTime K Y q) :=
  first_eq hc hY (front_mem hY hK hKh h) (front_spec hc hY hK hKh h).1
    (front_spec hc hY hK hKh h).2

include hY in
/-- A part of the run inside a disk. -/
theorem run_sub {i : Disks σ c} {s t : ℝ} (hs : (representative i).first ≤ s)
    (ht : t ≤ (representative i).last) (_hst : s ≤ t) :
    pasteRun hc Y '' Icc s t =
      (Y i).run '' Icc (localTime (representative i) s) (localTime (representative i) t) := by
  have hd := sub_pos.2 (rep_mem i).2.2
  have hsub : Icc s t ⊆ Icc (representative i).first (representative i).last := Icc_subset_Icc hs ht
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [run_piece hc hY i (hsub hu)]
    exact ⟨_, ⟨div_le_div_of_nonneg_right (sub_le_sub_right hu.1 _) hd.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hu.2 _) hd.le⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu1 := (div_le_iff₀ hd).1 hu.1
    have hu2 := (le_div_iff₀ hd).1 hu.2
    refine ⟨(representative i).first + u * ((representative i).last - (representative i).first),
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [run_piece hc hY i (hsub ⟨by linarith, by linarith⟩), localTime, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hd.ne']

include hY in
theorem front_trace (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) :
    pasteRun hc Y '' Icc 0 (frontTime K Y q) =
      pasteRun hc Y '' Icc 0 (representative q).first ∪ ((Y q).through K).trace := by
  obtain ⟨hl, hm⟩ := front_local hY hK hKh h
  rw [← Icc_union_Icc_eq_Icc (rep_mem q).1.1 hm.1.le, image_union,
    run_sub hc hY le_rfl hm.2.le hm.1.le, hl, Curve.through,
    N15_1.trace_part _ le_rfl (ft_mem K _).1 (ft_mem K _).2]
  congr 3
  rw [localTime, sub_self, zero_div]

/-- **The part up to the visit.** -/
theorem front_through (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) (h' : Front K Y' q)
    (he : ∀ i : Disks σ c, (representative i).last ≤ (representative q).first → Y i = Y' i)
    (hq : (Y q).through K = (Y' q).through K) :
    (pastedPath hc hY).through K = (pastedPath hc hY').through K := by
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hrun := run_congr (Y := Y) (Y' := Y') hc (end_contacts hc.2).1 (first_contact q)
    fun i _ hi => he i hi
  have key : ∀ {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i)) (h : Front K Y q),
      0 < clock hc (pastedPath hc hY) Y (frontTime K Y q) ∧
      (pastedPath hc hY).run '' Icc 0 (clock hc (pastedPath hc hY) Y (frontTime K Y q)) =
        pasteRun hc Y '' Icc 0 (frontTime K Y q) ∧
      (pastedPath hc hY).run 0 = c.run 0 ∧
      (pastedPath hc hY).run (clock hc (pastedPath hc hY) Y (frontTime K Y q)) =
        ((Y q).through K).finish := by
    intro Y hY h
    have hmem := front_mem hY hK hKh h
    obtain ⟨hl, hm⟩ := front_local hY hK hKh h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := clock_lt hc hY h0I hmem ((rep_mem q).1.1.trans_lt hm.1)
      rwa [clock_zero] at this
    · have := clock_image hc hY h0I hmem
      rwa [clock_zero] at this
    · have := (clock_run hc hY h0I).2
      rwa [clock_zero, paste_contact hc (end_contacts hc.2).1] at this
    · rw [(clock_run hc hY hmem).2, run_piece hc hY q (Ioo_subset_Icc_self hm), hl, Curve.through,
        N1_1J.part_finish]
  obtain ⟨a1, a2, a3, a4⟩ := key hY h
  obtain ⟨b1, b2, b3, b4⟩ := key hY' h'
  rw [Curve.through, Curve.through, front_first hc hY hK hKh h, front_first hc hY' hK hKh h']
  refine part_ext (pasted_simple hc hY) (pasted_simple hc hY') le_rfl a1
    (clock_run hc hY (front_mem hY hK hKh h)).1.2 le_rfl b1
    (clock_run hc hY' (front_mem hY' hK hKh h')).1.2 ?_ (a3.trans b3.symm) (by rw [a4, b4, hq])
  rw [a2, b2, front_trace hc hY hK hKh h, front_trace hc hY' hK hKh h', hrun.image_eq, hq]

/-- **The visit of `K` before the contact time `T` falls in a disk.** -/
theorem front_exists (hK : IsClosed K) (hKh : K ⊆ half) {T : ℝ} (hT : T ∈ contacts σ c)
    (h : (pastedPath hc hY).firstTime K < (pastedPath hc hY).firstTime {c.run T}) :
    ∃ q, Front K Y q ∧ (representative q).last ≤ T := by
  have eT : (pastedPath hc hY).firstTime {c.run T} = clock hc (pastedPath hc hY) Y T := by
    rw [clock, paste_contact hc hT]
  have hlt : (pastedPath hc hY).firstTime K < 1 := by
    refine h.trans_le ?_
    rw [eT]; exact (clock_run hc hY hT.1).1.2
  obtain ⟨t, ht, het⟩ := clock_surj hc hY (ft_mem K (pastedPath hc hY))
  have hrK : pasteRun hc Y t ∈ K := by
    rw [← (clock_run hc hY ht).2, het]; exact first_spec hK hlt
  have hmin : ∀ s ∈ I, s < t → pasteRun hc Y s ∉ K := by
    intro s hs hst hsK
    refine first_min (K := K) (c := pastedPath hc hY) (clock_run hc hY hs).1.1 ?_
      ((clock_run hc hY hs).2.symm ▸ hsK)
    rw [← het]; exact clock_lt hc hY hs ht hst
  have htT : t < T := by
    by_contra hn
    rw [← het, eT] at h
    exact absurd (clock_le hc hY hT.1 ht (not_lt.1 hn)) (not_le.2 h)
  rcases time_cases (σ := σ) hc ht with hct | ⟨q, hq⟩
  · rw [paste_contact hc hct] at hrK
    exact absurd hrK (contact_off hKh hct)
  refine ⟨q, ⟨?_, fun i hi => ?_⟩, ?_⟩
  · rw [run_piece hc hY q (Ioo_subset_Icc_self hq)] at hrK
    refine (first_le ((time_bij (rep_info q).1).1 (Ioo_subset_Icc_self hq)) hrK).trans_lt ?_
    rw [localTime, div_lt_one (sub_pos.2 (rep_mem q).2.2)]
    exact sub_lt_sub_right hq.2 _
  · rw [disjoint_left, trace_piece hc hY i]
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s ⟨(rep_mem i).1.1.trans hs.1, hs.2.trans (rep_mem i).2.1.2⟩
      ((hs.2.trans hi).trans_lt hq.1)
  · rcases contact_side hc q hT with h1 | h1
    · exact absurd (h1.trans hq.1.le) (not_le.2 htT)
    · exact h1

include hc in
/-- Contacts strictly between the ends are off the far shore. -/
theorem contact_far {t : ℝ} (ht : t ∈ contacts σ c) (h0 : 0 < t) (h1 : t < 1) :
    c.run t ∉ shore σ.opp := by
  intro h
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hs : σ.opp.sign = -σ.sign := by cases σ <;> simp [Side.opp, Side.sign]
  rcases shore_cases ht.2 with e | ⟨x, hx, e⟩
  · exact h1.ne (hc.1 ht.1 h1I (e.trans hc.2.2.1.symm))
  · rcases shore_cases h with e' | ⟨y, hy, e'⟩
    · exact h1.ne (hc.1 ht.1 h1I (e'.trans hc.2.2.1.symm))
    · have hxy : x = y := Complex.ofReal_injective (OnePoint.coe_injective (e.symm.trans e'))
      subst hxy
      rw [hs] at hy
      have hz : σ.sign * x = 0 := le_antisymm (by linarith) hx
      have hx0 : x = 0 := (mul_eq_zero.1 hz).resolve_left (N6_6Pocket.sign_ne_zero σ)
      subst hx0
      refine h0.ne' (hc.1 ht.1 h0I (e.trans ?_))
      rw [show c.run 0 = pt 0 from hc.2.1]
      simp [realPt]

/-- **Between the visit and the time `T` the glued curve is off the far shore.** -/
theorem front_middle (hK : IsClosed K) (hKh : K ⊆ half) (h : Front K Y q) {T : ℝ}
    (hT : T ∈ contacts σ c) (hqT : (representative q).last ≤ T) (hT1 : T < 1)
    (hoff : Off K (shore σ.opp) (Y q))
    (hd : ∀ i : Disks σ c, (representative q).last ≤ (representative i).first →
      (representative i).last ≤ T → Disjoint (Y i).trace (shore σ.opp)) :
    (pastedPath hc hY).firstTime K < (pastedPath hc hY).firstTime {c.run T} ∧
    Disjoint ((pastedPath hc hY).part ((pastedPath hc hY).firstTime K)
      ((pastedPath hc hY).firstTime {c.run T})).trace (shore σ.opp) := by
  have eT : (pastedPath hc hY).firstTime {c.run T} = clock hc (pastedPath hc hY) Y T := by
    rw [clock, paste_contact hc hT]
  obtain ⟨hl, hm⟩ := front_local hY hK hKh h
  have hmem := front_mem hY hK hKh h
  have hlt := clock_lt hc hY hmem hT.1 (hm.2.trans_le hqT)
  rw [eT, front_first hc hY hK hKh h]
  refine ⟨hlt, ?_⟩
  rw [N15_1.trace_part _ (clock_run hc hY hmem).1.1 hlt.le (clock_run hc hY hT.1).1.2,
    clock_image hc hY hmem hT.1, ← Icc_union_Icc_eq_Icc hm.2.le hqT, image_union, disjoint_union_left]
  constructor
  · rw [run_sub hc hY hm.1.le le_rfl hm.2.le, hl]
    have h1 : localTime (representative q) (representative q).last = 1 := by
      rw [localTime, div_self (sub_pos.2 (rep_mem q).2.2).ne']
    have h2 := hoff.2
    rwa [N15_1.trace_part _ (ft_mem K _).1 (ft_mem K _).2 le_rfl, ← h1] at h2
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ I := ⟨(rep_mem q).2.1.1.trans ht.1, ht.2.trans hT.1.2⟩
    have ht0 : 0 < t := ((rep_mem q).1.1.trans_lt (rep_mem q).2.2).trans_le ht.1
    rcases time_cases (σ := σ) hc htI with hct | ⟨i, hi⟩
    · rw [paste_contact hc hct]
      exact contact_far hc hct ht0 (ht.2.trans_lt hT1)
    · have h1 : (representative q).last ≤ (representative i).first :=
        (contact_side hc i (last_contact q)).resolve_right fun h1 =>
          absurd (h1.trans ht.1) (not_le.2 hi.2)
      have h2 : (representative i).last ≤ T :=
        (contact_side hc i hT).resolve_left fun h2 => absurd (ht.2.trans h2) (not_le.2 hi.1)
      refine disjoint_left.1 (hd i h1 h2) ?_
      rw [trace_piece hc hY i]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self hi)

end IGBlueprint.Lib.N6_5Fin
