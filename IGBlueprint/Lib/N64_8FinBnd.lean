import IGBlueprint.Lib.N64_8FinFrm
import IGBlueprint.Lib.N64_6FinKnd
import IGBlueprint.Lib.N57_2FinClo
import IGBlueprint.Lib.N62_4CorStep

/-!
# Node 64.8: a band from the visits of its path

`Bas Z X`: the plane facts of a band and of its sides on the path `X`. `uniq`: a point which is not a contact is in the closure of one disk only.
`ordered_of_times`: if `X` visits each contact once, and each other point of the closure of a disk only between the entrance and the exit, the band is
`ordered` by `X`. `times_in`, `once_of`: the converse.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 first_run prec_iff contact_on contact_of front_cases front_rim disk_ne ordered_of Pre)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {C D : Chamber} {z : Sph} {s : ℝ}

/-- The plane facts of a band whose sides run backwards on `X`. -/
structure Bas (Z : BankPair) (X : Curve) : Prop where
  bk : Bk X Z
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  thin : ∀ c : Curve, c.Simple → ¬ c.trace ⊆ Z.contacts
  edge : ∀ s, ∀ z ∈ (Z s).trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ (Z.across C s).openTrace
  apart : ∀ C ∈ Z.disks, ∀ B ∈ Z.disks, C ≠ B → Disjoint C.U B.U
  front : frontier Z.closed = Z.rim

theorem Bas.of_ordered (h : Z.ordered X) : Bas Z X :=
  ⟨⟨fun s => (h.1 s).1, h.2.2.2.2.2.2.1⟩, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

section
variable (h : Bas Z X)
include h

theorem Bas.clean (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)) (N57_2Fin.disk_open hC)
  rw [← h.front]
  exact disjoint_left.2 fun w hw hw' => hw'.2 (h1 hw)

/-- A point of the closure of a disk is in the disk, or a corner, or on one of the arcs. -/
theorem Bas.cases (hC : C ∈ Z.disks) (hz : z ∈ closure C.U) :
    z ∈ C.U ∨ z = C.leave ∨ z = C.enter ∨ ∃ s, z ∈ (Z s).trace ∧ ft X C.enter < ft X z ∧ ft X z < ft X C.leave := by
  by_cases h1 : z ∈ C.U
  · exact Or.inl h1
  · refine Or.inr ?_
    rcases front_cases hC (show z ∈ frontier C.U from ⟨hz, fun h2 => h1 (interior_subset h2)⟩) with h2 | h2 | ⟨s, h2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨s, (h.bk.mem_edge hC).1 h2⟩)

/-- Off the disk, the first visit of a point of the closure is between the entrance and the exit. -/
theorem Bas.range (hC : C ∈ Z.disks) (hz : z ∈ closure C.U) (hn : z ∉ C.U) : ft X C.enter ≤ ft X z ∧ ft X z ≤ ft X C.leave := by
  have hlt := h.bk.lt hC
  rcases h.cases hC hz with h1 | rfl | rfl | ⟨s, -, h2, h3⟩
  exacts [absurd h1 hn, ⟨hlt.le, le_rfl⟩, ⟨le_rfl, hlt.le⟩, ⟨h2.le, h3.le⟩]

/-- A contact in the closure of a disk is a corner. -/
theorem Bas.corner (hC : C ∈ Z.disks) (hz : z ∈ closure C.U) (hc : z ∈ Z.contacts) : z = C.leave ∨ z = C.enter := by
  rcases h.cases hC hz with h1 | h1 | h1 | ⟨s, -, h2, h3⟩
  · exact absurd (Or.inl hc.1) (disjoint_left.1 (h.clean hC) h1)
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h3 (not_lt.2 (h.bk.free hC hc h2))

theorem Bas.arc (hC : C ∈ Z.disks) (hz : z ∈ closure C.U) (hn : z ∉ C.U) (hc : z ∉ Z.contacts) : ∃ s, z ∈ (Z.across C s).openTrace := by
  rcases h.cases hC hz with h1 | rfl | rfl | ⟨s, h1⟩
  exacts [absurd h1 hn, absurd hC.2.1 hc, absurd hC.1 hc, ⟨s, (h.bk.mem_edge hC).2 h1⟩]

/-- **A point which is not a contact is in the closure of one disk only.** -/
theorem Bas.uniq (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) (hc : z ∉ Z.contacts) (h1 : z ∈ closure C.U) (h2 : z ∈ closure D.U) : C = D := by
  by_contra hne
  have hd := h.apart C hC D hD hne
  by_cases h3 : z ∈ C.U
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h2 _ (N57_2Fin.disk_open hC) h3
    exact disjoint_left.1 hd hy hy'
  by_cases h4 : z ∈ D.U
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h1 _ (N57_2Fin.disk_open hD) h4
    exact disjoint_left.1 hd hy' hy
  obtain ⟨s, h5⟩ := h.arc hC h1 h3 hc
  obtain ⟨s', h6⟩ := h.arc hD h2 h4 hc
  have a5 := ((h.bk.mem_edge hC).1 h5).1
  have a6 := ((h.bk.mem_edge hD).1 h6).1
  have hs : s = s' := by_contra fun hs => hc (contact_of a5 a6 hs)
  subst hs
  exact hne ((h.edge s z ⟨a5, hc⟩).unique ⟨hC, h5⟩ ⟨hD, h6⟩)

/-- Each point of the band which is not a contact is in the closure of a disk. -/
theorem Bas.exists_disk (hz : z ∈ Z.closed) (hc : z ∉ Z.contacts) : ∃ C ∈ Z.disks, z ∈ closure C.U := by
  rcases hz with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨C, hC, subset_closure h2⟩
  · obtain ⟨s, h2⟩ : ∃ s, z ∈ (Z s).trace := h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨C, ⟨hC, h3⟩, -⟩ := h.edge s z ⟨h2, hc⟩
    exact ⟨C, hC, (across_front hC s (image_mono Ioo_subset_Icc_self h3)).1⟩

/-- Two disks are visited one after the other. -/
theorem Bas.prior_or (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) (hne : C ≠ D) : C.prior D X ∨ D.prior C X := by
  by_contra hn
  push Not at hn
  have h1 : ft X D.enter < ft X C.leave := not_le.1 hn.1
  have h2 : ft X C.enter < ft X D.leave := not_le.1 hn.2
  have e1 : ft X C.enter = ft X D.enter := le_antisymm (not_lt.1 fun h3 => absurd h2 (not_lt.2 (h.bk.free hD hC.1 h3)))
    (not_lt.1 fun h3 => absurd h1 (not_lt.2 (h.bk.free hC hD.1 h3)))
  have e2 : ft X C.leave = ft X D.leave := le_antisymm (h.bk.free hC hD.2.1 h2) (h.bk.free hD hC.2.1 h1)
  have hlt := h.bk.lt hC
  obtain ⟨a, ha, ea⟩ := hC.2.1.1
  obtain ⟨b, hb, eb⟩ := hC.1.1
  have hs := h.bk.simple .left
  have hab : a < b := by
    refine ((prec_iff hs ha hb).1 (by rw [ea, eb]; exact hC.2.2.1 _)).lt_of_ne fun e => disk_ne hC ?_
    rw [← ea, ← eb, e]
  have hd := N64_6Fin.dn_of_back hs (h.bk.back .left)
  have hc : (a + b) / 2 ∈ I := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h3 : ft X C.enter < ft X ((Z .left).run ((a + b) / 2)) := by rw [← eb]; exact hd hc hb (by linarith)
  have h4 : ft X ((Z .left).run ((a + b) / 2)) < ft X C.leave := by rw [← ea]; exact hd ha hc (by linarith)
  have h5 := (h.bk.mem_edge (s := .left) hC).2 ⟨run_mem _ hc, h3, h4⟩
  have h6 := (h.bk.mem_edge (s := .left) hD).2 ⟨run_mem _ hc, e1 ▸ h3, e2 ▸ h4⟩
  have h7 : (Z .left).run ((a + b) / 2) ∉ Z.contacts := fun hcc => absurd h4 (not_lt.2 (h.bk.free hC hcc h3))
  exact hne ((h.edge .left _ ⟨run_mem _ hc, h7⟩).unique ⟨hC, h5⟩ ⟨hD, h6⟩)

/-- **The band from the visits.** -/
theorem ordered_of_times (hn : IsConnected Z.closedᶜ) (hX : X.trace ⊆ Z.closed) (h1 : ∀ s ∈ I, X.run s ∈ Z.contacts → s = ft X (X.run s))
    (h2 : ∀ C ∈ Z.disks, ∀ s ∈ I, X.run s ∉ Z.contacts → X.run s ∈ closure C.U → s ∈ C.interval X) : Z.ordered X := by
  have inside : ∀ z ∈ X.trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ closure C.U ∧ X.times z ⊆ C.interval X := by
    rintro z ⟨hz, hc⟩
    obtain ⟨C, hC, h3⟩ := h.exists_disk (hX hz) hc
    exact ⟨C, ⟨hC, h3, fun s hs => h2 C hC s hs.1 (by rw [hs.2]; exact hc) (by rw [hs.2]; exact h3)⟩,
      fun D hD => h.uniq hD.1 hC hc hD.2.1 h3⟩
  have hsub : ∀ {C}, C ∈ Z.disks → ∀ s ∈ Ioo (ft X C.enter) (ft X C.leave), X.run s ∈ closure C.U := fun {C} hC s hs => by
    have hsI : s ∈ I := ⟨(ft_mem X _).1.trans hs.1.le, hs.2.le.trans (ft_mem X _).2⟩
    have hc : X.run s ∉ Z.contacts := fun hc => by
      have e := h1 s hsI hc
      exact absurd (h.bk.free hC hc (by rw [← e]; exact hs.1)) (not_le.2 (by rw [← e]; exact hs.2))
    obtain ⟨D, hD, h3⟩ := h.exists_disk (hX (run_mem _ hsI)) hc
    have h4 := h2 D hD s hsI hc h3
    by_cases e : C = D
    · rw [e]; exact h3
    · rcases h.prior_or hC hD e with h5 | h5
      · exact absurd (h5.trans h4.1) (not_le.2 hs.2)
      · exact absurd (h4.2.trans h5) (not_le.2 hs.1)
  refine ordered_of (G := Z.disks) ⟨h.walk, h.bk.order, h.thin, h.edge, h.apart, ⟨fun C hC => ⟨?_, ?_⟩, fun C hC D hD => h.prior_or hC hD, ?_⟩,
    h.bk.back, ?_, ?_, inside, Subset.rfl⟩ (N57_2Fin.band_closed Z) hn
  · obtain ⟨f, hf, -⟩ := hC.2.2.2
    exact ⟨_, N15_7Fin.chart_exchange hf⟩
  · have hlt := h.bk.lt hC
    have e1 := h.bk.sub hC.1.1
    have e2 := h.bk.sub hC.2.1.1
    have ht : (C.piece X).trace = X.run '' Icc (ft X C.enter) (ft X C.leave) := N47_2Fin.trace_between ⟨e1, e2, hlt.le⟩
    have k1 : C.enter ∈ closure C.U := (across_front hC .left ((h.bk.mem_arc (hC.2.2.1 .left)).2 ⟨hC.1.1, le_rfl, hlt.le⟩)).1
    have k2 : C.leave ∈ closure C.U := (across_front hC .left ((h.bk.mem_arc (hC.2.2.1 .left)).2 ⟨hC.2.1.1, hlt.le, le_rfl⟩)).1
    refine ⟨e1, e2, hlt, ?_, fun z hz => ?_⟩
    · rw [ht]
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with e | h3
      · rw [← e, first_run e1]; exact k1
      rcases hs.2.eq_or_lt with e | h4
      · rw [e, first_run e2]; exact k2
      exact hsub hC s ⟨h3, h4⟩
    · rw [ht]
      have h3 := h.range hC hz.1 fun h4 => hz.2 (by rwa [(N57_2Fin.disk_open hC).interior_eq])
      exact ⟨_, h3, first_run ((front_rim hC hz).elim (fun a => h.bk.sub a) fun a => h.bk.sub a)⟩
  · intro s t hs hst ht
    by_contra hno
    push Not at hno
    have key : ∀ u ∈ Ioo s t, X.run u ∈ Z.contacts := fun u hu => by
      by_contra hc
      have huI : u ∈ I := ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩
      obtain ⟨C, hC, h3⟩ := h.exists_disk (hX (run_mem _ huI)) hc
      have h4 := h2 C hC u huI hc h3
      have hlt := h.bk.lt hC
      refine (nonempty_iff_ne_empty.1 ?_) (hno C hC)
      rcases h4.1.eq_or_lt with e | h5
      · obtain ⟨v, h6, h7⟩ := exists_between (lt_min hu.2 (e ▸ hlt : u < ft X C.leave))
        exact ⟨v, ⟨hu.1.trans h6, h7.trans_le (min_le_left _ _)⟩, (show ft X C.enter = u from e).trans_lt h6, h7.trans_le (min_le_right _ _)⟩
      · obtain ⟨v, h6, h7⟩ := exists_between (max_lt hu.1 h5)
        exact ⟨v, ⟨(le_max_left _ _).trans_lt h6, h7.trans hu.2⟩, (le_max_right _ _).trans_lt h6, h7.trans_le h4.2⟩
    obtain ⟨a, ha1, ha2⟩ := exists_between hst
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    have hab : Icc a b ⊆ Ioo s t := fun u hu => ⟨ha1.trans_le hu.1, hu.2.trans_lt hb2⟩
    have hI : Icc a b ⊆ I := fun u hu => ⟨hs.trans (hab hu).1.le, (hab hu).2.le.trans ht⟩
    have ha0 := (hI ⟨le_rfl, hb1.le⟩).1
    have hb0 := (hI ⟨hb1.le, le_rfl⟩).2
    refine h.thin (X.part a b) (N62_4Cor.part_simple ha0 hb1 hb0 fun u hu v hv e => ?_) ?_
    · rw [h1 u (hI hu) (key u (hab hu)), h1 v (hI hv) (key v (hab hv)), e]
    · rw [N15_1.trace_part X ha0 hb1.le hb0]
      rintro _ ⟨u, hu, rfl⟩; exact key u (hab hu)
  · intro C hC D hD _
    exact (h.bk.prec (s := .left) hD.1.1 hC.2.1.1).symm
  · intro z hz
    have hzX := h.bk.sub (s := .left) hz.1
    refine encard_eq_one.2 ⟨ft X z, Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 ⟨ft_mem _ _, first_run hzX⟩)⟩
    have := h1 s hs.1 (by rw [hs.2]; exact hz)
    rwa [hs.2] at this

end

/-- A contact of a band is visited once. -/
theorem once_of (h : Z.ordered X) (hs : s ∈ I) (hz : X.run s ∈ Z.contacts) : s = ft X (X.run s) := by
  obtain ⟨a, ha⟩ := encard_eq_one.1 (h.2.2.2.2.2.2.2.2.1 _ hz)
  have h1 : s ∈ X.times (X.run s) := ⟨hs, rfl⟩
  have h2 : ft X (X.run s) ∈ X.times (X.run s) := ⟨ft_mem _ _, first_run (run_mem _ hs)⟩
  rw [ha] at h1 h2
  exact h1.trans h2.symm

/-- The visits of the closure of a disk. -/
theorem times_in (h : Z.ordered X) (hC : C ∈ Z.disks) (hs : s ∈ I) (hc : X.run s ∉ Z.contacts) (hz : X.run s ∈ closure C.U) : s ∈ C.interval X := by
  obtain ⟨D, ⟨hD, h1, h2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.1 _ ⟨run_mem _ hs, hc⟩
  rw [(Bas.of_ordered h).uniq hC hD hc hz h1]
  exact h2 ⟨hs, rfl⟩

end IGBlueprint.Lib.N64_8Fin
