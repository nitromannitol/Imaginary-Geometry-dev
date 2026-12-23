import IGBlueprint.Lib.N64_5FinWek
import IGBlueprint.Lib.N60_4FinLim

/-!
# Node 66.3, used part: two walks with their disks are the ordered pair of a path

`Once Z X`: the walks `Z` have their disks (`Weak`), run backwards on the path `X`, the path stays in the closed band and visits each contact once.
`Once.ordered`: then `Z.ordered X`. The path is in the closure of a disk exactly between the visits of its two corners (`Once.stay`, `Once.within`), since near
an edge there is only its disk.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run edge_times edge_free edge_unique across_open across_sub front_rim front_cases open_sub contact_on contact_of disk_closed disk_ne trace_between ordered_of)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj)
open IGBlueprint.Lib.N64_5Fin (Weak)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {C B : Chamber} {s : Side} {z : Sph} {t : ℝ}

structure Once (Z : BankPair) (X : Curve) : Prop where
  weak : Weak Z
  bk : Bk X Z
  st : ∀ s, (Z s).start = X.finish
  fi : ∀ s, (Z s).finish = X.start
  sub : X.trace ⊆ Z.closed
  once : ∀ z ∈ Z.contacts, ∀ t ∈ I, X.run t = z → t = ft X z
  conn : IsConnected Z.closedᶜ

/-- A connected part of the closed band off the two corners of a disk does not leave its closure. -/
theorem corner (h : Weak Z) (hC : C ∈ Z.disks) {P : Set Sph} (hP : IsPreconnected P) (hs : P ⊆ Z.closed) (he : C.enter ∉ P) (hl : C.leave ∉ P)
    (hn : (P ∩ closure C.U).Nonempty) : P ⊆ closure C.U := by
  let O : Set Sph := ⋃₀ {O | IsOpen O ∧ Z.closed ∩ O ⊆ closure C.U}
  have hO : IsOpen O := isOpen_sUnion fun _ h => h.1
  have hsub : Z.closed ∩ O ⊆ closure C.U := by
    rintro w ⟨h1, O', h2, h3⟩; exact h2.2 ⟨h1, h3⟩
  have hin : ∀ w ∈ P, w ∈ closure C.U → w ∈ O := fun w hw hwc => by
    by_cases h1 : w ∈ C.U
    · exact ⟨C.U, ⟨disk_open hC, fun v hv => subset_closure hv.2⟩, h1⟩
    · have hf : w ∈ frontier C.U := by rw [(disk_open hC).frontier_eq]; exact ⟨hwc, h1⟩
      rcases front_cases hC hf with rfl | rfl | ⟨s, h2⟩
      · exact absurd hw hl
      · exact absurd hw he
      · obtain ⟨O', h3, h4, h5⟩ := h.near_edge hC h2
        exact ⟨O', ⟨h3, h5⟩, h4⟩
  refine ((isPreconnected_iff_subset_of_disjoint.1 hP) O (closure C.U)ᶜ hO isClosed_closure.isOpen_compl (fun w hw => ?_) ?_).elim
    (fun h1 w hw => hsub ⟨hs hw, h1 hw⟩) fun h1 => ?_
  · by_cases h1 : w ∈ closure C.U
    · exact Or.inl (hin w hw h1)
    · exact Or.inr h1
  · refine eq_empty_of_forall_notMem fun w hw => hw.2.2 (hsub ⟨hs hw.1, hw.2.1⟩)
  · obtain ⟨w, hw, h2⟩ := hn
    exact absurd h2 (h1 hw)

/-- A contact in the closure of a disk is one of its corners. -/
theorem corner_of (h : Weak Z) (hC : C ∈ Z.disks) (hz : z ∈ Z.contacts) (hc : z ∈ closure C.U) : z = C.leave ∨ z = C.enter := by
  have h1 : z ∉ C.U := fun h1 => disjoint_left.1 (h.clean hC) h1 (Or.inl hz.1)
  rcases front_cases hC (by rw [(disk_open hC).frontier_eq]; exact ⟨hc, h1⟩) with h2 | h2 | ⟨s, h2⟩
  · exact Or.inl h2
  · exact Or.inr h2
  · exact absurd hz (edge_free h.simple h.order hC h2)

namespace Once

variable (h : Once Z X)
include h

theorem start_con : X.start ∈ Z.contacts := by rw [← h.fi .left]; exact h.weak.finish_con
theorem finish_con : X.finish ∈ Z.contacts := by rw [← h.st .left]; exact h.weak.start_con

theorem run_ft (hz : z ∈ Z.contacts) : X.run (ft X z) = z := first_run (h.bk.sub hz.1)

theorem ft_start : ft X X.start = 0 := (h.once _ h.start_con 0 mem0 rfl).symm
theorem ft_finish : ft X X.finish = 1 := (h.once _ h.finish_con 1 mem1 rfl).symm

theorem in_disk (hz : z ∈ Z.closed) (hn : z ∉ Z.contacts) : ∃ C ∈ Z.disks, z ∈ closure C.U := by
  rcases hz with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨C, hC, subset_closure h2⟩
  · obtain ⟨s, t, ht, rfl⟩ := of_rim h1
    obtain ⟨C, hC, h2⟩ := h.weak.edge s t ht hn
    exact ⟨C, hC, frontier_subset_closure (across_open hC h2)⟩

theorem img_conn {J : Set ℝ} (hJ : IsPreconnected J) : IsPreconnected (X.run '' J) :=
  hJ.image _ (N17_2Window.continuous_run X).continuousOn

theorem img_closed {J : Set ℝ} (hJ : J ⊆ I) : X.run '' J ⊆ Z.closed := (image_mono hJ).trans h.sub

/-- **Between the visits of the corners the path is in the closure of the disk.** -/
theorem stay (hC : C ∈ Z.disks) (ht : t ∈ Icc (ft X C.enter) (ft X C.leave)) : X.run t ∈ closure C.U := by
  have hce : C.enter ∈ closure C.U := frontier_subset_closure (N57_2Fin.enter_front hC).1
  have hcl : C.leave ∈ closure C.U := frontier_subset_closure (N57_2Fin.enter_front hC).2
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1, h.run_ft hC.1]; exact hce
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2, h.run_ft hC.2.1]; exact hcl
  have hsub : Ioo (ft X C.enter) (ft X C.leave) ⊆ I := fun r hr => ⟨(ft_mem X _).1.trans hr.1.le, hr.2.le.trans (ft_mem X _).2⟩
  refine corner h.weak hC (h.img_conn isPreconnected_Ioo) (h.img_closed hsub) ?_ ?_ ?_ ⟨t, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨r, hr, e⟩; exact hr.1.ne' (h.once _ hC.1 r (hsub hr) e)
  · rintro ⟨r, hr, e⟩; exact hr.2.ne (h.once _ hC.2.1 r (hsub hr) e)
  · obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.weak.simple .left) hC
    have h3 : (Z .left).run ((l + e) / 2) ∈ (Z.across C .left).openTrace := e3 ▸ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    have h4 := (h.bk.mem_edge hC).1 h3
    exact ⟨_, ⟨ft X ((Z .left).run ((l + e) / 2)), ⟨h4.2.1, h4.2.2⟩, first_run (h.bk.sub h4.1)⟩, frontier_subset_closure (across_open hC h3)⟩

/-- **Only between these visits.** -/
theorem within (hC : C ∈ Z.disks) (ht : t ∈ I) (hn : X.run t ∉ Z.contacts) (hc : X.run t ∈ closure C.U) : t ∈ C.inside X := by
  have h0 : t ≠ ft X C.enter := fun e => hn (by rw [e, h.run_ft hC.1]; exact hC.1)
  have h1 : t ≠ ft X C.leave := fun e => hn (by rw [e, h.run_ft hC.2.1]; exact hC.2.1)
  have hlt := h.bk.lt hC
  constructor
  · by_contra h2
    have h2 : t < ft X C.enter := lt_of_le_of_ne (not_lt.1 h2) h0
    have hsub : Ico 0 (ft X C.enter) ⊆ I := fun r hr => ⟨hr.1, hr.2.le.trans (ft_mem X _).2⟩
    have h3 : X.run '' Ico 0 (ft X C.enter) ⊆ closure C.U := by
      refine corner h.weak hC (h.img_conn isPreconnected_Ico) (h.img_closed hsub) ?_ ?_ ⟨_, ⟨t, ⟨ht.1, h2⟩, rfl⟩, hc⟩
      · rintro ⟨r, hr, e⟩; exact hr.2.ne (h.once _ hC.1 r (hsub hr) e)
      · rintro ⟨r, hr, e⟩; exact (hr.2.trans hlt).ne (h.once _ hC.2.1 r (hsub hr) e)
    have h4 : X.start ∈ closure C.U := h3 ⟨0, ⟨le_rfl, ht.1.trans_lt h2⟩, rfl⟩
    have h5 := h.ft_start
    rcases corner_of h.weak hC h.start_con h4 with h6 | h6
    · rw [h6] at h5; linarith [(ft_mem X C.enter).1]
    · rw [h6] at h5; linarith [ht.1]
  · by_contra h2
    have h2 : ft X C.leave < t := lt_of_le_of_ne (not_lt.1 h2) h1.symm
    have hsub : Ioc (ft X C.leave) 1 ⊆ I := fun r hr => ⟨(ft_mem X _).1.trans hr.1.le, hr.2⟩
    have h3 : X.run '' Ioc (ft X C.leave) 1 ⊆ closure C.U := by
      refine corner h.weak hC (h.img_conn isPreconnected_Ioc) (h.img_closed hsub) ?_ ?_ ⟨_, ⟨t, ⟨h2, ht.2⟩, rfl⟩, hc⟩
      · rintro ⟨r, hr, e⟩; exact (hlt.trans hr.1).ne' (h.once _ hC.1 r (hsub hr) e)
      · rintro ⟨r, hr, e⟩; exact hr.1.ne' (h.once _ hC.2.1 r (hsub hr) e)
    have h4 : X.finish ∈ closure C.U := h3 ⟨1, ⟨h2.trans_le ht.2, le_rfl⟩, rfl⟩
    have h5 := h.ft_finish
    rcases corner_of h.weak hC h.finish_con h4 with h6 | h6
    · rw [h6] at h5; linarith [ht.2]
    · rw [h6] at h5; linarith [(ft_mem X C.leave).2]

/-- **Two disks are visited one after the other.** -/
theorem apart' (hC : C ∈ Z.disks) (hB : B ∈ Z.disks) (hne : C ≠ B) : ft X C.leave ≤ ft X B.enter ∨ ft X B.leave ≤ ft X C.enter := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  have e1 : ft X C.enter = ft X B.enter := le_antisymm (not_lt.1 fun h3 => absurd (h.bk.free hB hC.1 h3) (not_le.2 h2))
    (not_lt.1 fun h3 => absurd (h.bk.free hC hB.1 h3) (not_le.2 h1))
  have hlC := h.bk.lt hC
  have hlB := h.bk.lt hB
  have e2 : ft X C.leave = ft X B.leave := le_antisymm (h.bk.free hC hB.2.1 (e1 ▸ hlB)) (h.bk.free hB hC.2.1 (e1 ▸ hlC))
  obtain ⟨l, hl, e, he, hle, -, -, e3⟩ := edge_times (h.weak.simple .left) hC
  have h3 : (Z .left).run ((l + e) / 2) ∈ (Z.across C .left).openTrace := e3 ▸ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have h4 := (h.bk.mem_edge hC).1 h3
  exact hne (edge_unique h.weak.simple h.weak.order hC hB h3 ((h.bk.mem_edge hB).2 ⟨h4.1, e1 ▸ h4.2.1, e2 ▸ h4.2.2⟩))

/-- Every interval of times has a time off the contacts. -/
theorem free_time {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, X.run t ∉ Z.contacts := by
  by_contra hn
  push Not at hn
  have h1 : a < (2 * a + b) / 3 := by linarith
  have h2 : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  have h3 : (a + 2 * b) / 3 < b := by linarith
  set u := (2 * a + b) / 3
  set v := (a + 2 * b) / 3
  have hin : InjOn X.run (Icc u v) := fun r hr r' hr' e => by
    have k : ∀ r ∈ Icc u v, r ∈ Ioo a b ∧ r ∈ I := fun r hr => ⟨⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩, by linarith [hr.1], by linarith [hr.2]⟩
    rw [h.once _ (hn r (k r hr).1) r (k r hr).2 rfl, h.once _ (hn r (k r hr).1) r' (k r' hr').2 e.symm]
  have hs : (X.part u v).Simple := by
    rw [N4_5B.part_eq]
    refine N4_5B.simple_ofRaw fun t t' he => Subtype.ext ?_
    have hm : ∀ t : I, u + (v - u) * (t : ℝ) ∈ Icc u v := fun t => by
      constructor <;> nlinarith [t.2.1, t.2.2]
    exact mul_left_cancel₀ (sub_ne_zero.2 h2.ne') (add_left_cancel (hin (hm t) (hm t') he))
  refine h.weak.thin _ hs ?_
  rw [N15_1.trace_part X (by linarith) h2.le (by linarith)]
  rintro _ ⟨t, ht, rfl⟩
  exact hn t ⟨h1.trans_le ht.1, ht.2.trans_lt h3⟩

theorem tiled : Tiled X Z.disks := by
  refine ⟨fun C hC => ⟨let ⟨_, hf, _⟩ := hC.2.2.2; ⟨_, N15_7Fin.chart_exchange hf⟩, h.bk.sub hC.1.1, h.bk.sub hC.2.1.1, h.bk.lt hC, ?_, ?_⟩, fun C hC B hB hne => h.apart' hC hB hne,
    fun a b ha hab hb => ?_⟩
  · have hp : X.precedes C.enter C.leave := ⟨h.bk.sub hC.1.1, h.bk.sub hC.2.1.1, (h.bk.lt hC).le⟩
    show (X.between C.enter C.leave).trace ⊆ _
    rw [trace_between hp]
    rintro _ ⟨t, ht, rfl⟩
    exact h.stay hC ht
  · have hp : X.precedes C.enter C.leave := ⟨h.bk.sub hC.1.1, h.bk.sub hC.2.1.1, (h.bk.lt hC).le⟩
    show _ ⊆ (X.between C.enter C.leave).trace
    rw [trace_between hp]
    intro w hw
    rcases front_cases hC hw with rfl | rfl | ⟨s, h1⟩
    · exact ⟨_, ⟨(h.bk.lt hC).le, le_rfl⟩, h.run_ft hC.2.1⟩
    · exact ⟨_, ⟨le_rfl, (h.bk.lt hC).le⟩, h.run_ft hC.1⟩
    · have h2 := (h.bk.mem_edge hC).1 h1
      exact ⟨_, ⟨h2.2.1.le, h2.2.2.le⟩, first_run (h.bk.sub h2.1)⟩
  · obtain ⟨t, ht, hn⟩ := h.free_time ha hab hb
    have hI : t ∈ I := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    obtain ⟨C, hC, h1⟩ := h.in_disk (h.sub (run_mem X hI)) hn
    exact ⟨C, hC, t, ht, h.within hC hI hn h1⟩

/-- **The two walks are the ordered pair of the path.** -/
theorem ordered : Z.ordered X := by
  refine ordered_of (G := Z.disks) ⟨fun s => ⟨h.weak.simple s, h.st s, h.fi s⟩, h.weak.order, h.weak.thin, h.weak.tiled, fun C hC B hB => h.weak.apart hC hB,
    h.tiled, h.bk.back, fun C hC B hB _ => (h.bk.prec hB.1.1 hC.2.1.1).symm, fun z hz => ?_, fun z hz => ?_, Subset.rfl⟩ (band_closed Z) h.conn
  · have e : X.times z = {ft X z} := by
      ext t
      exact ⟨fun ht => h.once z hz t ht.1 ht.2, fun ht => by rw [mem_singleton_iff.1 ht]; exact ⟨ft_mem X z, h.run_ft hz⟩⟩
    show (X.times z).encard = 1
    rw [e, encard_singleton]
  · obtain ⟨C, hC, h1⟩ := h.in_disk (h.sub hz.1) hz.2
    have k : ∀ B ∈ Z.disks, z ∈ closure B.U → ∀ t ∈ X.times z, t ∈ B.inside X := fun B hB h2 t ht =>
      h.within hB ht.1 (by rw [ht.2]; exact hz.2) (by rw [ht.2]; exact h2)
    refine ⟨C, ⟨hC, h1, fun t ht => Ioo_subset_Icc_self (k C hC h1 t ht)⟩, ?_⟩
    rintro B ⟨hB, h2, -⟩
    by_contra hne
    have ht : ft X z ∈ X.times z := ⟨ft_mem X z, first_run hz.1⟩
    have h3 := k C hC h1 _ ht
    have h4 := k B hB h2 _ ht
    rcases h.apart' hC hB (Ne.symm hne) with h5 | h5
    · exact absurd (h3.2.trans_le h5) (not_lt.2 h4.1.le)
    · exact absurd (h4.2.trans_le h5) (not_lt.2 h3.1.le)

end Once

end IGBlueprint.Lib.N66_3Fin
