import IGBlueprint.Lib.N47_4FinQLma

/-!
# Node 47.4: the limit of late bands, part 2

`Lst K X Z Y τ V T`: a late band with its last cell `T`. The last cells grow with the time (`grow`). Their union `W` is a region, it does not meet the
walks (`W_rim`), and its frontier lies on the beginnings of the two walks up to the first contact `e` (`W_front`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free prec_iff contact_on disk_ne mem0 mem1 run_mem prec_eq first_run prec_total front_cases across_sub open_sub)

local notation "I" => unitInterval

/-- A late band with its last cell. -/
structure Lst (K : ℝ) (X : Curve) (Z Y : BankPair) (τ : ℝ) (V : Region) (T : Chamber) : Prop where
  lt : Lt K X Z Y τ V
  mem : T ∈ Y.disks
  leave : T.leave = X.run τ

/-- The union of the last cells. -/
def Wd (K : ℝ) (X : Curve) (Z : BankPair) : Region := {w | ∃ Y τ V T, Lst K X Z Y τ V T ∧ w ∈ T.U}

/-- The first contact behind zero. -/
structure Frs (K : ℝ) (X : Curve) (Z : BankPair) (e : Sph) : Prop where
  con : e ∈ Z.contacts
  out : e ∉ disc
  least : ∀ p ∈ Z.contacts, p ≠ pt 0 → ∀ s, (Z s).precedes e p
  last : ∀ {Y τ V T}, Lst K X Z Y τ V T → T.enter = e

variable {K τ τ' : ℝ} {X : Curve} {Z Y Y' : BankPair} {V V' : Region} {s : Side} {w p q e : Sph} {C T T' : Chamber}

theorem Frs.ne (he : Frs K X Z e) : e ≠ pt 0 := fun h => he.out (h ▸ zero_disc)

namespace Lm

variable (h : Lm K X Z)
include h

theorem exists_frs : ∃ e, Frs K X Z e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.exists_first
  exact ⟨e, h1, h2, h3, fun y => h4 y.lt y.mem y.leave⟩

theorem lst (hV : V ∈ 𝓝 (pt 0)) {t : ℝ} (ht : t < 1) : ∃ Y τ V' T, t < τ ∧ V' ⊆ V ∧ Lst K X Z Y τ V' T := by
  obtain ⟨τ, Y, V', h1, h2, y⟩ := h.late V hV t ht
  obtain ⟨T, hT, hTl⟩ := y.bnd.last_ex
  exact ⟨Y, τ, V', T, h1, h2, y, hT, hTl⟩

/-- **The last cells grow.** -/
theorem grow (y : Lst K X Z Y τ V T) (y' : Lst K X Z Y' τ' V' T') (hτ : τ ≤ τ') : T.U ⊆ T'.U := by
  have hsub : Y.closed ⊆ Y'.closed := by
    rw [h.band_eq y.lt, h.band_eq y'.lt]; exact image_mono (Icc_subset_Icc_right hτ)
  have hocc := y'.lt.bnd.occ_sub hsub
  have hTo : T.U ⊆ Y.occupied := fun x hx => mem_iUnion₂.2 ⟨T, y.mem, hx⟩
  obtain ⟨f, hf, -⟩ := y.mem.2.2.2
  obtain ⟨w, hw⟩ := hf.1.1.1.2.1.2.nonempty
  obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 (hocc (hTo hw))
  have h1 := y'.lt.bnd.one_cell (Bnd.cell_open y.mem).2 (hTo.trans hocc) hC hw hwC
  suffices C.leave = X.run τ' by rwa [y'.lt.bnd.last_uniq y'.mem hC y'.leave this]
  by_contra hne
  have hl : C.leave ∉ disc := fun hd => hne (y'.lt.bnd.inner hC.2.1 hd)
  have h2 := (h.old y'.lt hC hl).1
  have h3 := (h.new y.lt h2 hl (y'.lt.bnd.enter_off hC)).1
  have h4 : T ≠ C := fun e => hl (by rw [← e, y.leave]; exact y.lt.bnd.mem)
  exact disjoint_left.1 (y.lt.bnd.band.1.2.2.2.2.1 T y.mem C h3 h4) hw hwC

/-- The late last cells do not meet the walks. -/
theorem cell_rim (y : Lst K X Z Y τ V T) (hw : w ∈ T.U) : w ∉ (Z s).trace := by
  intro hs
  have h0 : w ≠ pt 0 := fun e => h.zero_off y.lt (e ▸ Or.inl (mem_iUnion₂.2 ⟨T, y.mem, hw⟩))
  obtain ⟨Y', τ', V', T', h1, h2, y'⟩ := h.lst (isOpen_compl_singleton.mem_nhds h0.symm) y.lt.time.2
  have h3 := (h.trace_iff y'.lt fun hh => h2 hh rfl).1 hs
  exact disjoint_left.1 y'.lt.bnd.occ_rim (mem_iUnion₂.2 ⟨T', y'.mem, h.grow y y' h1.le hw⟩) (by cases s; exacts [Or.inl h3, Or.inr h3])

theorem W_rim : Disjoint (Wd K X Z) Z.rim := by
  refine disjoint_left.2 ?_
  rintro w ⟨Y, τ, V, T, y, hw⟩ (h1 | h1)
  exacts [h.cell_rim y hw h1, h.cell_rim y hw h1]

omit h in
theorem W_open : IsOpen (Wd K X Z) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro w ⟨Y, τ, V, T, y, hw⟩
  exact mem_of_superset ((Bnd.cell_open y.mem).1.mem_nhds hw) fun x hx => ⟨Y, τ, V, T, y, hx⟩

theorem W_region : IsRegion (Wd K X Z) := by
  refine ⟨W_open, ?_, ?_⟩
  · obtain ⟨Y, τ, V, T, -, -, y⟩ := h.lst univ_mem one_pos
    obtain ⟨f, hf, -⟩ := y.mem.2.2.2
    obtain ⟨w, hw⟩ := hf.1.1.1.2.1.2.nonempty
    exact ⟨w, Y, τ, V, T, y, hw⟩
  · refine isPreconnected_of_forall_pair ?_
    rintro x ⟨Y, τ, V, T, y, hx⟩ x' ⟨Y', τ', V', T', y', hx'⟩
    rcases le_total τ τ' with h1 | h1
    · exact ⟨T'.U, fun z hz => ⟨_, _, _, _, y', hz⟩, h.grow y y' h1 hx, hx', (Bnd.cell_open y'.mem).2⟩
    · exact ⟨T.U, fun z hz => ⟨_, _, _, _, y, hz⟩, hx, h.grow y' y h1 hx', (Bnd.cell_open y.mem).2⟩

theorem W_disc : Wd K X Z ⊆ closure disc := by
  rintro w ⟨Y, τ, V, T, y, hw⟩
  exact y.lt.bnd.band.2.2.1 (Or.inl (mem_iUnion₂.2 ⟨T, y.mem, hw⟩))

/-- The beginning of a walk up to the first contact. -/
def beg (Z : BankPair) (e : Sph) (s : Side) : Curve := (Z s).between (pt 0) e

variable {e : Sph} (he : Frs K X Z e)
include he

theorem beg_arc : N47_2Fin.ArcOf (Z s) (beg Z e s) (pt 0) e :=
  N47_2Fin.between_arc (h.simple s) (h.zero_prec.2 (contact_on s he.con)) he.ne.symm

theorem beg_time : ∃ t ∈ Ioc (0 : ℝ) 1, (Z s).run t = e ∧ beg Z e s = (Z s).part 0 t ∧ (beg Z e s).trace = (Z s).run '' Icc 0 t ∧
    (beg Z e s).openTrace = (Z s).run '' Ioo 0 t := by
  obtain ⟨t, ht, e1⟩ := contact_on s he.con
  have h0 : 0 < t := ht.1.lt_of_ne fun h1 => he.ne (by rw [← e1, ← h1, h.start s])
  have h1 := N15_8Fin.run_arc (h.simple s) mem0 ht h0
  rw [h.start s, e1] at h1
  refine ⟨t, ⟨h0, ht.2⟩, e1, ?_, h1⟩
  unfold beg Curve.between
  rw [← h.start s, ← e1, N15_1.firstTime_run (h.simple s) mem0, N15_1.firstTime_run (h.simple s) ht]

theorem beg_mem : p ∈ (beg Z e s).trace ↔ (Z s).precedes p e := by
  obtain ⟨t, ht, e1, -, e2, -⟩ := h.beg_time he (s := s)
  have htI : t ∈ I := ⟨ht.1.le, ht.2⟩
  rw [e2, ← e1]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (prec_iff (h.simple s) ⟨hu.1, hu.2.trans ht.2⟩ htI).2 hu.2
  · intro h1
    obtain ⟨u, hu, rfl⟩ := h1.1
    exact ⟨u, ⟨hu.1, (prec_iff (h.simple s) hu htI).1 h1⟩, rfl⟩

theorem beg_open : p ∈ (beg Z e s).openTrace ↔ (Z s).precedes p e ∧ p ≠ pt 0 ∧ p ≠ e := by
  have h1 := h.beg_arc he (s := s)
  rw [N64_5Fin.trace_split h1.simple, h1.start, h1.finish, h.beg_mem he]

/-- The edge of the last cell of a late band, away from its tip. -/
theorem last_edge (y : Lst K X Z Y τ V T) (hq : q ∈ (Y.across T s).openTrace) (hV : q ∉ V) : q ∈ (beg Z e s).openTrace := by
  have h1 : (Y.across T s).openTrace ⊆ {q | (Y s).precedes q e ∧ q ≠ e} := by
    obtain ⟨l, hl, t, ht, hlt, e1, e2, e3⟩ := edge_times (y.lt.bnd.simple s) y.mem
    rw [e3]
    rintro _ ⟨u, hu, rfl⟩
    have huI : u ∈ I := ⟨hl.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    rw [he.last y] at e2
    rw [← e2]
    exact ⟨(prec_iff (y.lt.bnd.simple s) huI ht).2 hu.2.le, fun e' => hu.2.ne (y.lt.bnd.simple s huI ht e')⟩
  obtain ⟨h2, h3⟩ := h1 hq
  refine (h.beg_open he).2 ⟨(h.prec_iff' y.lt hV).2 h2, fun h4 => ?_, h3⟩
  refine h.zero_off y.lt (Or.inr ?_)
  have h5 := h2.1
  rw [h4] at h5
  cases s; exacts [Or.inl h5, Or.inr h5]

/-- **The frontier of the union lies on the beginnings of the walks.** -/
theorem W_front : frontier (Wd K X Z) ⊆ (beg Z e .left).trace ∪ (beg Z e .right).trace := by
  intro p hp
  by_contra hpJ
  set J := (beg Z e .left).trace ∪ (beg Z e .right).trace with hJ
  have hJc : IsClosed J := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  have hsJ : ∀ s, (beg Z e s).trace ⊆ J := fun s => by cases s; exacts [subset_union_left, subset_union_right]
  have h0J : pt 0 ∈ J := hsJ .left ((h.beg_mem he).2 (h.zero_prec.2 (contact_on _ he.con)))
  have heJ : e ∈ J := hsJ .left ((h.beg_mem he).2 (prec_self.2 (contact_on _ he.con)))
  have hp0 : p ≠ pt 0 := fun e' => hpJ (e' ▸ h0J)
  obtain ⟨A, B, hA, hB, h0A, hpB, hAB⟩ := t2_separation hp0.symm
  set O : Region := B ∩ Jᶜ with hO
  have hOo : IsOpen O := hB.inter hJc.isOpen_compl
  set N := connectedComponentIn O p with hN
  have hpN : p ∈ N := mem_connectedComponentIn ⟨hpB, hpJ⟩
  have hNo : IsOpen N := N47_2Fin.isOpen_comp hOo p
  have hNO : N ⊆ O := connectedComponentIn_subset _ _
  rw [W_open.frontier_eq] at hp
  obtain ⟨w, hwN, Y, τ, V, T, y, hwT⟩ := _root_.mem_closure_iff.1 hp.1 N hNo hpN
  obtain ⟨Y', τ', V', T', h1, h2, y'⟩ := h.lst (hA.mem_nhds h0A) y.lt.time.2
  have hNV : ∀ q ∈ N, q ∉ V' := fun q hq hh => disjoint_left.1 hAB (h2 hh) (hNO hq).1
  have h3 : N ⊆ T'.U := by
    refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn (Bnd.cell_open y'.mem).1 (fun q hq hqf => ?_) ⟨w, hwN, h.grow y y' h1.le hwT⟩
    rcases front_cases y'.mem hqf with e1 | e1 | ⟨s, e1⟩
    · exact hNV q hq (by rw [e1, y'.leave]; exact h.tip_mem y'.lt)
    · exact (hNO hq).2 (by rw [e1, he.last y']; exact heJ)
    · exact (hNO hq).2 (hsJ s (open_sub _ (h.last_edge he y' e1 (hNV q hq))))
  exact hp.2 ⟨Y', τ', V', T', y', h3 hpN⟩

end Lm

end IGBlueprint.Lib.N47_4Fin
