import IGBlueprint.Lib.N57_2FinUnq
import IGBlueprint.Lib.N64_5FinGap
import IGBlueprint.Lib.N64_5FinMov
import IGBlueprint.Lib.N64_5FinBnd

/-!
# Node 72.4, `SeenStep`: the closed band determines the walls, for weak bands

The proof of `N57_2Fin.banks_eq` (N57_2FinSep, N57_2FinUnq) uses only a part of `ordered`, `Wk`, which each weak band has. The proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_4Fin.Uq

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (prec_trans rim_of of_rim disk_open disk_conn in_disk Far Near T_rim bank_dil edge_same enter_front farD farT nbhd nearD nearT prec_run tail_conn)

local notation "I" => unitInterval

variable {x y z w : Sph} {X X' : Curve} {s : Side} {Z Z' : BankPair} {C D : Chamber}

/-- What the proof uses of a band; the clauses stand at the places which they have in `ordered`. -/
def Wk (Z : BankPair) (X : Curve) : Prop :=
  (∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start) ∧
  (∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y) ∧ True ∧
  (∀ s, ∀ z ∈ (Z s).trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ (Z.across C s).openTrace) ∧
  (∀ C ∈ Z.disks, ∀ B ∈ Z.disks, C ≠ B → Disjoint C.U B.U) ∧
  True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ frontier Z.closed = Z.rim

/-- A disk has no point of the walks. -/
theorem disk_rim (h : Wk Z X) (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)) (disk_open hC)
  have h2 : frontier Z.closed = Z.rim := h.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← h2]
  exact disjoint_left.2 fun w hw hw' => hw'.2 (h1 hw)

/-- The order of contacts is the same on both sides. -/
theorem prec_side (h : Wk Z X) (hx : x ∈ Z.contacts) (hy : y ∈ Z.contacts) {s r : Side} (hp : (Z s).precedes x y) : (Z r).precedes x y := by
  have h1 := h.2.1 x hx y hy
  cases s <;> cases r <;> first | exact hp | exact h1.1 hp | exact h1.2 hp

theorem disk_side (h : Wk Z X) (hz : z ∈ Z.contacts) (hC : C ∈ Z.disks) : C ∈ nearD Z z ∨ C ∈ farD Z z := by
  have hs := fun s => (h.1 s).1
  by_contra hn
  push Not at hn
  have h1 : ¬ (Z .left).precedes C.enter z := fun h' => hn.1 ⟨hC, h'⟩
  have h2 : ¬ (Z .left).precedes z C.leave := fun h' => hn.2 ⟨hC, h'⟩
  have p1 := (prec_total hC.1.1 hz.1).resolve_left h1
  have p2 := (prec_total hz.1 hC.2.1.1).resolve_left h2
  have hm : z ∈ (Z.across C .left).trace := (mem_arc (hs _) (hC.2.2.1 _)).2 ⟨p2, p1⟩
  rw [trace_ends] at hm
  have q := between_arc (hs .left) (hC.2.2.1 .left) (disk_ne hC)
  rcases hm with hm | hm | hm
  · exact h2 (by rw [hm, show (Z.across C .left).start = C.leave from q.start]; exact ⟨hC.2.1.1, hC.2.1.1, le_rfl⟩)
  · exact h1 (by rw [hm, show (Z.across C .left).finish = C.enter from q.finish]; exact ⟨hC.1.1, hC.1.1, le_rfl⟩)
  · exact edge_free hs h.2.1 hC hm hz

theorem cover_split (h : Wk Z X) (hz : z ∈ Z.contacts) : Z.closed \ {z} ⊆ Near Z z ∪ Far Z z := by
  rintro w ⟨hw | hw, hne⟩
  · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
    rcases disk_side h hz hC with h1 | h1
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨C, h1, hwC⟩))
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨C, h1, hwC⟩))
  · obtain ⟨s, hs⟩ := of_rim hw
    rcases prec_total hs (contact_on s hz) with h1 | h1
    · exact Or.inl (Or.inr ⟨⟨s, h1⟩, hne⟩)
    · exact Or.inr (Or.inr ⟨⟨s, h1⟩, hne⟩)

theorem frontT (h : Wk Z X) (hz : z ∈ Z.contacts) :
    (∀ C ∈ nearD Z z, frontier C.U ⊆ nearT Z z) ∧ ∀ C ∈ farD Z z, frontier C.U ⊆ farT Z z := by
  have hs := fun s => (h.1 s).1
  refine ⟨fun C hC w hw => ?_, fun C hC w hw => ?_⟩
  · rcases front_cases hC.1 hw with rfl | rfl | ⟨s, hm⟩
    · exact ⟨.left, prec_trans (hC.1.2.2.1 _) hC.2⟩
    · exact ⟨.left, hC.2⟩
    · exact ⟨s, prec_trans ((mem_arc (hs _) (hC.1.2.2.1 _)).1 (open_sub _ hm)).2 (prec_side h hC.1.1 hz hC.2)⟩
  · rcases front_cases hC.1 hw with rfl | rfl | ⟨s, hm⟩
    · exact ⟨.left, hC.2⟩
    · exact ⟨.left, prec_trans hC.2 (hC.1.2.2.1 _)⟩
    · exact ⟨s, prec_trans (prec_side h hz hC.1.2.1 hC.2) ((mem_arc (hs _) (hC.1.2.2.1 _)).1 (open_sub _ hm)).1⟩

theorem closedT (h : Wk Z X) (hz : z ∈ Z.contacts) : IsClosed (nearT Z z) ∧ IsClosed (farT Z z) := by
  have e1 : nearT Z z = ⋃ s : Side, {w | (Z s).precedes w z} := by ext w; simp [nearT]
  have e2 : farT Z z = ⋃ s : Side, {w | (Z s).precedes z w} := by ext w; simp [farT]
  have hf : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun a b hab => by
    cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  rw [e1, e2]
  constructor <;> refine isClosed_iUnion_of_finite fun s => ?_
  all_goals
    obtain ⟨t, ht, e⟩ := contact_on s hz
    have hq := prec_run (h.1 s).1 ht e
    first | rw [hq.1] | rw [hq.2]
    refine (isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run _).continuousOn).isClosed

theorem not_both (h : Wk Z X) (hz : z ∈ Z.contacts) (h1 : w ∈ nearT Z z) (h2 : w ∈ farT Z z) : w = z := by
  obtain ⟨s, h1⟩ := h1
  obtain ⟨r, h2⟩ := h2
  by_cases e : s = r
  · subst e; exact prec_eq h1 h2
  · exact prec_eq h1 (prec_side h hz (contact_of h1.1 h2.2.1 e) h2)

theorem disks_ne (h : Wk Z X) {B : Chamber} (hC : C ∈ nearD Z z) (hB : B ∈ farD Z z) : Disjoint C.U B.U := by
  refine h.2.2.2.2.1 C hC.1 B hB.1 fun e => ?_
  subst e
  exact disk_ne hC.1 (prec_eq (hC.1.2.2.1 .left) (prec_trans hC.2 hB.2))

/-- **A contact cuts the band.** -/
theorem cut (h : Wk Z X) (hz : z ∈ Z.contacts) {S : Region} (hS : IsPreconnected S) (hS' : S ⊆ Z.closed \ {z}) :
    Disjoint (Near Z z) (Far Z z) ∧ (S ⊆ Near Z z ∨ S ⊆ Far Z z) := by
  obtain ⟨f1, f2⟩ := frontT h hz
  obtain ⟨c1, c2⟩ := closedT h hz
  have r1 := T_rim (Z := Z) (z := z)
  have off : ∀ C ∈ Z.disks, ∀ w ∈ C.U, w ∉ Z.rim := fun C hC w hw hw' => disjoint_left.1 (disk_rim h hC) hw hw'
  have n1 : ∀ w ∈ Near Z z, w ∉ farT Z z ∧ ∀ C ∈ farD Z z, w ∉ C.U := by
    rintro w (hw | hw)
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
      exact ⟨fun h' => off C hC.1 w hwC (r1.2 h'), fun B hB hB' => disjoint_left.1 (disks_ne h hC hB) hwC hB'⟩
    · exact ⟨fun h' => hw.2 (not_both h hz hw.1 h'), fun B hB hB' => off B hB.1 w hB' (r1.1 hw.1)⟩
  have n2 : ∀ w ∈ Far Z z, w ∉ nearT Z z ∧ ∀ C ∈ nearD Z z, w ∉ C.U := by
    rintro w (hw | hw)
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
      exact ⟨fun h' => off C hC.1 w hwC (r1.1 h'), fun B hB hB' => disjoint_left.1 (disks_ne h hB hC) hB' hwC⟩
    · exact ⟨fun h' => hw.2 (not_both h hz h' hw.1), fun B hB hB' => off B hB.1 w hB' (r1.2 hw.1)⟩
  have hd : Disjoint (Near Z z) (Far Z z) := disjoint_left.2 fun w hw hw' => by
    rcases hw' with hw' | hw'
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw'
      exact (n1 w hw).2 C hC hwC
    · exact (n1 w hw).1 hw'.1
  refine ⟨hd, ?_⟩
  choose! O o1 o2 o3 using fun w (hw : w ∈ Near Z z) => nbhd (Z := Z) (A := farD Z z) (fun _ h => h.1) c2 f2 (n1 w hw).1 (n1 w hw).2
  choose! P p1 p2 p3 using fun w (hw : w ∈ Far Z z) => nbhd (Z := Z) (A := nearD Z z) (fun _ h => h.1) c1 f1 (n2 w hw).1 (n2 w hw).2
  by_contra hn
  push Not at hn
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := And.intro (not_subset.1 hn.1) (not_subset.1 hn.2)
  have ha2 := (cover_split h hz (hS' ha)).resolve_left ha'
  have hb2 := (cover_split h hz (hS' hb)).resolve_right hb'
  obtain ⟨y, hy, hy1, hy2⟩ := hS (⋃ w ∈ Near Z z, O w) (⋃ w ∈ Far Z z, P w) (isOpen_biUnion o1) (isOpen_biUnion p1)
    (fun w hw => (cover_split h hz (hS' hw)).imp (fun h' => mem_iUnion₂.2 ⟨w, h', o2 w h'⟩) fun h' => mem_iUnion₂.2 ⟨w, h', p2 w h'⟩)
    ⟨b, hb, mem_iUnion₂.2 ⟨b, hb2, o2 b hb2⟩⟩ ⟨a, ha, mem_iUnion₂.2 ⟨a, ha2, p2 a ha2⟩⟩
  obtain ⟨u, hu, hu'⟩ := mem_iUnion₂.1 hy1
  obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hy2
  rcases cover_split h hz (hS' hy) with h1 | h1
  · rcases h1 with h1 | h1
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      exact (p3 v hv y hv').2 C hC hwC
    · exact (p3 v hv y hv').1 h1.1
  · rcases h1 with h1 | h1
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      exact (o3 u hu y hu').2 C hC hwC
    · exact (o3 u hu y hu').1 h1.1


theorem rim_eq (h : Wk Z X) : frontier Z.closed = Z.rim := h.2.2.2.2.2.2.2.2.2.2.2.2

theorem same_rim (h : Wk Z X) (h' : Wk Z' X') (hc : Z.closed = Z'.closed) : Z.rim = Z'.rim := by
  rw [← rim_eq h, ← rim_eq h', hc]

theorem disk_sub (h : Wk Z X) (h' : Wk Z' X') (hc : Z.closed = Z'.closed) (hC : C ∈ Z.disks) (hD : D ∈ Z'.disks)
    (hw : w ∈ C.U) (hw' : w ∈ D.U) : D.U ⊆ C.U := by
  have ho := disk_open hC
  refine (disk_conn hD).2.subset_of_closure_inter_subset ho ⟨w, hw', hw⟩ fun v hv => ?_
  by_contra hn
  have h1 : v ∈ frontier C.U := by rw [ho.frontier_eq]; exact ⟨hv.1, hn⟩
  exact disjoint_left.1 (disk_rim h' hD) hv.2 (same_rim h h' hc ▸ front_rim hC h1)

theorem exists_disk (h : Wk Z X) (h' : Wk Z' X') (hc : Z.closed = Z'.closed) (hC : C ∈ Z.disks) :
    ∃ D ∈ Z'.disks, D.U = C.U := by
  obtain ⟨w, hw⟩ := (disk_conn hC).1
  have h1 : w ∈ Z.closed := Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)
  obtain ⟨D, hD, hwD⟩ := in_disk (hc ▸ h1) (same_rim h h' hc ▸ disjoint_left.1 (disk_rim h hC) hw)
  exact ⟨D, hD, Subset.antisymm (disk_sub h h' hc hC hD hw hwD) (disk_sub h' h hc.symm hD hC hwD hw)⟩

/-- On the frontier of a disk every other point lies strictly before the entrance and strictly behind the exit. -/
theorem front_order (h : Wk Z X) (hC : C ∈ Z.disks) (hw : w ∈ frontier C.U) (s : Side) :
    (w ≠ C.enter → ¬ (Z s).precedes C.enter w) ∧ (w ≠ C.leave → ¬ (Z s).precedes w C.leave) := by
  have hs := fun s => (h.1 s).1
  have key : w ∈ (Z s).trace → (Z s).precedes C.leave w ∧ (Z s).precedes w C.enter := fun hm => by
    have hp := hC.2.2.1 s
    rcases front_cases hC hw with rfl | rfl | ⟨r, hr⟩
    · exact ⟨⟨hm, hm, le_rfl⟩, hp⟩
    · exact ⟨hp, ⟨hm, hm, le_rfl⟩⟩
    · by_cases e : s = r
      · subst e; exact (mem_arc (hs _) hp).1 (open_sub _ hr)
      · exact absurd (contact_of hm (across_sub hC (open_sub _ hr)) e) (edge_free hs h.2.1 hC hr)
  exact ⟨fun hn hp => hn (prec_eq (key hp.2.1).2 hp), fun hn hp => hn (prec_eq hp (key hp.1).1)⟩

theorem start_last (h : Wk Z X) (hz : z ∈ (Z s).trace) : (Z s).precedes z X.start ∧ (Z s).precedes X.finish z := by
  obtain ⟨t, ht, e⟩ := hz
  have hq := prec_run (h.1 s).1 ht e
  constructor
  · have : X.start ∈ {w | (Z s).precedes z w} := by rw [hq.2]; exact ⟨1, ⟨ht.2, le_rfl⟩, (h.1 s).2.2⟩
    exact this
  · have : X.finish ∈ {w | (Z s).precedes w z} := by rw [hq.1]; exact ⟨0, ⟨le_rfl, ht.1⟩, (h.1 s).2.1⟩
    exact this

theorem enter_core (h : Wk Z X) (h' : Wk Z' X') (hs : X.start = X'.start) (hc : Z.closed = Z'.closed)
    (hC : C ∈ Z.disks) (hD : D ∈ Z'.disks) (hU : D.U = C.U) (hn : C.enter ≠ X.start) : C.enter = D.enter := by
  by_contra hne
  have hz := hC.1
  have hzf : C.enter ∈ frontier D.U := hU ▸ (enter_front hC).1
  have t1 := (tail_conn (h'.1 .left).1 hD.1.1).2
  have p1 : IsPreconnected (insert D.enter C.U) := (disk_conn hC).2.subset_closure (subset_insert _ _)
    (insert_subset (hU ▸ frontier_subset_closure (enter_front hD).1) subset_closure)
  have hS := p1.union D.enter (mem_insert _ _) (show (Z' .left).precedes D.enter D.enter from ⟨hD.1.1, hD.1.1, le_rfl⟩) t1
  have hsub : insert D.enter C.U ∪ {w | (Z' .left).precedes D.enter w} ⊆ Z.closed \ {C.enter} := by
    rintro w (hw | hw)
    · rcases hw with rfl | hw
      · exact ⟨hc ▸ Or.inr (Or.inl hD.1.1), fun e => hne e.symm⟩
      · exact ⟨Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩), fun e => disjoint_left.1 (disk_rim h hC) hw (e ▸ Or.inl hz.1)⟩
    · exact ⟨hc ▸ Or.inr (Or.inl hw.2.1), fun e => (front_order h' hD hzf .left).1 hne (e ▸ hw)⟩
  obtain ⟨hd, hor⟩ := cut h hz hS hsub
  obtain ⟨w, hw⟩ := (disk_conn hC).1
  have a1 : w ∈ Near Z C.enter := Or.inl (mem_iUnion₂.2 ⟨C, ⟨hC, ⟨hz.1, hz.1, le_rfl⟩⟩, hw⟩)
  have a2 : X.start ∈ Far Z C.enter := Or.inr ⟨⟨.left, (start_last h hz.1).1⟩, fun e => hn e.symm⟩
  have b1 : w ∈ insert D.enter C.U ∪ {w | (Z' .left).precedes D.enter w} := Or.inl (Or.inr hw)
  have b2 : X.start ∈ insert D.enter C.U ∪ {w | (Z' .left).precedes D.enter w} := Or.inr (hs ▸ (start_last h' hD.1.1).1)
  rcases hor with hor | hor
  · exact disjoint_left.1 hd (hor b2) a2
  · exact disjoint_left.1 hd a1 (hor b1)

theorem leave_core (h : Wk Z X) (h' : Wk Z' X') (hs : X.finish = X'.finish) (hc : Z.closed = Z'.closed)
    (hC : C ∈ Z.disks) (hD : D ∈ Z'.disks) (hU : D.U = C.U) (hn : C.leave ≠ X.finish) : C.leave = D.leave := by
  by_contra hne
  have hz := hC.2.1
  have hzf : C.leave ∈ frontier D.U := hU ▸ (enter_front hC).2
  have t1 := (tail_conn (h'.1 .left).1 hD.2.1.1).1
  have p1 : IsPreconnected (insert D.leave C.U) := (disk_conn hC).2.subset_closure (subset_insert _ _)
    (insert_subset (hU ▸ frontier_subset_closure (enter_front hD).2) subset_closure)
  have hS := p1.union D.leave (mem_insert _ _) (show (Z' .left).precedes D.leave D.leave from ⟨hD.2.1.1, hD.2.1.1, le_rfl⟩) t1
  have hsub : insert D.leave C.U ∪ {w | (Z' .left).precedes w D.leave} ⊆ Z.closed \ {C.leave} := by
    rintro w (hw | hw)
    · rcases hw with rfl | hw
      · exact ⟨hc ▸ Or.inr (Or.inl hD.2.1.1), fun e => hne e.symm⟩
      · exact ⟨Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩), fun e => disjoint_left.1 (disk_rim h hC) hw (e ▸ Or.inl hz.1)⟩
    · exact ⟨hc ▸ Or.inr (Or.inl hw.1), fun e => (front_order h' hD hzf .left).2 hne (e ▸ hw)⟩
  obtain ⟨hd, hor⟩ := cut h hz hS hsub
  obtain ⟨w, hw⟩ := (disk_conn hC).1
  have a1 : w ∈ Far Z C.leave := Or.inl (mem_iUnion₂.2 ⟨C, ⟨hC, ⟨hz.1, hz.1, le_rfl⟩⟩, hw⟩)
  have a2 : X.finish ∈ Near Z C.leave := Or.inr ⟨⟨.left, (start_last h hz.1).2⟩, fun e => hn e.symm⟩
  have b1 : w ∈ insert D.leave C.U ∪ {w | (Z' .left).precedes w D.leave} := Or.inl (Or.inr hw)
  have b2 : X.finish ∈ insert D.leave C.U ∪ {w | (Z' .left).precedes w D.leave} := Or.inr (hs ▸ (start_last h' hD.2.1.1).2)
  rcases hor with hor | hor
  · exact disjoint_left.1 hd (hor b1) a1
  · exact disjoint_left.1 hd a2 (hor b2)

theorem disk_same (h : Wk Z X) (h' : Wk Z' X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish)
    (hc : Z.closed = Z'.closed) (hC : C ∈ Z.disks) : C ∈ Z'.disks := by
  obtain ⟨D, hD, hU⟩ := exists_disk h h' hc hC
  have e1 : C.enter = D.enter := by
    by_cases a : C.enter = X.start
    · by_cases b : D.enter = X'.start
      · rw [a, b, h0]
      · exact (enter_core h' h h0.symm hc.symm hD hC hU.symm b).symm
    · exact enter_core h h' h0 hc hC hD hU a
  have e2 : C.leave = D.leave := by
    by_cases a : C.leave = X.finish
    · by_cases b : D.leave = X'.finish
      · rw [a, b, h1]
      · exact (leave_core h' h h1.symm hc.symm hD hC hU.symm b).symm
    · exact leave_core h h' h1 hc hC hD hU a
  have : C = D := by cases C; cases D; simp only at hU e1 e2; subst hU; subst e1; subst e2; rfl
  exact this ▸ hD

/-- A bank is the rim without the open edges of the other side. -/
theorem trace_other (h : Wk Z X) (s : Side) : (Z s).trace = Z.rim \ ⋃ C ∈ Z.disks, (Z.across C s.opp).openTrace := by
  have hs := fun s => (h.1 s).1
  have hne : s ≠ s.opp := by cases s <;> decide
  ext w
  constructor
  · intro hw
    refine ⟨rim_of hw, fun hm => ?_⟩
    obtain ⟨C, hC, hm⟩ := mem_iUnion₂.1 hm
    exact edge_free hs h.2.1 hC hm (contact_of hw (across_sub hC (open_sub _ hm)) hne)
  · rintro ⟨hr, hn⟩
    by_contra hw
    have hw' : w ∈ (Z s.opp).trace := by
      obtain ⟨r, hr⟩ := of_rim hr
      cases s <;> cases r <;> first | exact absurd hr hw | exact hr
    obtain ⟨C, ⟨hC, hm⟩, -⟩ := h.2.2.2.1 s.opp w ⟨hw', fun hc => hw (contact_on s hc)⟩
    exact hn (mem_iUnion₂.2 ⟨C, hC, hm⟩)

/-- **The closed band determines the banks**, if infinity is in no disk. -/
theorem banks_eq' (h : Wk Z X) (h' : Wk Z' X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish) (hp : ∀ C ∈ Z.disks, pole ∉ C.U)
    (hc : Z.closed = Z'.closed) : Z = Z' := by
  have hd : Z.disks = Z'.disks :=
    Subset.antisymm (fun C hC => disk_same h h' h0 h1 hc hC) fun C hC => disk_same h' h h0.symm h1.symm hc.symm hC
  funext s
  refine N9_4Fin.simple_eq (h.1 s).1 (h'.1 s).1 ?_ (by rw [(h.1 s).2.1, (h'.1 s).2.1, h1]) (by rw [(h.1 s).2.2, (h'.1 s).2.2, h0])
  rw [trace_other h, trace_other h', same_rim h h' hc, hd]
  congr 1
  exact iUnion₂_congr fun C hC => edge_same (hp C (hd ▸ hC)) (hd ▸ hC) hC s.opp

/-- **The closed band determines the banks.** -/
theorem banks_eq (h : Wk Z X) (h' : Wk Z' X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish) (hp : X.start = pole)
    (hc : Z.closed = Z'.closed) : Z = Z' :=
  banks_eq' h h' h0 h1 (fun C hC hm => disjoint_left.1 (disk_rim h hC) hm (by
    rw [← hp, ← (h.1 .left).2.2]; exact Or.inl ⟨1, mem1, rfl⟩)) hc


end IGBlueprint.Lib.N72_4Fin.Uq
