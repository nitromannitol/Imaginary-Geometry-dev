import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N47_2FinBanGap
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 57.2: a contact cuts the band

`Z.ordered X`, `z` a contact. The set `Z.closed` without `z` falls into the part before `z` (`Near`) and the part behind `z` (`Far`), and no
connected set meets both (`cut`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {x y z w : Sph} {X : Curve} {s : Side} {Z : BankPair} {C : Chamber}

theorem prec_trans {c : Curve} (h : c.precedes x y) (h' : c.precedes y z) : c.precedes x z := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem rim_of (h : w ∈ (Z s).trace) : w ∈ Z.rim := by
  cases s; exacts [Or.inl h, Or.inr h]

theorem of_rim (h : w ∈ Z.rim) : ∃ s, w ∈ (Z s).trace := h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

theorem disk_open (hC : C ∈ Z.disks) : IsOpen C.U := by
  obtain ⟨-, -, -, f, hf, -⟩ := hC
  exact hf.1.1.1.2.1.1

theorem disk_conn (hC : C ∈ Z.disks) : IsConnected C.U := by
  obtain ⟨-, -, -, f, hf, -⟩ := hC
  exact hf.1.1.1.2.1.2

/-- A disk has no point of the walks. -/
theorem disk_rim (h : Z.ordered X) (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)) (disk_open hC)
  have h2 : frontier Z.closed = Z.rim := h.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← h2]
  exact disjoint_left.2 fun w hw hw' => hw'.2 (h1 hw)

/-- The order of contacts is the same on both sides. -/
theorem prec_side (h : Z.ordered X) (hx : x ∈ Z.contacts) (hy : y ∈ Z.contacts) {s r : Side} (hp : (Z s).precedes x y) : (Z r).precedes x y := by
  have h1 := h.2.1 x hx y hy
  cases s <;> cases r <;> first | exact hp | exact h1.1 hp | exact h1.2 hp

/-- The disks before the contact `z`. -/
def nearD (Z : BankPair) (z : Sph) : Set Chamber := {C ∈ Z.disks | (Z .left).precedes C.enter z}
def farD (Z : BankPair) (z : Sph) : Set Chamber := {C ∈ Z.disks | (Z .left).precedes z C.leave}
def nearT (Z : BankPair) (z : Sph) : Region := {w | ∃ s, (Z s).precedes w z}
def farT (Z : BankPair) (z : Sph) : Region := {w | ∃ s, (Z s).precedes z w}

/-- The part of the band before `z`. -/
def Near (Z : BankPair) (z : Sph) : Region := (⋃ C ∈ nearD Z z, C.U) ∪ (nearT Z z \ {z})
/-- The part of the band behind `z`. -/
def Far (Z : BankPair) (z : Sph) : Region := (⋃ C ∈ farD Z z, C.U) ∪ (farT Z z \ {z})

theorem disk_side (h : Z.ordered X) (hz : z ∈ Z.contacts) (hC : C ∈ Z.disks) : C ∈ nearD Z z ∨ C ∈ farD Z z := by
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

theorem cover_split (h : Z.ordered X) (hz : z ∈ Z.contacts) : Z.closed \ {z} ⊆ Near Z z ∪ Far Z z := by
  rintro w ⟨hw | hw, hne⟩
  · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
    rcases disk_side h hz hC with h1 | h1
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨C, h1, hwC⟩))
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨C, h1, hwC⟩))
  · obtain ⟨s, hs⟩ := of_rim hw
    rcases prec_total hs (contact_on s hz) with h1 | h1
    · exact Or.inl (Or.inr ⟨⟨s, h1⟩, hne⟩)
    · exact Or.inr (Or.inr ⟨⟨s, h1⟩, hne⟩)

theorem frontT (h : Z.ordered X) (hz : z ∈ Z.contacts) :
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

theorem prec_run {c : Curve} (hc : c.Simple) {t : ℝ} (ht : t ∈ I) (hz : c.run t = z) :
    {w | c.precedes w z} = c.run '' Icc 0 t ∧ {w | c.precedes z w} = c.run '' Icc t 1 := by
  subst hz
  constructor <;> ext w <;> constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := h.1
    exact ⟨r, ⟨hr.1, (prec_iff hc hr ht).1 h⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (prec_iff hc ⟨hr.1, hr.2.trans ht.2⟩ ht).2 hr.2
  · intro h
    obtain ⟨r, hr, rfl⟩ := h.2.1
    exact ⟨r, ⟨(prec_iff hc ht hr).1 h, hr.2⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (prec_iff hc ht ⟨ht.1.trans hr.1, hr.2⟩).2 hr.1

theorem closedT (h : Z.ordered X) (hz : z ∈ Z.contacts) : IsClosed (nearT Z z) ∧ IsClosed (farT Z z) := by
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

theorem not_both (h : Z.ordered X) (hz : z ∈ Z.contacts) (h1 : w ∈ nearT Z z) (h2 : w ∈ farT Z z) : w = z := by
  obtain ⟨s, h1⟩ := h1
  obtain ⟨r, h2⟩ := h2
  by_cases e : s = r
  · subst e; exact prec_eq h1 h2
  · exact prec_eq h1 (prec_side h hz (contact_of h1.1 h2.2.1 e) h2)

theorem T_rim : nearT Z z ⊆ Z.rim ∧ farT Z z ⊆ Z.rim := ⟨fun _ ⟨_, h⟩ => rim_of h.1, fun _ ⟨_, h⟩ => rim_of h.2.1⟩

theorem disks_ne (h : Z.ordered X) {B : Chamber} (hC : C ∈ nearD Z z) (hB : B ∈ farD Z z) : Disjoint C.U B.U := by
  refine h.2.2.2.2.1 C hC.1 B hB.1 fun e => ?_
  subst e
  exact disk_ne hC.1 (prec_eq (hC.1.2.2.1 .left) (prec_trans hC.2 hB.2))

/-- A point which lies in neither a family of disks nor in a closed set with their frontiers has a neighborhood free of both. -/
theorem nbhd {T : Region} {A : Set Chamber} (hA : A ⊆ Z.disks) (hT : IsClosed T) (hf : ∀ C ∈ A, frontier C.U ⊆ T) (hx : x ∉ T)
    (hx' : ∀ C ∈ A, x ∉ C.U) : ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∉ T ∧ ∀ C ∈ A, y ∉ C.U := by
  refine ⟨connectedComponentIn Tᶜ x, hT.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hx, fun y hy =>
    ⟨connectedComponentIn_subset _ _ hy, fun C hC hyC => ?_⟩⟩
  have h1 : connectedComponentIn Tᶜ x ⊆ C.U := by
    have ho := disk_open (hA hC)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨y, hy, hyC⟩ fun w hw => ?_
    by_contra hn
    exact connectedComponentIn_subset _ _ hw.2 (hf C hC (by rw [ho.frontier_eq]; exact ⟨hw.1, hn⟩))
  exact hx' C hC (h1 (mem_connectedComponentIn hx))

/-- **A contact cuts the band.** -/
theorem cut (h : Z.ordered X) (hz : z ∈ Z.contacts) {S : Region} (hS : IsPreconnected S) (hS' : S ⊆ Z.closed \ {z}) :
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

end IGBlueprint.Lib.N57_2Fin
