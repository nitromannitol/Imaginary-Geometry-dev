import IGBlueprint.Lib.N57_2FinSep

/-!
# Node 57.2: the closed band determines the two banks

`banks_eq`: two ordered bands with the same closed set and the same two ends are equal. The disks are the components of the interior; the two
marked points of a disk are found by cutting the band at a contact (`cut`); the two sides of a disk come from its chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {x y z w : Sph} {X X' : Curve} {s : Side} {Z Z' : BankPair} {C D : Chamber}

theorem in_disk (hw : w ∈ Z.closed) (hr : w ∉ Z.rim) : ∃ C ∈ Z.disks, w ∈ C.U := by
  rcases hw with hw | hw
  · obtain ⟨C, hC, h⟩ := mem_iUnion₂.1 hw; exact ⟨C, hC, h⟩
  · exact absurd hw hr

theorem rim_eq (h : Z.ordered X) : frontier Z.closed = Z.rim := h.2.2.2.2.2.2.2.2.2.2.2.2

theorem same_rim (h : Z.ordered X) (h' : Z'.ordered X') (hc : Z.closed = Z'.closed) : Z.rim = Z'.rim := by
  rw [← rim_eq h, ← rim_eq h', hc]

theorem disk_sub (h : Z.ordered X) (h' : Z'.ordered X') (hc : Z.closed = Z'.closed) (hC : C ∈ Z.disks) (hD : D ∈ Z'.disks)
    (hw : w ∈ C.U) (hw' : w ∈ D.U) : D.U ⊆ C.U := by
  have ho := disk_open hC
  refine (disk_conn hD).2.subset_of_closure_inter_subset ho ⟨w, hw', hw⟩ fun v hv => ?_
  by_contra hn
  have h1 : v ∈ frontier C.U := by rw [ho.frontier_eq]; exact ⟨hv.1, hn⟩
  exact disjoint_left.1 (disk_rim h' hD) hv.2 (same_rim h h' hc ▸ front_rim hC h1)

theorem exists_disk (h : Z.ordered X) (h' : Z'.ordered X') (hc : Z.closed = Z'.closed) (hC : C ∈ Z.disks) :
    ∃ D ∈ Z'.disks, D.U = C.U := by
  obtain ⟨w, hw⟩ := (disk_conn hC).1
  have h1 : w ∈ Z.closed := Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)
  obtain ⟨D, hD, hwD⟩ := in_disk (hc ▸ h1) (same_rim h h' hc ▸ disjoint_left.1 (disk_rim h hC) hw)
  exact ⟨D, hD, Subset.antisymm (disk_sub h h' hc hC hD hw hwD) (disk_sub h' h hc.symm hD hC hwD hw)⟩

theorem enter_front (hC : C ∈ Z.disks) : C.enter ∈ frontier C.U ∧ C.leave ∈ frontier C.U := by
  obtain ⟨-, -, -, f, hf, -⟩ := hC
  have h1 := (N38_1Fin.frontier_strip hf).1
  have hp : pole ∈ frontier half := by
    rw [N1_1.isOpen_half.frontier_eq]
    exact ⟨N17_2Chart.pole_mem, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩
  have h0 : pt 0 ∈ frontier half := by have := realPt_front 0; rwa [N7_3Fin.realPt_zero] at this
  rw [h1]
  exact ⟨⟨_, hp, hf.1.2.2⟩, ⟨_, h0, hf.1.2.1⟩⟩

/-- On the frontier of a disk every other point lies strictly before the entrance and strictly behind the exit. -/
theorem front_order (h : Z.ordered X) (hC : C ∈ Z.disks) (hw : w ∈ frontier C.U) (s : Side) :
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

/-- The end part of a bank is connected. -/
theorem tail_conn {c : Curve} (hc : c.Simple) (hz : z ∈ c.trace) :
    IsPreconnected {w | c.precedes w z} ∧ IsPreconnected {w | c.precedes z w} := by
  obtain ⟨t, ht, e⟩ := hz
  have hq := prec_run hc ht e
  rw [hq.1, hq.2]
  exact ⟨isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn,
    isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn⟩

theorem start_last (h : Z.ordered X) (hz : z ∈ (Z s).trace) : (Z s).precedes z X.start ∧ (Z s).precedes X.finish z := by
  obtain ⟨t, ht, e⟩ := hz
  have hq := prec_run (h.1 s).1 ht e
  constructor
  · have : X.start ∈ {w | (Z s).precedes z w} := by rw [hq.2]; exact ⟨1, ⟨ht.2, le_rfl⟩, (h.1 s).2.2⟩
    exact this
  · have : X.finish ∈ {w | (Z s).precedes w z} := by rw [hq.1]; exact ⟨0, ⟨le_rfl, ht.1⟩, (h.1 s).2.1⟩
    exact this

theorem enter_core (h : Z.ordered X) (h' : Z'.ordered X') (hs : X.start = X'.start) (hc : Z.closed = Z'.closed)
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

theorem leave_core (h : Z.ordered X) (h' : Z'.ordered X') (hs : X.finish = X'.finish) (hc : Z.closed = Z'.closed)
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

theorem disk_same (h : Z.ordered X) (h' : Z'.ordered X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish)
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
theorem trace_other (h : Z.ordered X) (s : Side) : (Z s).trace = Z.rim \ ⋃ C ∈ Z.disks, (Z.across C s.opp).openTrace := by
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

/-- The dilations keep the two rays. -/
theorem bank_dil {f g : SphereMap} {a : ℝ} (ha : 0 < a) (he : EqOn f (g ∘ dilation a) (closure half)) (s : Side) : bank f s ⊆ bank g s := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have h1 : dilation a (realPt t) = realPt (a * t) := by
    rw [N17_2Chart.dilation_eq]
    show pt _ = pt _
    push_cast; simp
  rw [he (real_cl t)]
  refine ⟨realPt (a * t), ⟨a * t, ?_, rfl⟩, by rw [← h1]; rfl⟩
  show 0 < s.sign * (a * t)
  have : 0 < s.sign * t := ht
  nlinarith

theorem edge_same (hU : pole ∉ C.U) (hC : C ∈ Z.disks) (hC' : C ∈ Z'.disks) (s : Side) :
    (Z.across C s).openTrace = (Z'.across C s).openTrace := by
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  obtain ⟨g, hg, hgb⟩ := hC'.2.2.2
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique hU hf hg
  obtain ⟨b, hb, he'⟩ := N17_2Chart.stripChart_unique hU hg hf
  rw [← hfb s, ← hgb s]
  exact Subset.antisymm (bank_dil ha he s) (bank_dil hb he' s)

/-- **The closed band determines the banks**, if infinity is in no disk. -/
theorem banks_eq' (h : Z.ordered X) (h' : Z'.ordered X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish) (hp : ∀ C ∈ Z.disks, pole ∉ C.U)
    (hc : Z.closed = Z'.closed) : Z = Z' := by
  have hd : Z.disks = Z'.disks :=
    Subset.antisymm (fun C hC => disk_same h h' h0 h1 hc hC) fun C hC => disk_same h' h h0.symm h1.symm hc.symm hC
  funext s
  refine N9_4Fin.simple_eq (h.1 s).1 (h'.1 s).1 ?_ (by rw [(h.1 s).2.1, (h'.1 s).2.1, h1]) (by rw [(h.1 s).2.2, (h'.1 s).2.2, h0])
  rw [trace_other h, trace_other h', same_rim h h' hc, hd]
  congr 1
  exact iUnion₂_congr fun C hC => edge_same (hp C (hd ▸ hC)) (hd ▸ hC) hC s.opp

/-- **The closed band determines the banks.** -/
theorem banks_eq (h : Z.ordered X) (h' : Z'.ordered X') (h0 : X.start = X'.start) (h1 : X.finish = X'.finish) (hp : X.start = pole)
    (hc : Z.closed = Z'.closed) : Z = Z' :=
  banks_eq' h h' h0 h1 (fun C hC hm => disjoint_left.1 (disk_rim h hC) hm (by
    rw [← hp, ← (h.1 .left).2.2]; exact Or.inl ⟨1, mem1, rfl⟩)) hc

end IGBlueprint.Lib.N57_2Fin
