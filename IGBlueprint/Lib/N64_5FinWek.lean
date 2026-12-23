import IGBlueprint.Lib.N64_5FinSid
import IGBlueprint.Lib.N57_2FinClo

/-!
# Node 64.5: two walks with their disks, without a path

`Weak Z`: two simple walks with the same ends, the same order of the contacts, contacts nowhere dense on the walks, every free point on the edge of a disk, and
the ends outside of the disks. No path is mentioned. From this follow: the disks do not meet the walks (`clean`) and are disjoint (`apart`); near an edge there
is only its disk (`near_edge`); the frontier of the closed band is the union of the walks (`front`); no arc consists of contacts (`thin`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free edge_unique free_point across_open across_sub front_rim front_cases open_sub outside_near contact_of contact_on disk_closed disk_ne)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of band_closed)

local notation "I" => unitInterval

variable {Z Z' : BankPair} {C B : Chamber} {X : Curve} {s : Side} {z : Sph}

structure Weak (Z : BankPair) : Prop where
  simple : ∀ s, (Z s).Simple
  start : ∀ s, (Z s).start = (Z .left).start
  finish : ∀ s, (Z s).finish = (Z .left).finish
  order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y
  free : ∀ s, ∀ l ∈ I, ∀ e ∈ I, l < e → ∃ t ∈ Ioo l e, (Z s).run t ∉ Z.contacts
  edge : ∀ s, ∀ t ∈ I, (Z s).run t ∉ Z.contacts → ∃ C ∈ Z.disks, (Z s).run t ∈ (Z.across C s).openTrace
  off : ∀ C ∈ Z.disks, (Z .left).start ∉ C.U ∧ (Z .left).finish ∉ C.U

theorem weak_of (h : Z.ordered X) : Weak Z := by
  have hc : ∀ s, (Z s).start ∈ Z.contacts ∧ (Z s).finish ∈ Z.contacts := fun s => by
    have a := fun r => (h.1 r).2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(a s).1, ← (a .left).1]; exact run_mem _ mem0
    · rw [(a s).1, ← (a .right).1]; exact run_mem _ mem0
    · rw [(a s).2, ← (a .left).2]; exact run_mem _ mem1
    · rw [(a s).2, ← (a .right).2]; exact run_mem _ mem1
  refine ⟨fun s => (h.1 s).1, fun s => (h.1 s).2.1.trans (h.1 .left).2.1.symm, fun s => (h.1 s).2.2.trans (h.1 .left).2.2.symm, h.2.1,
    fun s l hl e he hle => free_point (h.1 s).1 h.2.2.1 hl he hle, fun s t ht hn => ?_, fun C hC => ?_⟩
  · obtain ⟨C, hC, -⟩ := h.2.2.2.1 s _ ⟨run_mem _ ht, hn⟩
    exact ⟨C, hC⟩
  · have hd := disjoint_left.1 (N57_2Fin.disk_rim h hC)
    exact ⟨fun h1 => hd h1 (Or.inl (hc _).1.1), fun h1 => hd h1 (Or.inl (hc _).2.1)⟩

namespace Weak

variable (h : Weak Z)
include h

theorem start_con : (Z s).start ∈ Z.contacts := by
  refine ⟨?_, ?_⟩
  · rw [h.start s]; exact run_mem _ mem0
  · rw [h.start s, ← h.start .right]; exact run_mem _ mem0

theorem finish_con : (Z s).finish ∈ Z.contacts := by
  refine ⟨?_, ?_⟩
  · rw [h.finish s]; exact run_mem _ mem1
  · rw [h.finish s, ← h.finish .right]; exact run_mem _ mem1

/-- The order of two contacts is the same on each side. -/
theorem side {x y : Sph} (hx : x ∈ Z.contacts) (hy : y ∈ Z.contacts) {r : Side} (hp : (Z s).precedes x y) : (Z r).precedes x y := by
  have h1 := h.order x hx y hy
  cases s <;> cases r <;> first | exact hp | exact h1.1 hp | exact h1.2 hp

/-- **The disks do not meet the walks.** -/
theorem clean (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  suffices key : ∀ s, Disjoint C.U (Z s).trace from disjoint_union_right.2 ⟨key .left, key .right⟩
  intro s
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple s) hC
  have hs := h.simple s
  have hU := disk_open hC
  have hfr : ∀ t ∈ I, (Z s).run t ∈ frontier C.U → t ∈ Icc l e := fun t ht h1 => by
    rcases front_cases hC h1 with h2 | h2 | ⟨r, h2⟩
    · rw [← e1] at h2; rw [hs ht hl h2]; exact ⟨le_rfl, hle.le⟩
    · rw [← e2] at h2; rw [hs ht he h2]; exact ⟨hle.le, le_rfl⟩
    · by_cases hr : r = s
      · subst hr
        rw [e3] at h2
        exact Ioo_subset_Icc_self ((mem_run_Ioo hs hl he ht).1 h2)
      · exact absurd (contact_of (across_sub hC (open_sub _ h2)) (run_mem _ ht) hr) (edge_free h.simple h.order hC h2)
  have hin : ∀ t ∈ Icc l e, (Z s).run t ∈ frontier C.U := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · obtain ⟨f, hf, -⟩ := hC.2.2.2
      rw [← h1, e1, (N38_1Fin.frontier_strip hf).1]
      exact ⟨pt 0, by rw [← N7_3Fin.realPt_zero]; exact N47_2Fin.realPt_front 0, hf.1.2.1⟩
    rcases ht.2.eq_or_lt with h2 | h2
    · obtain ⟨f, hf, -⟩ := hC.2.2.2
      rw [h2, e2, (N38_1Fin.frontier_strip hf).1]
      exact ⟨pole, by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩, hf.1.2.2⟩
    · exact across_open (s := s) hC (by rw [e3]; exact ⟨t, ⟨h1, h2⟩, rfl⟩)
  rw [disjoint_left]
  rintro w hw ⟨t, ht, rfl⟩
  have hnf : t ∉ Icc l e := fun h1 => by
    have := hin t h1
    rw [hU.frontier_eq] at this; exact this.2 hw
  have hoff := h.off C hC
  rw [← h.start s, ← h.finish s] at hoff
  rcases lt_or_ge t l with h1 | h1
  · refine hoff.1 (N14_1.subset_of_frontier (conn_run (Z s) 0 t) hU ?_ ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩, hw⟩ ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
    rintro _ ⟨r, hr, rfl⟩ h2
    exact (hr.2.trans_lt h1).not_ge (hfr r ⟨hr.1, hr.2.trans ht.2⟩ h2).1
  · have h1' : e < t := not_le.1 fun h2 => hnf ⟨h1, h2⟩
    refine hoff.2 (N14_1.subset_of_frontier (conn_run (Z s) t 1) hU ?_ ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, hw⟩ ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩)
    rintro _ ⟨r, hr, rfl⟩ h2
    exact (h1'.trans_le hr.1).not_ge (hfr r ⟨ht.1.trans hr.1, hr.2⟩ h2).2

/-- **The disks are disjoint.** -/
theorem apart (hC : C ∈ Z.disks) (hB : B ∈ Z.disks) (hne : C ≠ B) : Disjoint C.U B.U := by
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 hn
  have key : ∀ {C B : Chamber}, C ∈ Z.disks → B ∈ Z.disks → w ∈ C.U → w ∈ B.U → C.U ⊆ B.U := fun {C B} hC hB h1 h2 =>
    N14_1.subset_of_frontier (disk_conn hC).isPreconnected (disk_open hB)
      (fun x hx hx' => disjoint_left.1 (h.clean hC) hx (front_rim hB hx')) ⟨w, h1, h2⟩
  have hU : C.U = B.U := (key hC hB hw hw').antisymm (key hB hC hw' hw)
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) hC
  obtain ⟨t, ht, hfree⟩ := h.free .left l hl e he hle
  have h1 : (Z .left).run t ∈ (Z.across C .left).openTrace := e3 ▸ ⟨t, ht, rfl⟩
  have h2 := across_open hC h1
  rw [hU] at h2
  rcases front_cases hB h2 with h3 | h3 | ⟨r, h3⟩
  · exact hfree (h3 ▸ hB.2.1)
  · exact hfree (h3 ▸ hB.1)
  · have : r = .left := by_contra fun hr => hfree (contact_of (across_sub hB (open_sub _ h3)) (across_sub hC (open_sub _ h1)) hr)
    subst this
    exact hne (edge_unique h.simple h.order hC hB h1 h3)

/-- **Near an edge there is only its disk.** -/
theorem near_edge (hC : C ∈ Z.disks) (hz : z ∈ (Z.across C s).openTrace) : ∃ O, IsOpen O ∧ z ∈ O ∧ Z.closed ∩ O ⊆ closure C.U := by
  have hs := h.simple s
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times hs hC
  have hzc := edge_free h.simple h.order hC hz
  set R : Set Sph := (Z s.opp).trace ∪ ((Z s).run '' Icc 0 l ∪ (Z s).run '' Icc e 1) with hR
  have hRc : IsClosed R := (N9_8.isClosed_trace _).union ((closed_run _ _ _).union (closed_run _ _ _))
  have hrim : Z.rim ⊆ R ∪ (Z.across C s).openTrace := by
    have h1 : Z.rim = (Z s.opp).trace ∪ (Z s).trace := by cases s; exacts [union_comm _ _, rfl]
    rw [h1, e3]
    rintro v (hv | ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl hv)
    rcases le_or_gt t l with h2 | h2
    · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩))
    rcases le_or_gt e t with h3 | h3
    · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨h3, ht.2⟩, rfl⟩))
    · exact Or.inr ⟨t, ⟨h2, h3⟩, rfl⟩
  have hzR : z ∉ R := by
    have hz' := hz
    rw [e3] at hz'
    obtain ⟨t, ht, rfl⟩ := hz'
    have ht' : t ∈ I := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
    rintro (h1 | h1 | h1)
    · exact hzc (contact_of h1 (run_mem _ ht') (by cases s <;> decide))
    · exact ht.1.not_ge ((mem_run_Icc hs mem0 hl ht').1 h1).2
    · exact ht.2.not_ge ((mem_run_Icc hs he mem1 ht').1 h1).1
  have hO := N47_2Fin.isOpen_comp hRc.isOpen_compl z
  have hzO : z ∈ connectedComponentIn Rᶜ z := mem_connectedComponentIn hzR
  have hOr : ∀ v ∈ connectedComponentIn Rᶜ z, v ∈ Z.rim → v ∈ (Z.across C s).openTrace := fun v hv h1 =>
    (hrim h1).resolve_left (connectedComponentIn_subset _ _ hv)
  refine ⟨_, hO, hzO, ?_⟩
  rintro v ⟨h1 | h1, hvO⟩
  · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
    by_cases hBC : B = C
    · exact hBC ▸ subset_closure hvB
    exfalso
    have hzB : z ∉ B.U := fun h2 => disjoint_left.1 (h.clean hB) h2 (rim_of (across_sub hC (open_sub _ hz)))
    obtain ⟨p, hpO, hpB⟩ : ∃ p ∈ connectedComponentIn Rᶜ z, p ∈ frontier B.U := by
      by_contra hn
      push Not at hn
      exact hzB (N14_1.subset_of_frontier isPreconnected_connectedComponentIn (disk_open hB) hn ⟨v, hvO, hvB⟩ hzO)
    have hp1 := hOr p hpO (front_rim hB hpB)
    have hpc := edge_free h.simple h.order hC hp1
    rcases front_cases hB hpB with rfl | rfl | ⟨r, h2⟩
    · exact hpc hB.2.1
    · exact hpc hB.1
    · have : r = s := by_contra fun h5 => hpc (contact_of (across_sub hB (open_sub _ h2)) (across_sub hC (open_sub _ hp1)) h5)
      subst this
      exact hBC (edge_unique h.simple h.order hB hC h2 hp1)
  · exact frontier_subset_closure (across_open hC (hOr v hvO h1))

/-- The free points are dense on a walk. -/
theorem dense (hz : z ∈ (Z s).trace) {O : Set Sph} (hO : IsOpen O) (hzO : z ∈ O) : ∃ t ∈ I, (Z s).run t ∈ O ∧ (Z s).run t ∉ Z.contacts := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run (Z s))) t hzO
  obtain ⟨l, hl, e, he, hle, hsub⟩ : ∃ l ∈ I, ∃ e ∈ I, l < e ∧ Ioo l e ⊆ Metric.ball t δ := by
    rcases lt_or_ge t 1 with h1 | h1
    · refine ⟨t, ht, min 1 (t + δ), ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩, lt_min h1 (by linarith), fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2, min_le_right 1 (t + δ)]⟩
    · have h2 : t = 1 := le_antisymm ht.2 h1
      refine ⟨max 0 (t - δ), ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩, t, ht, max_lt (by linarith) (by linarith), fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1, le_max_right 0 (t - δ)], by linarith [hu.2]⟩
  obtain ⟨u, hu, hn⟩ := h.free s l hl e he hle
  exact ⟨u, ⟨hl.1.trans hu.1.le, hu.2.le.trans he.2⟩, hb (hsub hu), hn⟩

/-- Near an edge there are points outside of the band. -/
theorem outside (hu : Z.closed ≠ univ) (hC : C ∈ Z.disks) (hz : z ∈ (Z.across C s).openTrace) : z ∈ closure Z.closedᶜ := by
  obtain ⟨O, hO, hzO, hsub⟩ := h.near_edge hC hz
  have hCu : closure C.U ≠ univ := fun e => hu (eq_univ_of_univ_subset (e ▸ disk_closed hC))
  have hout : z ∈ closure (closure C.U)ᶜ := by
    obtain ⟨-, -, -, f, hf, hfb⟩ := hC
    rw [← hfb s] at hz
    obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hz
    exact outside_near hf hCu t
  rw [_root_.mem_closure_iff] at hout ⊢
  intro N hN hzN
  obtain ⟨v, ⟨h1, h2⟩, h3⟩ := hout (O ∩ N) (hO.inter hN) ⟨hzO, hzN⟩
  exact ⟨v, h2, fun h4 => h3 (hsub ⟨h4, h1⟩)⟩

/-- **The frontier of the closed band.** -/
theorem front (hu : Z.closed ≠ univ) : frontier Z.closed = Z.rim := by
  have hc := band_closed Z
  refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
  · rw [hc.frontier_eq] at hw
    refine hw.1.resolve_left fun h1 => hw.2 ?_
    obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
    exact interior_maximal (subset_closure.trans (disk_closed hC)) (disk_open hC) hwC
  · rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (Or.inr hw), ?_⟩
    obtain ⟨s, hs⟩ := N57_2Fin.of_rim hw
    rw [_root_.mem_closure_iff]
    intro N hN hwN
    obtain ⟨t, ht, h1, h2⟩ := h.dense hs hN hwN
    obtain ⟨C, hC, h3⟩ := h.edge s t ht h2
    exact _root_.mem_closure_iff.1 (h.outside hu hC h3) N hN h1

/-- **No arc consists of contacts.** -/
theorem thin (c : Curve) (hc : c.Simple) : ¬ c.trace ⊆ Z.contacts := by
  intro hsub
  have hs := h.simple .left
  have hp : IsPreconnected c.trace := conn_run c 0 1
  have two : ∃ r₁ ∈ I, ∃ r₂ ∈ I, r₁ < r₂ ∧ (Z .left).run r₁ ∈ c.trace ∧ (Z .left).run r₂ ∈ c.trace := by
    obtain ⟨r₁, h1, e1⟩ := (hsub (run_mem c mem0)).1
    obtain ⟨r₂, h2, e2⟩ := (hsub (run_mem c mem1)).1
    have hne : r₁ ≠ r₂ := fun e => zero_ne_one (hc mem0 mem1 (e1.symm.trans ((congrArg _ e).trans e2)))
    rcases hne.lt_or_gt with h3 | h3
    · exact ⟨r₁, h1, r₂, h2, h3, e1 ▸ run_mem c mem0, e2 ▸ run_mem c mem1⟩
    · exact ⟨r₂, h2, r₁, h1, h3, e2 ▸ run_mem c mem1, e1 ▸ run_mem c mem0⟩
  obtain ⟨r₁, h1, r₂, h2, hlt, m1, m2⟩ := two
  obtain ⟨t, ht, hn⟩ := h.free .left r₁ h1 r₂ h2 hlt
  have htI : t ∈ I := ⟨h1.1.trans ht.1.le, ht.2.le.trans h2.2⟩
  obtain ⟨w, hw, h3, h4⟩ := isPreconnected_closed_iff.1 hp _ _ (closed_run (Z .left) 0 t) (closed_run (Z .left) t 1) (fun w hw => by
      obtain ⟨r, hr, rfl⟩ := (hsub hw).1
      exact (le_total r t).imp (fun h => ⟨r, ⟨hr.1, h⟩, rfl⟩) fun h => ⟨r, ⟨h, hr.2⟩, rfl⟩)
    ⟨_, m1, r₁, ⟨h1.1, ht.1.le⟩, rfl⟩ ⟨_, m2, r₂, ⟨ht.2.le, h2.2⟩, rfl⟩
  obtain ⟨r, hr, rfl⟩ := h3
  have h5 := (mem_run_Icc hs htI mem1 ⟨hr.1, hr.2.trans htI.2⟩).1 h4
  rw [le_antisymm hr.2 h5.1] at hw
  exact hn (hsub hw)

theorem tiled (s : Side) (z : Sph) (hz : z ∈ (Z s).trace \ Z.contacts) : ∃! C, C ∈ Z.disks ∧ z ∈ (Z.across C s).openTrace := by
  obtain ⟨⟨t, ht, rfl⟩, hn⟩ := hz
  obtain ⟨C, hC, h1⟩ := h.edge s t ht hn
  exact ⟨C, ⟨hC, h1⟩, fun B hB => edge_unique h.simple h.order hB.1 hC hB.2 h1⟩

end Weak

end IGBlueprint.Lib.N64_5Fin
