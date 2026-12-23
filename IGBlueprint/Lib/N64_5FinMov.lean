import IGBlueprint.Lib.N64_5FinWek

/-!
# Node 64.5: disks of one pair of walks as disks of another pair

* `disk_side`: a disk lies before a contact or after it.
* `disk_move`: a disk between pieces of the walks which run along pieces of other walks is a disk there.
* `disk_new`: a region with a chart along a gap of the contacts is a disk.
* `weak_mk`: the properties of `Weak` from a set of disks which covers the free points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free edge_unique across_sub open_sub contact_of contact_on disk_ne)

local notation "I" => unitInterval

variable {Z Z' : BankPair} {C B D : Chamber} {F : SphereMap} {f : SphereMap} {s σ : Side} {x y z : Sph}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl
theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> decide
theorem side_or (σ s : Side) : s = σ ∨ s = σ.opp := by cases s <;> cases σ <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem both {P : Side → Prop} (σ : Side) (h : P σ) (h' : P σ.opp) (s : Side) : P s := by
  rcases side_or σ s with rfl | rfl; exacts [h, h']

theorem con_iff (σ : Side) (z : Sph) : z ∈ Z.contacts ↔ z ∈ (Z σ).trace ∧ z ∈ (Z σ.opp).trace := by
  cases σ
  · exact Iff.rfl
  · exact and_comm

theorem rim_iff (σ : Side) (z : Sph) : z ∈ Z.rim ↔ z ∈ (Z σ).trace ∨ z ∈ (Z σ.opp).trace := by
  cases σ
  · exact Iff.rfl
  · exact or_comm

/-- The edges of a disk in the clocks of the walks. -/
theorem edge_at (hs : ∀ s, (Z s).Simple) (hC : C ∈ Z.disks) {l e : ℝ} (hl : l ∈ I) (he : e ∈ I) (e1 : (Z s).run l = C.leave) (e2 : (Z s).run e = C.enter) :
    l < e ∧ (Z.across C s).openTrace = (Z s).run '' Ioo l e := by
  obtain ⟨l', hl', e', he', hle, e1', e2', e3⟩ := edge_times (hs s) hC
  have h1 := hs s hl hl' (e1.trans e1'.symm)
  have h2 := hs s he he' (e2.trans e2'.symm)
  subst h1; subst h2
  exact ⟨hle, e3⟩

/-- **A disk lies before a contact or after it.** -/
theorem disk_side (h : Weak Z) (hC : C ∈ Z.disks) {π : Side → ℝ} (hπ : ∀ s, π s ∈ I) (hx : ∀ s, (Z s).run (π s) = x) :
    (∀ s, (∃ t ∈ Icc 0 (π s), (Z s).run t = C.leave) ∧ ∃ t ∈ Icc 0 (π s), (Z s).run t = C.enter) ∨
      ∀ s, (∃ t ∈ Icc (π s) 1, (Z s).run t = C.leave) ∧ ∃ t ∈ Icc (π s) 1, (Z s).run t = C.enter := by
  have hxc : x ∈ Z.contacts := ⟨hx .left ▸ run_mem _ (hπ _), hx .right ▸ run_mem _ (hπ _)⟩
  have key : ∀ s, (Z s).precedes C.enter x ∨ (Z s).precedes x C.leave := fun s => by
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple s) hC
    rw [← e1, ← e2, ← hx s]
    rw [prec_iff (h.simple s) he (hπ s), prec_iff (h.simple s) (hπ s) hl]
    by_contra hn
    push Not at hn
    refine edge_free h.simple h.order hC (s := s) (w := x) ?_ hxc
    rw [e3, ← hx s]; exact ⟨_, ⟨hn.2, hn.1⟩, rfl⟩
  have conv : ∀ s, (∃ l ∈ I, ∃ e ∈ I, l < e ∧ (Z s).run l = C.leave ∧ (Z s).run e = C.enter) := fun s => by
    obtain ⟨l, hl, e, he, hle, e1, e2, -⟩ := edge_times (h.simple s) hC
    exact ⟨l, hl, e, he, hle, e1, e2⟩
  rcases key .left with h1 | h1
  · left
    intro s
    have h2 := h.side hC.1 hxc (r := s) h1
    obtain ⟨l, hl, e, he, hle, e1, e2⟩ := conv s
    rw [← e2, ← hx s, prec_iff (h.simple s) he (hπ s)] at h2
    exact ⟨⟨l, ⟨hl.1, hle.le.trans h2⟩, e1⟩, e, ⟨he.1, h2⟩, e2⟩
  · right
    intro s
    have h2 := h.side hxc hC.2.1 (r := s) h1
    obtain ⟨l, hl, e, he, hle, e1, e2⟩ := conv s
    rw [← e1, ← hx s, prec_iff (h.simple s) (hπ s) hl] at h2
    exact ⟨⟨l, ⟨h2, hl.2⟩, e1⟩, e, ⟨h2.trans hle.le, he.2⟩, e2⟩

/-- **A region along a gap of the contacts is a disk.** -/
theorem disk_new (hs : ∀ s, (Z s).Simple) {l e : Side → ℝ} (hl : ∀ s, l s ∈ I) (he : ∀ s, e s ∈ I) (hle : ∀ s, l s < e s)
    (h1 : ∀ s, (Z s).run (l s) = D.leave) (h2 : ∀ s, (Z s).run (e s) = D.enter) (hf : StripChart f D.U D.leave D.enter)
    (hb : ∀ s, bank f s = (Z s).run '' Ioo (l s) (e s)) :
    D ∈ Z.disks ∧ ∀ s, (Z.across D s).openTrace = (Z s).run '' Ioo (l s) (e s) := by
  have h3 : ∀ s, (Z.across D s).openTrace = (Z s).run '' Ioo (l s) (e s) := fun s => by
    show ((Z s).between D.leave D.enter).openTrace = _
    rw [← h1 s, ← h2 s]; exact (N15_8Fin.run_arc (hs s) (hl s) (he s) (hle s)).2
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun s => ?_, f, hf, fun s => (hb s).trans (h3 s).symm⟩, h3⟩
  · rw [← h2 .left]; exact run_mem _ (he _)
  · rw [← h2 .right]; exact run_mem _ (he _)
  · rw [← h1 .left]; exact run_mem _ (hl _)
  · rw [← h1 .right]; exact run_mem _ (hl _)
  · rw [← h1 s, ← h2 s, prec_iff (hs s) (hl s) (he s)]; exact (hle s).le

/-- **A disk goes over to walks which run along the images of the walks.** -/
theorem disk_move (hs : ∀ s, (Z s).Simple) (hs' : ∀ s, (Z' s).Simple) (hC : C ∈ Z.disks) {u v u' v' : Side → ℝ} {χ : Side → ℝ → ℝ}
    (T : ∀ s, Trk F (Z s) (u s) (v s) (Z' s) (u' s) (v' s) (χ s))
    (hin : ∀ s, (∃ t ∈ Icc (u s) (v s), (Z s).run t = C.leave) ∧ ∃ t ∈ Icc (u s) (v s), (Z s).run t = C.enter)
    (hF : ∀ f, StripChart f C.U C.leave C.enter → StripChart (F ∘ f) (F '' C.U) (F C.leave) (F C.enter)) :
    C.image F ∈ Z'.disks ∧ ∀ s, (Z'.across (C.image F) s).openTrace = F '' (Z.across C s).openTrace := by
  choose hl he using hin
  choose l hl e1 using hl
  choose e he e2 using he
  have h1 : ∀ s, l s < e s ∧ (Z.across C s).openTrace = (Z s).run '' Ioo (l s) (e s) := fun s =>
    edge_at hs hC ((T s).inI (hl s)) ((T s).inI (he s)) (e1 s) (e2 s)
  obtain ⟨-, -, -, f, hf, hfb⟩ := hC
  have h2 : ∀ s, (Z' s).run '' Ioo (χ s (l s)) (χ s (e s)) = F '' (Z.across C s).openTrace := fun s => by
    rw [((T s).sub (hl s) (he s) (h1 s).1).image, (h1 s).2]
  obtain ⟨h3, h4⟩ := disk_new (D := C.image F) (f := F ∘ f) hs' (l := fun s => χ s (l s)) (e := fun s => χ s (e s)) (fun s => (T s).mem (hl s))
    (fun s => (T s).mem (he s)) (fun s => (T s).mono (hl s) (he s) (h1 s).1) (fun s => by
      show (Z' s).run _ = F C.leave
      rw [(T s).run _ (hl s), e1]) (fun s => by
      show (Z' s).run _ = F C.enter
      rw [(T s).run _ (he s), e2]) (hF f hf) fun s => by
      rw [h2 s, ← hfb s]; unfold bank; rw [image_comp]
  exact ⟨h3, fun s => (h4 s).trans (h2 s)⟩

theorem image_id' (C : Chamber) : C.image id = C := by
  cases C; simp [Chamber.image]

/-- The contacts have the same order on both walks. -/
theorem order_of (σ : Side) (hs : ∀ s, (Z s).Simple) (h : ∀ t ∈ I, ∀ t' ∈ I, ∀ u ∈ I, ∀ u' ∈ I, (Z σ).run t = (Z σ.opp).run u →
    (Z σ).run t' = (Z σ.opp).run u' → t < t' → u < u') :
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y := by
  have key : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z σ).precedes x y ↔ (Z σ.opp).precedes x y := fun x hx y hy => by
    obtain ⟨⟨t, ht, rfl⟩, u, hu, e⟩ := (con_iff σ x).1 hx
    obtain ⟨⟨t', ht', rfl⟩, u', hu', e'⟩ := (con_iff σ y).1 hy
    rw [prec_iff (hs σ) ht ht', ← e, ← e', prec_iff (hs σ.opp) hu hu']
    constructor
    · intro h1
      rcases h1.eq_or_lt with h2 | h2
      · subst h2; rw [hs σ.opp hu hu' (e.trans e'.symm)]
      · exact (h t ht t' ht' u hu u' hu' e.symm e'.symm h2).le
    · intro h1
      by_contra h2
      exact (h t' ht' t ht u' hu' u hu e'.symm e.symm (not_le.1 h2)).not_ge h1
  intro x hx y hy
  cases σ
  · exact key x hx y hy
  · exact (key x hx y hy).symm

/-- **The disks are known when the free points are covered.** -/
theorem weak_mk (G : Set Chamber) (simple : ∀ s, (Z s).Simple) (start : ∀ s, (Z s).start = (Z .left).start) (finish : ∀ s, (Z s).finish = (Z .left).finish)
    (order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (free : ∀ s, ∀ l ∈ I, ∀ e ∈ I, l < e → ∃ t ∈ Ioo l e, (Z s).run t ∉ Z.contacts) (hG : G ⊆ Z.disks)
    (edge : ∀ s, ∀ t ∈ I, (Z s).run t ∉ Z.contacts → ∃ C ∈ G, (Z s).run t ∈ (Z.across C s).openTrace)
    (off : ∀ C ∈ G, (Z .left).start ∉ C.U ∧ (Z .left).finish ∉ C.U) : Weak Z ∧ Z.disks = G := by
  have h1 : Z.disks = G := by
    refine Subset.antisymm (fun D hD => ?_) hG
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (simple .left) hD
    obtain ⟨t, ht, hn⟩ := free .left l hl e he hle
    obtain ⟨C, hC, h2⟩ := edge .left t ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩ hn
    exact edge_unique simple order hD (hG hC) (e3 ▸ ⟨t, ht, rfl⟩) h2 ▸ hC
  exact ⟨⟨simple, start, finish, order, free, h1 ▸ edge, h1 ▸ off⟩, h1⟩

end IGBlueprint.Lib.N64_5Fin
