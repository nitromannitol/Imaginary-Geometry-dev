import IGBlueprint.Lib.N11_4SqfTwo
import IGBlueprint.Lib.N11_4SqfCst
import IGBlueprint.Lib.N11_4SqfEsc

/-! # Node 11.4, the middle of a walk, `RecStep`: one word

`Two.word`: the last chords of two states with the same records have the same word. Off the gates the readings are those of the states (`Ready.readings`), which are told by the
curves on which the point lies; from a gate one comes off without passing a mark (`escape`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt} {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData}

theorem ray_ne {s : Side} {v : ℝ} (hv : v ∈ s.ray) : v ≠ 0 := by
  rintro rfl
  have : 0 < s.sign * (0 : ℝ) := hv
  simp at this

theorem Readings_univ (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : Readings Φ univ z := by
  have := h.readings
  rwa [ite_eq_right hi] at this

theorem real_bdr (h : Ready Φ N₀ B₀ z) {x : ℝ} (h0 : x ≠ 0) : z.d.f (realPt x) ∈ Bdr Φ z := by
  obtain ⟨t, ht⟩ := ray_or h0
  rcases h.banks t ⟨_, ⟨x, ht, rfl⟩, rfl⟩ with k | k
  · exact .inl (mem_iUnion.2 ⟨_, k⟩)
  · exact .inr k

/-- A boundary point which is not on the open middle lies on the flank or on the path. -/
theorem bdr_wp (h : Ready Φ N₀ B₀ z) {q : Sph} (hq : q ∈ Bdr Φ z) (hn : q ∉ z.x.openTrace) : q ∈ wal Φ z.y ∨ q ∈ z.P.trace := by
  rcases bdr_or hq with k | k | k
  · rcases mid_ends h k hn with e | e
    · right
      rw [e, ← h.way.start, ← N11_4Ssn.prefix_start (cut_prefix (way z.u z.m) {z.d.launch})]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · left
      obtain ⟨φ, V, L, -⟩ := h.lane
      have hc := L.chord
      have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
      have e1 : Φ.b.turn (pt 0) = pt 0 ∨ Φ.b.turn (pt 0) = pole := by
        show (endB Φ.i).turn _ = _ ∨ (endB Φ.i).turn _ = _
        cases Φ.i <;> simp [endB, End.turn, e0]
      rw [e, ← wal_flk z.x z.y]
      rcases e1 with e | e <;> rw [e]
      · exact hc.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact hc.2.1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · exact .inl k
  · exact .inr k

/-! ### The curves on which a point of the last domain lies -/

theorem Lst.cl_mem (l : Lst Φ z γ d) {p : Sph} (hp : p ∈ closure half) : d.f p ∈ closure d.region :=
  ((l.cl.good.2.1.2 p hp).mono subset_closure).mem_closure_image hp

theorem Two.mem_P (h : Two Φ N₀ B₀ z z' γ γ' d d') {q : Sph} (hq : q ∈ closure d.region) : q ∈ z.P.trace ↔ q ∈ z'.P.trace := by
  constructor
  · exact fun k => recP_sub h.r' h.i' (recP_eq h.rf ▸ (h.l.edge q hq (.inr k)).p k)
  · exact fun k => recP_sub h.r h.i ((recP_eq h.rf).symm ▸ (h.l'.edge q (h.region ▸ hq) (.inr k)).p k)

theorem Two.sub_x (h : Two Φ N₀ B₀ z z' γ γ' d d') {q : Sph} (hq : q ∈ closure d.region) (k : q ∈ z.x.openTrace) : q ∈ z'.x.openTrace := by
  have h1 : q ∈ z'.x.trace := recX_sub (recX_eq h.rf ▸ (h.l.edge q hq (x_bdr (image_mono Ioo_subset_Icc_self k))).x (image_mono Ioo_subset_Icc_self k))
  by_contra hn
  obtain ⟨φ, V, L, -⟩ := h.r.lane
  have h2 : q ∈ half := L.mid.2.2 k
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  have e2 : q = pt 0 ∨ q = pole := by
    rcases mid_ends h.r' h1 hn with e | e <;> rw [e]
    · show (endA Φ.i).turn _ = _ ∨ (endA Φ.i).turn _ = _
      cases Φ.i <;> simp [endA, End.turn, e0]
    · show (endB Φ.i).turn _ = _ ∨ (endB Φ.i).turn _ = _
      cases Φ.i <;> simp [endB, End.turn, e0]
  rcases e2 with rfl | rfl
  · exact pt0_not h2
  · exact N17_2Comp.pole_not_mem_half h2

/-- A point of the flank of the one is on the flank of the other, unless it is at a boxed end on both the path and the flank. -/
theorem Two.sub_W (h : Two Φ N₀ B₀ z z' γ γ' d d') {q : Sph} (hq : q ∈ closure d.region) (k : q ∈ wal Φ z.y) :
    q ∈ wal Φ z'.y ∨ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∧ q ∈ z.P.trace) :=
  ((h.l.edge q hq (wal_bdr k)).w k).imp_left fun k => recW_sub h.r' (recW_eq h.rf ▸ k)

/-! ### The reading along a common piece of flank and path -/

theorem both_val (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {S : Set Sph} {R : ℝ → ℝ → Prop} (D : Dn z.d d S R) {s : Side} {a b c ρ : ℝ} (hab : a < b)
    (hs : ∀ w ∈ Ioo a b, w ∈ s.ray ∧ d.f (realPt w) ∉ S) (hm : ∀ w ∈ Ioo a b, d.f (realPt w) ∈ z.P.trace ∩ wal Φ z.y)
    (hc : ∀ w ∈ Ioo a b, d.w.cum s |w| = c) (hr : ∀ w ∈ Ioo a b, rdg Φ (d.f (realPt w)) = ρ) : c = -2 - ρ := by
  obtain ⟨a₁, ha, ha'⟩ := exists_between hab
  obtain ⟨b₁, hb, hb'⟩ := exists_between ha'
  have sub : Icc a₁ b₁ ⊆ Ioo a b := fun w hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb'⟩
  obtain ⟨a', b', h1, h2⟩ := D.iv a₁ b₁ hb (fun k => ray_ne (hs 0 (sub k)).1 rfl) fun v hv => (hs v (sub hv)).2
  have key : ∀ x ∈ Icc a' b', ∃ w ∈ Ioo a b, x ∈ s.ray ∧ z.d.f (realPt x) = d.f (realPt w) ∧ z.d.w.cum s |x| = c := fun x hx => by
    obtain ⟨w, hw, r⟩ := h2 x hx
    obtain ⟨-, -, e, t, t1, t2, t3⟩ := D.pair x w r
    obtain rfl := N8_1Fin.mem_ray_unique t2 (hs w (sub hw)).1
    exact ⟨w, sub hw, t1, e, t3.trans (hc w (sub hw))⟩
  obtain ⟨x, hx, hxm⟩ : ∃ x ∈ Ioo a' b', x ∉ z.d.w.marks := ((Ioo_infinite h1).sdiff (N4_1.marks_finite z.d.w)).nonempty
  obtain ⟨w, hw, -, e, e'⟩ := key x (Ioo_subset_Icc_self hx)
  rw [← e', (Readings_univ h hi).both s a' b' (fun y hy => (key y (Ioo_subset_Icc_self hy)).elim fun _ k => k.2.1) (fun y hy => ?_) x hx hxm, e, hr w hw]
  obtain ⟨w', hw', -, k, -⟩ := key y (Ioo_subset_Icc_self hy)
  rw [k]; exact ⟨⟨mem_univ _, (hm w' hw').1⟩, (hm w' hw').2⟩

/-- At a boxed end the path does not run along the flank. -/
theorem no_run (h : Ready Φ N₀ B₀ z) (hB : Boxed Φ.i Φ.a Φ.u) {S : Set Sph} {R : ℝ → ℝ → Prop} (D : Dn z.d d S R) {a b : ℝ} (hab : a < b)
    (hs : ∀ w ∈ Ioo a b, w ≠ 0 ∧ d.f (realPt w) ∉ S) (hw : ∀ w ∈ Ioo a b, d.f (realPt w) ∈ wnd Φ Φ.a) (hm : ∀ w ∈ Ioo a b, d.f (realPt w) ∈ z.P.trace ∩ wal Φ z.y) : False := by
  obtain ⟨a₁, ha, ha'⟩ := exists_between hab
  obtain ⟨b₁, hb, hb'⟩ := exists_between ha'
  have sub : Icc a₁ b₁ ⊆ Ioo a b := fun w hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb'⟩
  obtain ⟨a', b', h1, h2⟩ := D.iv a₁ b₁ hb (fun k => (hs 0 (sub k)).1 rfl) fun v hv => (hs v (sub hv)).2
  have key : ∀ x ∈ Icc a' b', ∃ w ∈ Ioo a b, z.d.f (realPt x) = d.f (realPt w) := fun x hx => by
    obtain ⟨w, hw, r⟩ := h2 x hx
    exact ⟨w, sub hw, (D.pair x w r).2.2.1⟩
  obtain ⟨r, hr, hn⟩ := h.thin hB a' b' h1 fun r hr => by
    obtain ⟨w, k, e⟩ := key r (Ioo_subset_Icc_self hr)
    rw [e]; exact hw w k
  obtain ⟨w, k, e⟩ := key r (Ioo_subset_Icc_self hr)
  exact hn (e ▸ hm w k)

/-- Finitely many bad accesses. -/
theorem bad_fin {e e' : ChordData} {S : Set Sph} {R : ℝ → ℝ → Prop} (D : Dn e e' S R) : {w | ∃ u ∈ e.w.marks, R u w}.Finite := by
  have : {w | ∃ u ∈ e.w.marks, R u w} = ⋃ u ∈ e.w.marks, {w | R u w} := by ext w; simp
  rw [this]
  exact (N4_1.marks_finite e.w).biUnion fun u _ => Set.Subsingleton.finite fun w hw w' hw' => D.inj u w w' hw hw'

theorem used_gts (z : Pt) (γ : Fin 3 → ℂ → Sph) {q : Sph} : q ∈ gts (used z γ) ↔ ∃ j, Act j z ∧ q ∈ γ j '' long := by
  rw [mem_gts]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩

theorem Two.gts_eq (h : Two Φ N₀ B₀ z z' γ γ' d d') : gts (used z γ) = gts (used z' γ') := by
  ext q
  rw [used_gts, used_gts]
  constructor
  · rintro ⟨j, hj, k⟩; exact ⟨j, (h.act j).1 hj, (h.gate j hj).image_eq ▸ k⟩
  · rintro ⟨j, hj, k⟩; exact ⟨j, (h.act j).2 hj, (h.gate j ((h.act j).2 hj)).image_eq ▸ k⟩

theorem Lst.gts_closed (l : Lst Φ z γ d) : IsClosed (gts (used z γ)) := by
  have e : gts (used z γ) = ⋃ j : {j // Act j z}, γ j '' long := by
    ext q; rw [used_gts, mem_iUnion]; exact ⟨fun ⟨j, hj, k⟩ => ⟨⟨j, hj⟩, k⟩, fun ⟨⟨j, hj⟩, k⟩ => ⟨j, hj, k⟩⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun j => l.closed j j.2

end IGBlueprint.Lib.N11_4Sqf
