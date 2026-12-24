import IGBlueprint.Lib.N11_4SsnLnk
import IGBlueprint.Lib.S2_N11_4AfterGate

/-! # Node 11.4, `AfterStep`: points of the flank which are seen once

`once`: a point of the flank off the path has one place on the closed half plane of the chord. `bdry`: where the boundary points of a posed chord lie. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Rtw.Site (line_conn)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {Z : Set Sph}

theorem once_tr_closed (c : Curve) : IsClosed c.trace := (N4_1.isCompact_trace c).isClosed

theorem end_two (e : End) : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
  rcases e with _ | _
  · exact Or.inl rfl
  · exact Or.inr N15_7.stripChart_exchange.1.2.1

theorem end_out (e : End) : e.turn (pt 0) ∉ half := by
  rcases end_two e with h | h <;> rw [h]
  exacts [N11_4Rtw.zero_off, N11_4Rtw.pole_off]

/-- The pieces of a simple curve beside one of its points hang on every connected set which holds its ends. -/
theorem once_piece {c : Curve} (hc : c.Simple) {L : Set Sph} {p : Sph} (hL : IsPreconnected (L \ {p})) (h0 : c.start ∈ L) (h1 : c.finish ∈ L) {q : Sph}
    (hq : q ∈ c.trace) (hqp : q ≠ p) : ∃ G ⊆ (L ∪ c.trace) \ {p}, (L \ {p}) ⊆ G ∧ q ∈ G ∧ IsPreconnected G := by
  have arc : ∀ x y : ℝ, x ∈ unitInterval → y ∈ unitInterval → (∀ r ∈ Icc x y, c.run r ≠ p) → c.run '' Icc x y ⊆ (L ∪ c.trace) \ {p} := by
    rintro x y hx hy h _ ⟨r, hr, rfl⟩
    exact ⟨Or.inr ⟨r, ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩, rfl⟩, h r hr⟩
  have pc : ∀ x y : ℝ, IsPreconnected (c.run '' Icc x y) := fun x y => isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn
  have base : L \ {p} ⊆ (L ∪ c.trace) \ {p} := sdiff_subset_sdiff_left subset_union_left
  obtain ⟨r, hr, rfl⟩ := hq
  by_cases hl : ∀ r' ∈ Icc 0 r, c.run r' ≠ p
  · refine ⟨(L \ {p}) ∪ c.run '' Icc 0 r, union_subset base (arc 0 r N11_3Fin.I0 hr hl), subset_union_left, Or.inr ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩, ?_⟩
    exact hL.union (c.run 0) ⟨h0, hl 0 ⟨le_rfl, hr.1⟩⟩ ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩ (pc 0 r)
  · push Not at hl
    obtain ⟨r₀, hr₀, rfl⟩ := hl
    have hr0 : r₀ ∈ unitInterval := ⟨hr₀.1, hr₀.2.trans hr.2⟩
    have hlt : r₀ < r := hr₀.2.lt_of_ne fun h => hqp (by rw [h])
    have hm : ∀ r' ∈ Icc r 1, c.run r' ≠ c.run r₀ := fun r' h' e => by
      have := hc ⟨hr.1.trans h'.1, h'.2⟩ hr0 e
      linarith [h'.1]
    refine ⟨(L \ {c.run r₀}) ∪ c.run '' Icc r 1, union_subset base (arc r 1 hr N11_3Fin.I1 hm), subset_union_left, Or.inr ⟨r, ⟨le_rfl, hr.2⟩, rfl⟩, ?_⟩
    exact hL.union (c.run 1) ⟨h1, hm 1 ⟨hr.2, le_rfl⟩⟩ ⟨1, ⟨hr.2, le_rfl⟩, rfl⟩ (pc r 1)

theorem chord_ends {c : Curve} (h : halfChord c) : c.start ∈ halfᶜ ∧ c.finish ∈ halfᶜ := by
  rw [h.1, h.2.1]; exact ⟨N11_4Rtw.zero_off, N11_4Rtw.pole_off⟩

/-- **A point of the flank off the path is seen once.** -/
theorem Posed.once (h : Posed Φ Z z) {p : Sph} (hp : p ∈ wal Φ z.y) (hP : p ∉ z.P.trace) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half)
    (eu : z.d.f u = p) (ev : z.d.f v = p) : u = v := by
  obtain ⟨φ, V, L, -, -⟩ := h.lane
  have hy := L.chord
  have hsy := L.simple
  have ey := wal_eq (Φ := Φ) z.x z.y
  have hcl : p ∈ closure half := hy.2.2 (ey ▸ hp)
  have hl := line_conn hcl
  have hR := h.region
  rw [flks] at hR
  have e : (halfᶜ ∪ ((wal Φ z.y ∪ z.x.trace) ∪ z.P.trace))ᶜ = half \ ((wal Φ z.y ∪ z.x.trace) ∪ z.P.trace) := by
    rw [compl_union, compl_compl]; rfl
  have hw : IsClosed (wal Φ z.y) := once_tr_closed _
  refine N11_4.preimage_unique (F := halfᶜ ∪ ((wal Φ z.y ∪ z.x.trace) ∪ z.P.trace))
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl.union ((hw.union (once_tr_closed _)).union (once_tr_closed _)))
    (e ▸ hR) h.chart (Or.inr (Or.inl (Or.inl hp))) ?_ hu hv eu ev
  have hst : z.P.start ∈ halfᶜ \ {p} := ⟨h.start ▸ end_out _, fun k => hP (mem_singleton_iff.1 k ▸ ⟨0, N11_3Fin.I0, rfl⟩)⟩
  refine isPreconnected_of_forall (z.P.start) fun q hq => ?_
  have big : ∀ G T : Set Sph, G ⊆ (halfᶜ ∪ T) \ {p} → T ⊆ (wal Φ z.y ∪ z.x.trace) ∪ z.P.trace →
      G ⊆ (halfᶜ ∪ ((wal Φ z.y ∪ z.x.trace) ∪ z.P.trace)) \ {p} := fun G T h1 h2 => h1.trans (sdiff_subset_sdiff_left (union_subset_union_right _ h2))
  rcases hq.1 with h1 | (h1 | h1) | h1
  · exact ⟨halfᶜ \ {p}, sdiff_subset_sdiff_left subset_union_left, hst, ⟨h1, hq.2⟩, hl⟩
  · rw [ey] at h1
    obtain ⟨G, g1, g2, g3, g4⟩ := once_piece hsy hl (chord_ends hy).1 (chord_ends hy).2 h1 hq.2
    exact ⟨G, big G _ g1 (by rw [ey]; exact subset_union_left.trans subset_union_left), g2 hst, g3, g4⟩
  · obtain ⟨G, g1, g2, g3, g4⟩ := once_piece L.mid.2.1 hl (chord_ends L.mid.1).1 (chord_ends L.mid.1).2 h1 hq.2
    exact ⟨G, big G _ g1 (subset_union_right.trans subset_union_left), g2 hst, g3, g4⟩
  · refine ⟨z.P.trace, fun q' h' => ⟨Or.inr (Or.inr h'), fun k => hP (mem_singleton_iff.1 k ▸ h')⟩, ⟨0, N11_3Fin.I0, rfl⟩, h1, ?_⟩
    exact isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn

theorem Posed.cut_closed (_ : Posed Φ Z z) : IsClosed ((wal Φ z.y ∪ z.x.trace) ∪ z.P.trace) := ((once_tr_closed _).union (once_tr_closed _)).union (once_tr_closed _)

theorem Posed.bank_cut (h : Posed Φ Z z) (t : Side) : bank z.d.f t ⊆ (wal Φ z.y ∪ z.x.trace) ∪ z.P.trace :=
  (h.banks t).trans (union_subset_union_left _ (flks (Φ := Φ) z.x z.y ▸ subset_iUnion (fun t => (flk Φ z.x z.y t).trace) _))

/-- A boundary point of the chord off the flank and off the open middle lies on the path. -/
theorem Posed.bdry (h : Posed Φ Z z) {q : Sph} (hq : q ∈ closure half) (hn : q ∉ half) (h1 : z.d.f q ∉ wal Φ z.y) (h2 : z.d.f q ∉ z.x.openTrace) :
    z.d.f q ∈ z.P.trace := by
  obtain ⟨φ, V, L, -, -⟩ := h.lane
  rcases bank_boundary h.chart.2 h.cut_closed h.bank_cut hq hn with (k | k) | k
  · exact absurd k h1
  · obtain ⟨r, hr, e⟩ := k
    rcases hr.1.eq_or_lt with r0 | r0
    · subst r0
      refine absurd ?_ h1
      rw [← e, wal_eq z.x, show z.x.run 0 = pt 0 from L.mid.1.1, ← L.chord.1]; exact ⟨0, N11_3Fin.I0, rfl⟩
    · rcases hr.2.eq_or_lt with r1 | r1
      · subst r1
        refine absurd ?_ h1
        rw [← e, wal_eq z.x, show z.x.run 1 = pole from L.mid.1.2.1, ← L.chord.2.1]; exact ⟨1, N11_3Fin.I1, rfl⟩
      · exact absurd ⟨r, ⟨r0, r1⟩, e⟩ h2
  · exact k

end IGBlueprint.Lib.N11_4Ssn
