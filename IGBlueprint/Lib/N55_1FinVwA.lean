import IGBlueprint.Lib.N55_1FinBnd
import IGBlueprint.Lib.N55_1FinChd
import IGBlueprint.Lib.N53_5FinFrt

/-!
# Node 55.1: the visits of a path which runs through lenses

`Lz a c T B X`: the path `X` is at each contact of the walls once, and is in each lens of `T` a critical chord. `bank_wall`, `wall_bank`: the
points of the walls off the contacts are the real points of the lenses. `Lz.view`: the counts of visits of the chords (`Cv`) give those of `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Chd Str Wal Con exch_closure real_mem pole_mem exists_wal i0 i1)
open IGBlueprint.Lib.N29_5Fin (lineArc pk pk_mem pk_injective packed_eq unpack_pk packed_point mem_Ioo_of_Diam lineArc_mid Icc_cases lt)

/-- **A path through lenses.** -/
structure Lz (a c : Passage) (T : Set Lens) (B : Lens → Curve) (X : Curve) : Prop where
  str : Str a c
  inc : ∀ l ∈ T, l.incident a c
  all : ∀ l : Lens, l.incident a c → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  ne : T.Nonempty
  ch : ∀ l ∈ T, Chd (B l)
  pnt : ∀ l ∈ T, ∀ x ∈ closure half, x ≠ pt 0 → x ≠ pole → ∃ z, l.chart x = packed z
  bnd : ∀ l ∈ T, ∀ u, packed u ∈ closure l.room → u ∈ Bd a c
  con : ∀ u ∈ range a.pos ∩ range c.pos, Vs X u = 1
  len : ∀ l ∈ T, ∀ u ∉ range a.pos ∩ range c.pos, packed u ∈ closure l.room →
    Vs X u = {v ∈ Icc (0:ℝ) 1 | l.chart (exchange ((B l).run v)) = packed u}.encard
  oth : ∀ u ∉ range a.pos ∩ range c.pos, (∀ l ∈ T, packed u ∉ closure l.room) → Vs X u = 0

theorem unpack_packed (u : ℂ) : unpack (packed u) = u := unpack_pk u

theorem packed_inj {u v : ℂ} (h : packed u = packed v) : u = v := pk_injective (OnePoint.coe_injective h)

theorem exch_real' {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  rw [← N53_5Fin.exch_real hx, N3_2.exchange_exchange]

/-- A point of a line which is a finite point. -/
theorem on_line {a : Passage} (ha : N29_1.ProperLine a.pos) {z : ℂ} (h : packed z ∈ a.packedLine.trace) : z ∈ range a.pos := by
  obtain ⟨y, hy, e⟩ := packed_point ha h
  have e1 : pk z = lineArc a.pos y := OnePoint.coe_injective e
  have hy' := mem_Ioo_of_Diam hy (e1 ▸ pk_mem z)
  rw [lineArc_mid hy'] at e1
  exact ⟨_, (pk_injective e1).symm⟩

theorem line_on {a : Passage} (ha : N29_1.ProperLine a.pos) {z : ℂ} (h : z ∈ range a.pos) : packed z ∈ a.packedLine.trace := by
  obtain ⟨t, rfl⟩ := h
  rw [N29_5Fin.packed_trace ha]
  exact ⟨_, ⟨Real.sigmoid t, Ioo_subset_Icc_self (N48_4Fin.sig_mem t), rfl⟩, by rw [N48_4Fin.arc_sig]; rfl⟩

namespace Lz

variable {K : ℝ} {a c : Passage} {T : Set Lens} {B : Lens → Curve} {X : Curve} (L : Lz a c T B X) {l : Lens}
include L

/-- **The real points of a lens are on the walls, off the contacts.** -/
theorem bank_wall (hl : l ∈ T) {x : ℝ} (hx : x ≠ 0) :
    ∃ z ∈ Wl a c, z ∉ range a.pos ∩ range c.pos ∧ l.chart (realPt x) = packed z := by
  have hi := L.inc l hl
  have hx0 : realPt x ≠ pt 0 := fun h => hx (by simpa using N9_8.realPt_injective (h.trans (by simp [realPt] : pt 0 = realPt 0)))
  obtain ⟨z, hz⟩ := L.pnt l hl _ (real_mem x) hx0 (N48_4Fin.pole_ne_real x)
  refine ⟨z, ?_, fun hn => ?_, hz⟩
  · obtain ⟨s, hs⟩ := ray_mem hx
    have hb : packed z ∈ bank l.chart s := ⟨_, hs, hz⟩
    cases s with
    | right =>
      rw [← hi.2.2.2.2.1] at hb
      exact .inl (on_line L.str.la (N47_2Fin.between_sub hi.2.2.1 (N14_1.openTrace_subset_trace _ hb)))
    | left =>
      rw [← hi.2.2.2.2.2] at hb
      exact .inr (on_line L.str.lc (N47_2Fin.between_sub hi.2.2.2.1 (N14_1.openTrace_subset_trace _ hb)))
  · obtain ⟨s₀, s₁, t₀, t₁, -, W, -⟩ := exists_wal L.str L.inc L.all L.one
    obtain ⟨y, hy, e⟩ := W.hit z hn
    have h0 : l.chart (realPt x) ∈ closure l.room := hi.1.2.2.2.1.mapsTo (real_mem x)
    have e' : l.chart (realPt x) = pt (lineArc a.pos y) := by rw [hz, e]; rfl
    have inj := hi.1.2.2.2.1.injOn
    rcases W.ends l hl y hy (e' ▸ h0) with rfl | rfl
    · rw [← W.en l hl] at e'
      exact hx0 (inj (real_mem x) (by simpa [realPt] using real_mem 0) e')
    · rw [← W.ex l hl] at e'
      exact N48_4Fin.pole_ne_real x (inj (real_mem x) pole_mem e')

/-- **The points of the walls off the contacts are real points of the lenses.** -/
theorem wall_bank {z : ℂ} (hz : z ∈ Wl a c) (hn : z ∉ range a.pos ∩ range c.pos) : ∃ l ∈ T, ∃ x : ℝ, x ≠ 0 ∧ l.chart (realPt x) = packed z := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal L.str L.inc L.all L.one
  have key : ∀ {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}, Wal a c T f Z u w → z ∈ range f → ∃ l ∈ T, ∃ x : ℝ, x ≠ 0 ∧ l.chart (realPt x) = packed z := by
    rintro f Z u w W ⟨t, rfl⟩
    have ht := N48_4Fin.sig_mem t
    obtain ⟨l, hl, h⟩ := W.gap (Real.sigmoid t) (Ioo_subset_Icc_self ht) fun hZ => by
      obtain ⟨z', h1, h2⟩ := W.con _ hZ ht
      rw [N48_4Fin.arc_sig] at h2
      exact hn (pk_injective h2 ▸ h1)
    obtain ⟨y', h1, h2⟩ := exists_between h.2
    obtain ⟨x, x', hx, e1, -⟩ := W.par l hl _ y' h.1 h1 h2
    refine ⟨l, hl, x, ?_, ?_⟩
    · rcases hx with hx | hx <;> [exact hx.1.ne'; exact hx.2.ne]
    · rw [e1, N48_4Fin.arc_sig]; rfl
  exact hz.elim (key W) (key W')

/-- **The visits in a lens are those of the chord.** -/
theorem visits_lens (hl : l ∈ T) {x : Sph} (hx : x ∈ closure half) {u : ℂ} (e : l.chart (exchange x) = packed u)
    (hn : u ∉ range a.pos ∩ range c.pos) : Vs X u = (B l).visits x := by
  have hC := L.ch l hl
  have hi := (L.inc l hl).1.2.2.2.1
  rw [L.len l hl u hn (e ▸ hi.mapsTo (exch_closure hx))]
  refine congrArg encard (Set.ext fun v => and_congr_right fun hv => ?_)
  rw [← e]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := hi.injOn (exch_closure (hC.sub ⟨v, hv, rfl⟩)) (exch_closure hx) h
  rw [← N3_2.exchange_exchange ((B l).run v), this, N3_2.exchange_exchange]

/-- A point of a wall off the contacts, in the chord. -/
theorem wall_real {z : ℂ} (hz : z ∈ Wl a c) (hn : z ∉ range a.pos ∩ range c.pos) :
    ∃ l ∈ T, ∃ x : ℝ, x ≠ 0 ∧ l.chart (exchange (realPt x)) = packed z ∧ Vs X z = (B l).visits (realPt x) := by
  obtain ⟨l, hl, x, hx, e⟩ := L.wall_bank hz hn
  have e' : l.chart (exchange (realPt (-x⁻¹))) = packed z := by rw [N53_5Fin.exch_real hx, e]
  exact ⟨l, hl, -x⁻¹, neg_ne_zero.2 (inv_ne_zero hx), e', L.visits_lens hl (real_mem _) e' hn⟩

/-- There are countably many lenses. -/
theorem countable : T.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := fun l : Lens => points l.dom) (fun l hl l' hl' hne => ?_)
    (fun l _ => l.dom.isOpen) fun l hl => ?_
  · refine Set.disjoint_left.2 fun w h1 h2 => hne (L.one l hl l' hl' ?_)
    obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
    obtain ⟨z', -, e'⟩ := (L.inc l' hl').2.1
    have h1 : w ∈ points l.dom := h1
    have h2 : w ∈ points l'.dom := h2
    rw [e] at h1 ⊢; rw [e'] at h2 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · obtain ⟨z, hz, e⟩ := (L.inc l hl).2.1
    exact ⟨z, e ▸ mem_connectedComponentIn hz⟩

/-- **The counts of visits.** -/
theorem view (hC : ∀ l ∈ T, Cv K (B l))
    (prj : ∀ (u : ℂ) (F : Finset ℤ), (∀ n ∉ F, Vs X (deck n u) = 0) →
      (X.map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ F, Vs X (deck n u)) : Vw K a c X := by
  have hm : (1 : ℕ∞) ≤ (intrinsicMax K : ℕ∞) := by
    have : 1 ≤ intrinsicMax K := by unfold intrinsicMax; split_ifs <;> norm_num
    exact_mod_cast this
  refine ⟨L.str, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u => ?_, fun u hu => (L.con u hu).le, ?_, ?_, fun h8 => ?_, prj⟩
  · refine L.oth u (fun h => hu (wl_band L.str (.inl h.1))) fun l hl h => hu (L.bnd l hl u h)
  · by_cases hn : u ∈ range a.pos ∩ range c.pos
    · exact (L.con u hn).ge
    · obtain ⟨l, hl, x, -, -, e⟩ := L.wall_real hu hn
      rw [e]
      obtain ⟨v, hv, hr⟩ := (L.ch l hl).real x
      exact one_le_encard_iff_nonempty.2 ⟨v, hv, hr⟩
  · by_cases hn : u ∈ range a.pos ∩ range c.pos
    · rw [L.con u hn]; norm_num
    · obtain ⟨l, hl, x, -, -, e⟩ := L.wall_real hu hn
      rw [e]; exact (hC l hl).two x
  · by_cases hn : u ∈ range a.pos ∩ range c.pos
    · rw [L.con u hn]; exact hm
    by_cases h : ∃ l ∈ T, packed u ∈ closure l.room
    · obtain ⟨l, hl, h⟩ := h
      obtain ⟨y, hy, e⟩ := (L.inc l hl).1.2.2.2.1.surjOn h
      rw [L.visits_lens hl (exch_closure hy) (by rw [N3_2.exchange_exchange, e]) hn]
      exact (hC l hl).all _ (exch_closure hy)
    · push Not at h
      rw [L.oth u hn h]; exact bot_le
  · refine (L.countable.biUnion fun l hl => ((hC l hl).cnt.image fun x : ℝ => unpack (l.chart (exchange (realPt x))))).mono ?_
    rintro u ⟨hu, h2⟩
    by_cases hn : u ∈ range a.pos ∩ range c.pos
    · rw [L.con u hn] at h2; exact absurd h2 (by norm_num)
    · obtain ⟨l, hl, x, -, e, e2⟩ := L.wall_real hu hn
      exact mem_iUnion₂.2 ⟨l, hl, x, by rw [mem_ofPred_eq, ← e2]; exact h2, (congrArg unpack e).trans (unpack_packed u)⟩
  · obtain ⟨l, hl⟩ := L.ne
    obtain ⟨x, hx, h2⟩ := (hC l hl).dbl
    obtain ⟨z, hz, hn, e⟩ := L.bank_wall hl (neg_ne_zero.2 (inv_ne_zero hx))
    rw [← exch_real' hx] at e
    exact ⟨z, hz, by rw [L.visits_lens hl (real_mem x) e hn]; exact h2⟩
  · obtain ⟨l, hl⟩ := L.ne
    obtain ⟨y, hy, h3⟩ := (hC l hl).tri h8
    have hi := L.inc l hl
    obtain ⟨z, hz, e⟩ := hi.1.2.1 (N17_2Raw.mapsTo_exchange_half hy)
    obtain ⟨z₀, -, h1⟩ := hi.2.1
    have h2 : z ∈ N29_1.upSet a.pos ∩ N29_1.downSet c.pos := (h1 ▸ connectedComponentIn_subset _ _ : points l.dom ⊆ _) hz
    have hw : z ∉ Wl a c := by
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact (N29_5Fin.range_notMem_sides L.str.la t).1 h2.1
      · exact (N29_5Fin.range_notMem_sides L.str.lc t).2 h2.2
    exact ⟨z, hw, by rw [L.visits_lens hl (subset_closure hy) e.symm fun h => hw (.inl h.1)]; exact h3⟩

end Lz

end IGBlueprint.Lib.N55_1Fin
