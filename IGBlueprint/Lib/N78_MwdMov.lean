import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N78_TrlFinLft

/-!
# Node 78.1, `LensStep`: a lens between a held and a moving line goes over to a line with the same tail

`Tail m m' σ σ' φ`: from the times `σ`, `σ'` on (in the parameter of `lineArc`) the lines `m`, `m'` are the same, with the change of time `φ`.
`Late m σ N`: the line `m` is in the closure of `N` from the time `σ` on only.
`move_low`, `move_high`: `N` is a component of the gap between `a` and `c`, and `b`, `b'` are two lines between them with the same tail, late in `N`. Then a lens
between `a` and `b` (between `b` and `c`) in `N` is a lens between `a` and `b'` (between `b'` and `c`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet Above)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk Diam Below lineArc_zero lineArc_one lineArc_mid Icc_cases)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap arc_mid mem_closure_packed exists_span between_span)

structure Tail (m m' : ℝ → ℂ) (σ σ' : ℝ) (φ : ℝ → ℝ) : Prop where
  s : σ ∈ Icc (0 : ℝ) 1
  s' : σ' ∈ Icc (0 : ℝ) 1
  mono : StrictMonoOn φ (Icc σ 1)
  maps : MapsTo φ (Icc σ 1) (Icc σ' 1)
  onto : SurjOn φ (Icc σ 1) (Icc σ' 1)
  eq : ∀ u ∈ Icc σ 1, lineArc m u = lineArc m' (φ u)

def Late (m : ℝ → ℂ) (σ : ℝ) (N : Set ℂ) : Prop := ∀ u ∈ Ioo (0 : ℝ) 1, m (lt u) ∈ closure N → σ ≤ u

/-- The same point on two arcs: both times are inner and the points of the lines are the same, or both are the same end. -/
theorem arc_cases {f g : ℝ → ℂ} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : lineArc f u = lineArc g v) :
    (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ∧ f (lt u) = g (lt v)) := by
  have n1 : (-1 : ℂ) ≠ 1 := by norm_num
  have a1 : ∀ w : ℂ, pk w ≠ -1 := fun w e => N29_5Fin.neg_one_notMem_Diam (e ▸ N29_5Fin.pk_mem w)
  have a2 : ∀ w : ℂ, pk w ≠ 1 := fun w e => N29_5Fin.one_notMem_Diam (e ▸ N29_5Fin.pk_mem w)
  rcases Icc_cases hu with rfl | rfl | hu' <;> rcases Icc_cases hv with rfl | rfl | hv'
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [lineArc_zero, lineArc_one] at h; exact (n1 h).elim
  · rw [lineArc_zero, lineArc_mid hv'] at h; exact (a1 _ h.symm).elim
  · rw [lineArc_zero, lineArc_one] at h; exact (n1 h.symm).elim
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [lineArc_one, lineArc_mid hv'] at h; exact (a2 _ h.symm).elim
  · rw [lineArc_zero, lineArc_mid hu'] at h; exact (a1 _ h).elim
  · rw [lineArc_one, lineArc_mid hu'] at h; exact (a2 _ h).elim
  · rw [lineArc_mid hu', lineArc_mid hv'] at h
    exact Or.inr (Or.inr ⟨hu', hv', N29_5Fin.pk_injective h⟩)

theorem arc_deck {f g : ℝ → ℂ} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : lineArc f u = lineArc g v) (k : ℤ) :
    lineArc (deck k ∘ f) u = lineArc (deck k ∘ g) v := by
  rcases arc_cases hu hv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · rw [lineArc_zero, lineArc_zero]
  · rw [lineArc_one, lineArc_one]
  · rw [lineArc_mid h1, lineArc_mid h2, Function.comp_apply, Function.comp_apply, h3]

namespace Tail
variable {m m' : ℝ → ℂ} {σ σ' : ℝ} {φ : ℝ → ℝ} (T : Tail m m' σ σ' φ)
include T

theorem mem {u : ℝ} (hu : u ∈ Icc σ 1) : u ∈ Icc (0 : ℝ) 1 := ⟨T.s.1.trans hu.1, hu.2⟩

theorem mem' {u : ℝ} (hu : u ∈ Icc σ 1) : φ u ∈ Icc (0 : ℝ) 1 := ⟨T.s'.1.trans (T.maps hu).1, (T.maps hu).2⟩

theorem deck (k : ℤ) : Tail (IGBlueprint.deck k ∘ m) (IGBlueprint.deck k ∘ m') σ σ' φ :=
  ⟨T.s, T.s', T.mono, T.maps, T.onto, fun u hu => arc_deck (T.mem hu) (T.mem' hu) (T.eq u hu) k⟩

/-- A point of `m` in `N` is on `m'`. -/
theorem on {N : Set ℂ} (h : Late m σ N) {z : ℂ} (hz : z ∈ closure N) (hm : z ∈ range m) : z ∈ range m' := by
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt x
  have h1 : u ∈ Icc σ 1 := ⟨h u hu hz, hu.2.le⟩
  rcases arc_cases (T.mem h1) (T.mem' h1) (T.eq u h1) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
  · exact absurd e hu.1.ne'
  · exact absurd e hu.2.ne
  · exact ⟨_, e.symm⟩

theorem on' {N : Set ℂ} (h : Late m' σ' N) {z : ℂ} (hz : z ∈ closure N) (hm : z ∈ range m') : z ∈ range m := by
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt x
  obtain ⟨v, h1, rfl⟩ := T.onto ⟨h u hu hz, hu.2.le⟩
  rcases arc_cases (T.mem h1) (T.mem' h1) (T.eq v h1) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩
  · exact absurd e hu.1.ne'
  · exact absurd e hu.2.ne
  · exact ⟨_, e⟩

end Tail

/-! ### The moving wall -/

theorem wall_move {m m' : Passage} {σ σ' : ℝ} {φ : ℝ → ℝ} (T : Tail m.pos m'.pos σ σ' φ) (hm : m.line) (hm' : m'.line) {l : Lens} (hv : l.valid)
    {N : Set ℂ} (hN : points l.dom ⊆ N) (hL : Late m.pos σ N) (hp : m.packedLine.precedes l.entry l.exit) {e : Side}
    (hw : (m.packedLine.between l.entry l.exit).openTrace = bank l.chart e) :
    m'.packedLine.precedes l.entry l.exit ∧ (m'.packedLine.between l.entry l.exit).openTrace = bank l.chart e := by
  obtain ⟨s, t, S⟩ := exists_span hv hm hp
  have h1 : ∀ u ∈ Ioo s t, σ ≤ u := fun u hu => by
    have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨S.s0.1.trans_lt hu.1, hu.2.trans_le S.t1.2⟩
    refine hL u huI (closure_mono hN (mem_closure_packed.1 ?_))
    rw [← arc_mid huI]
    refine N77_5Second.openTrace_closure hv e ?_
    rw [← hw, (between_span hm S).2]
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have h2 : σ ≤ s := by
    by_contra hn
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min (not_le.1 hn) S.lt)
    exact absurd (h1 u ⟨hu, hu'.trans_le (min_le_right _ _)⟩) (not_le.2 (hu'.trans_le (min_le_left _ _)))
  have ms : s ∈ Icc σ 1 := ⟨h2, S.s0.2⟩
  have mt : t ∈ Icc σ 1 := ⟨h2.trans S.lt.le, S.t1.2⟩
  have S' : Span l m' (φ s) (φ t) :=
    ⟨T.mem' ms, T.mem' mt, T.mono ms mt S.lt, S.entry.trans (congrArg pt (T.eq s ms)), S.exit.trans (congrArg pt (T.eq t mt))⟩
  refine ⟨?_, ?_⟩
  · rw [S'.entry, S'.exit]; exact (N29_5Fin.precedes_iff (pl hm') S'.s0 S'.t1).2 S'.lt.le
  · rw [← hw, (between_span hm S).2, (between_span hm' S').2]
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv', rfl⟩
      obtain ⟨u, hu, rfl⟩ := T.onto ⟨(T.maps ms).1.trans hv'.1.le, hv'.2.le.trans (T.maps mt).2⟩
      exact ⟨u, ⟨(T.mono.lt_iff_lt ms hu).1 hv'.1, (T.mono.lt_iff_lt hu mt).1 hv'.2⟩, T.eq u hu⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Icc σ 1 := ⟨h1 u hu, hu.2.le.trans S.t1.2⟩
      exact ⟨φ u, ⟨T.mono ms hu' hu.1, T.mono hu' mt hu.2⟩, (T.eq u hu').symm⟩

/-! ### The component -/

theorem sub_down {g : ℝ → ℂ} {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ range g) {w : ℂ} (hw : w ∈ S) (h : w ∈ downSet g) : S ⊆ downSet g := by
  intro z hz
  show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range g)ᶜ (y * Complex.I)
  filter_upwards [show ∀ᶠ y : ℝ in atBot, w ∈ connectedComponentIn (range g)ᶜ (y * Complex.I) from h] with y hy
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hw hd hz

theorem sub_up {g : ℝ → ℂ} {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ range g) {w : ℂ} (hw : w ∈ S) (h : w ∈ upSet g) : S ⊆ upSet g := by
  intro z hz
  show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range g)ᶜ (y * Complex.I)
  filter_upwards [show ∀ᶠ y : ℝ in atTop, w ∈ connectedComponentIn (range g)ᶜ (y * Complex.I) from h] with y hy
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hw hd hz

theorem off_up {g : ℝ → ℂ} {z : ℂ} (h : z ∈ upSet g) : z ∉ range g := by
  obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range g)ᶜ (y * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ hy

theorem off_down {g : ℝ → ℂ} {z : ℂ} (h : z ∈ downSet g) : z ∉ range g := by
  obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range g)ᶜ (y * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ hy

/-- A connected set in two gaps: the components at one point agree. -/
theorem comp_change {S S' U : Set ℂ} (hU : IsComp S U) (h : U ⊆ S') (h' : ∀ z ∈ U, connectedComponentIn S' z ⊆ S) : IsComp S' U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hzU := mem_connectedComponentIn hz
  refine ⟨z, h hzU, Subset.antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU h
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (h hzU)) (h' z hzU)

/-- Three lines in order. -/
structure Frame (a b c : Passage) : Prop where
  tri : Triple a b c
  lo : Below a.pos b.pos
  hi : Below b.pos c.pos

variable {a b b' c : Passage} {σ σ' : ℝ} {φ : ℝ → ℝ} {N : Set ℂ} {l : Lens}

/-- A wall of a lens has a point off the moving line. -/
theorem wall_point {f m : Passage} (hf : f.line) (hv : l.valid) {e : Side} (hp : f.packedLine.precedes l.entry l.exit)
    (hw : (f.packedLine.between l.entry l.exit).openTrace = bank l.chart e) (hn : ∀ s t : ℝ, s < t → ¬ f.pos '' Icc s t ⊆ range m.pos) :
    ∃ x, f.pos x ∈ closure (points l.dom) ∧ f.pos x ∉ range m.pos := by
  obtain ⟨s, t, S⟩ := exists_span hv hf hp
  obtain ⟨p, q, hp0, hpq, hq1, h1, h2⟩ := N77_5Second.inner_interval S.s0.1 S.lt S.t1.2
  have mp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, hpq.trans hq1⟩
  have mq : q ∈ Ioo (0 : ℝ) 1 := ⟨hp0.trans hpq, hq1⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := not_subset.1 (hn _ _ (N29_5Fin.lt_strictMono mp mq hpq))
  obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt x
  have u1 := (N29_5Fin.lt_strictMono.le_iff_le mp hu).1 hx.1
  have u2 := (N29_5Fin.lt_strictMono.le_iff_le hu mq).1 hx.2
  refine ⟨_, mem_closure_packed.1 ?_, hx'⟩
  rw [← arc_mid hu]
  refine N77_5Second.openTrace_closure hv e ?_
  rw [← hw, (between_span hf S).2]
  exact ⟨_, ⟨u, ⟨h1.trans_le u1, u2.trans_lt h2⟩, rfl⟩, rfl⟩

/-- **A lens below the moving line.** -/
theorem move_low (F' : Frame a b' c) (hb : b.line) (T : Tail b.pos b'.pos σ σ' φ) (hN : IsComp (gap a c) N) (hL : Late b.pos σ N)
    (hL' : Late b'.pos σ' N) (hl : l.incident a b) (hlN : points l.dom ⊆ N) : l.incident a b' := by
  obtain ⟨hv, hc, hw1, hw2, hw3, hw4⟩ := hl
  have hc : IsComp (gap a b) (points l.dom) := hc
  have hsub : points l.dom ⊆ gap a b := by obtain ⟨z, -, e⟩ := hc; rw [e]; exact connectedComponentIn_subset _ _
  have hpre : IsPreconnected (points l.dom) := by obtain ⟨z, -, e⟩ := hc; rw [e]; exact isPreconnected_connectedComponentIn
  have hoff : ∀ z ∈ points l.dom, z ∉ range b'.pos := fun z hz h =>
    off_down (hsub hz).2 (T.on' hL' (subset_closure (hlN hz)) h)
  obtain ⟨x, hx, hx'⟩ := wall_point F'.tri.ha hv hw1 hw3 (m := b') fun s t hst h =>
    F'.tri.nab (N77_5Second.shared_of_arc (pl F'.tri.ha) (pl F'.tri.hb) F'.tri.ha.1 F'.tri.hb.1 hst h)
  have hd : a.pos x ∈ downSet b'.pos := N77_5Second.mem_downSet (pl F'.tri.hb) hx' ((SeedM.sides_closure (pl F'.tri.ha) (pl F'.tri.hb) F'.lo).1 ⟨x, rfl⟩)
  obtain ⟨w, hw, hwl⟩ := mem_closure_iff.1 hx _ (N77_5Second.isOpen_downSet (pl F'.tri.hb)) hd
  have hdown : points l.dom ⊆ downSet b'.pos := sub_down hpre hoff hwl hw
  obtain ⟨p1, p2⟩ := wall_move T hb F'.tri.hb hv hlN hL hw2 hw4
  refine ⟨hv, comp_change hc (fun z hz => ⟨(hsub hz).1, hdown hz⟩) fun z hz => ?_, hw1, p1, hw3, p2⟩
  have hzg : z ∈ gap a b' := ⟨(hsub hz).1, hdown hz⟩
  have hN' : connectedComponentIn (gap a b') z ⊆ N := by
    obtain ⟨z0, -, rfl⟩ := hN
    rw [connectedComponentIn_eq (hlN hz)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzg) fun w hw =>
      ⟨(connectedComponentIn_subset _ _ hw).1, F'.hi.1 (connectedComponentIn_subset _ _ hw).2⟩
  have hoff' : ∀ w ∈ connectedComponentIn (gap a b') z, w ∉ range b.pos := fun w hw h =>
    off_down (connectedComponentIn_subset _ _ hw).2 (T.on hL (subset_closure (hN' hw)) h)
  exact fun w hw => ⟨(connectedComponentIn_subset _ _ hw).1,
    sub_down isPreconnected_connectedComponentIn hoff' (mem_connectedComponentIn hzg) (hsub hz).2 hw⟩

/-- **A lens above the moving line.** -/
theorem move_high (F' : Frame a b' c) (hb : b.line) (T : Tail b.pos b'.pos σ σ' φ) (hN : IsComp (gap a c) N) (hL : Late b.pos σ N)
    (hL' : Late b'.pos σ' N) (hl : l.incident b c) (hlN : points l.dom ⊆ N) : l.incident b' c := by
  obtain ⟨hv, hc, hw1, hw2, hw3, hw4⟩ := hl
  have hc : IsComp (gap b c) (points l.dom) := hc
  have hsub : points l.dom ⊆ gap b c := by obtain ⟨z, -, e⟩ := hc; rw [e]; exact connectedComponentIn_subset _ _
  have hpre : IsPreconnected (points l.dom) := by obtain ⟨z, -, e⟩ := hc; rw [e]; exact isPreconnected_connectedComponentIn
  have hoff : ∀ z ∈ points l.dom, z ∉ range b'.pos := fun z hz h =>
    off_up (hsub hz).1 (T.on' hL' (subset_closure (hlN hz)) h)
  obtain ⟨x, hx, hx'⟩ := wall_point F'.tri.hc hv hw2 hw4 (m := b') fun s t hst h =>
    F'.tri.nbc (N77_5Second.shared_of_arc_rev (pl F'.tri.hb) (pl F'.tri.hc) F'.tri.hb.1 F'.tri.hc.1 hst h)
  have hd : c.pos x ∈ upSet b'.pos := N77_5Second.mem_upSet (pl F'.tri.hb) hx' ((SeedM.sides_closure (pl F'.tri.hb) (pl F'.tri.hc) F'.hi).2 ⟨x, rfl⟩)
  obtain ⟨w, hw, hwl⟩ := mem_closure_iff.1 hx _ (N77_5Second.isOpen_upSet (pl F'.tri.hb)) hd
  have hup : points l.dom ⊆ upSet b'.pos := sub_up hpre hoff hwl hw
  obtain ⟨p1, p2⟩ := wall_move T hb F'.tri.hb hv hlN hL hw1 hw3
  refine ⟨hv, comp_change hc (fun z hz => ⟨hup hz, (hsub hz).2⟩) fun z hz => ?_, p1, hw2, p2, hw4⟩
  have hzg : z ∈ gap b' c := ⟨hup hz, (hsub hz).2⟩
  have hN' : connectedComponentIn (gap b' c) z ⊆ N := by
    obtain ⟨z0, -, rfl⟩ := hN
    rw [connectedComponentIn_eq (hlN hz)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzg) fun w hw =>
      ⟨F'.lo.2 (connectedComponentIn_subset _ _ hw).1, (connectedComponentIn_subset _ _ hw).2⟩
  have hoff' : ∀ w ∈ connectedComponentIn (gap b' c) z, w ∉ range b.pos := fun w hw h =>
    off_up (connectedComponentIn_subset _ _ hw).1 (T.on hL (subset_closure (hN' hw)) h)
  exact fun w hw => ⟨sub_up isPreconnected_connectedComponentIn hoff' (mem_connectedComponentIn hzg) (hsub hz).1 hw,
    (connectedComponentIn_subset _ _ hw).2⟩

end IGBlueprint.Lib.N78_Mwd
