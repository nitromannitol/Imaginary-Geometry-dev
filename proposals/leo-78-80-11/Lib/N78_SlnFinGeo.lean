import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5FinFstLenLft
import IGBlueprint.Lib.N77_2FinPas
import IGBlueprint.Lib.N53_2FinExp

/-!
# Node 78.1, `OuterSuffix`: the lenses of the first path and the faces of its stub

`Cfg A a b S τ`: `S` is the part of `A` below the line `a` up to the time `τ`.
`phys l`: the lens in the sphere. It is open, connected and off `A` (`phys_*`). If both walls of `l` are drawn by the time `τ`, then the
frontier of `phys l` is in `S` (`frontier_sub`). If `phys l` lies in a bounded face of `S`, both walls are drawn by the time `τ` (`wall_le`).
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine Above)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner)
open IGBlueprint.Lib.N53_2Fin (Pts exp_cont)

local notation "I" => unitInterval

/-- The lens in the sphere. -/
def phys (l : Lens) : Set Sph := pt '' l.physical

structure Cfg (A : Curve) (a b : Passage) (S : Curve) (τ : ℝ) : Prop where
  tri : Triple a b (a.translate 1)
  ab : Above a.pos (a.translate 1).pos
  part : logPartition a b (a.translate 1)
  cuts : N77_2Fin.Cuts a.pos
  tr : A.trace = ex a '' I
  τI : τ ∈ I
  st : S.trace = ex a '' Icc 0 τ
  ext : A.trace ⊆ S.trace ∪ closedExterior S
  npole : pole ∉ S.trace

theorem arc_Pts (a : Passage) {x : ℝ} (hx : x ∈ I) : pt (lineArc a.pos x) ∈ Pts := by
  rcases N29_5Fin.Icc_cases hx with rfl | rfl | h
  · rw [N29_5Fin.lineArc_zero]; exact Or.inl rfl
  · rw [N29_5Fin.lineArc_one]; exact Or.inr (Or.inl rfl)
  · rw [N29_5Fin.lineArc_mid h]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem ex_translate (a : Passage) {x : ℝ} (hx : x ∈ I) : ex (a.translate 1) x = ex a x := by
  rcases N29_5Fin.Icc_cases hx with rfl | rfl | h
  · rw [ex_zero, ex_zero]
  · rw [ex_one, ex_one]
  · rw [ex_mid h, ex_mid h]
    congr 1
    show Complex.exp (deck 1 (a.pos (lt x))) = _
    rw [deck, Complex.exp_add]
    have : Complex.exp (fullTurn * (1 : ℤ) * Complex.I) = 1 := by
      rw [show (fullTurn * (1 : ℤ) * Complex.I : ℂ) = 2 * Real.pi * Complex.I by simp [fullTurn]]
      exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]

theorem phys_eq (l : Lens) : phys l = expPacked '' l.room := by
  rw [phys, Lens.physical, Lens.room, image_image, image_image]
  exact image_congr fun z _ => (N34_3.expPacked_packed_gap z).symm

theorem phys_open (l : Lens) : IsOpen (phys l) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen)

theorem pole_phys (l : Lens) : pole ∉ phys l := by
  rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

theorem room_Pts (l : Lens) : l.room ⊆ Pts := by
  rintro _ ⟨z, -, rfl⟩; exact Or.inr (Or.inr ⟨z, rfl⟩)

/-- Points of the closed room: the room, the two walls, the two vertices. -/
theorem closure_room {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c) {α β γ δ : ℝ}
    (A : Span l a α β) (C : Span l c γ δ) {y : Sph} (hy : y ∈ closure l.room) :
    y ∈ l.room ∨ (∃ x ∈ Icc α β, y = pt (lineArc a.pos x)) ∨ ∃ x ∈ Icc γ δ, y = pt (lineArc c.pos x) := by
  rw [← N77_5Second.room_closed l hl.1] at hy
  obtain ⟨h, hh, rfl⟩ := hy
  by_cases hn : h ∈ half
  · exact Or.inl (hl.1.2.1 hn)
  right
  have wall : ∀ (s : Side) (e' : Passage) (u v : ℝ), e'.line → Span l e' u v →
      (e'.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
      ∀ x : ℝ, 0 < s.sign * x → ∃ z ∈ Icc u v, l.chart (realPt x) = pt (lineArc e'.pos z) := by
    intro s e' u v he' S hw x hx
    have h1 : l.chart (realPt x) ∈ bank l.chart s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← hw, (N77_5Second.between_span he' S).2] at h1
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1
    exact ⟨z, Ioo_subset_Icc_self hz, e.symm⟩
  rcases N77_5Second.closure_half_sub hh hn with rfl | ⟨x, rfl⟩
  · exact Or.inl ⟨β, right_mem_Icc.2 A.lt.le, A.exit⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine Or.inr (wall .left c γ δ hc C hl.2.2.2.2.2 x ?_)
      rw [show Side.left.sign = -1 from rfl]; linarith
    · exact Or.inl ⟨α, left_mem_Icc.2 A.lt.le, by rw [← A.entry]; simp [Lens.entry, realPt]⟩
    · refine Or.inl (wall .right a α β ha A hl.2.2.2.2.1 x ?_)
      rw [show Side.right.sign = 1 from rfl]; linarith

theorem closure_room_Pts {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c) :
    closure l.room ⊆ Pts := by
  obtain ⟨α, β, A⟩ := N77_5Second.exists_span hl.1 ha hl.2.2.1
  obtain ⟨γ, δ, C⟩ := N77_5Second.exists_span hl.1 hc hl.2.2.2.1
  intro y hy
  rcases closure_room ha hc hl A C hy with h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact room_Pts l h
  · exact arc_Pts a ⟨A.s0.1.trans hx.1, hx.2.trans A.t1.2⟩
  · exact arc_Pts c ⟨C.s0.1.trans hx.1, hx.2.trans C.t1.2⟩

theorem closure_phys {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c) :
    closure (phys l) = expPacked '' closure l.room := by
  have hP := closure_room_Pts ha hc hl
  have hK : IsCompact (closure l.room) := isClosed_closure.isCompact
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ?_ (hK.image_of_continuousOn (exp_cont.mono hP)).isClosed
    rw [phys_eq]; exact image_mono subset_closure
  · rw [phys_eq]
    rintro _ ⟨y, hy, rfl⟩
    exact ((exp_cont y (hP hy)).mono (room_Pts l)).mem_closure_image hy

namespace Cfg

variable {A S : Curve} {a b : Passage} {τ : ℝ} (h : Cfg A a b S τ)
include h

theorem comp {l : Lens} (hl : l.incident a (a.translate 1)) : IsComp a.slitRegion l.physical :=
  (h.part.2.2.2.2.1 _ hl.2.1).1

theorem phys_conn {l : Lens} (hl : l.incident a (a.translate 1)) : IsConnected (phys l) := by
  obtain ⟨z, hz, e⟩ := h.comp hl
  rw [phys, e]
  exact (isConnected_connectedComponentIn_iff.2 hz).image _ OnePoint.continuous_coe.continuousOn

theorem mem_slit {z : ℂ} : z ∈ a.slitRegion ↔ pt z ∉ A.trace := by
  rw [h.tr]
  constructor
  · rintro hz ⟨x, hx, e⟩
    rcases N29_5Fin.Icc_cases hx with rfl | rfl | hx
    · rw [ex_zero] at e
      exact hz (Or.inl (OnePoint.coe_injective e).symm)
    · rw [ex_one] at e
      exact OnePoint.infty_ne_coe _ e
    · rw [ex_mid hx] at e
      exact hz (Or.inr ⟨_, ⟨_, rfl⟩, OnePoint.coe_injective e⟩)
  · rintro hz (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact hz ⟨0, ⟨le_rfl, zero_le_one⟩, ex_zero a⟩
    · obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt x
      exact hz ⟨t, Ioo_subset_Icc_self ht, ex_mid ht⟩

theorem pole_A : pole ∈ A.trace := by
  rw [h.tr]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, ex_one a⟩

theorem S_sub : S.trace ⊆ A.trace := by
  rw [h.tr, h.st]; exact image_mono (Icc_subset_Icc le_rfl h.τI.2)

theorem phys_off {l : Lens} (hl : l.incident a (a.translate 1)) : Disjoint (phys l) A.trace := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, -, e⟩ := h.comp hl
  exact h.mem_slit.1 (connectedComponentIn_subset _ w (e ▸ hz))

/-- A connected set off `A` which meets the lens lies in it. -/
theorem sub_phys {l : Lens} (hl : l.incident a (a.translate 1)) {D : Set Sph} (hD : IsPreconnected D)
    (hA : Disjoint D A.trace) (hm : (D ∩ phys l).Nonempty) : D ⊆ phys l := by
  have hr : D ⊆ range pt := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact (disjoint_left.1 hA hy h.pole_A).elim
    | coe z => exact ⟨z, rfl⟩
  have hpre : IsPreconnected (pt ⁻¹' D) :=
    hD.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hr
  obtain ⟨w, -, e⟩ := h.comp hl
  obtain ⟨_, hy, z, hz, rfl⟩ := hm
  have hsub : pt ⁻¹' D ⊆ a.slitRegion := fun z hz => h.mem_slit.2 (disjoint_left.1 hA hz)
  have hz' := hz
  rw [e] at hz'
  intro y hy'
  obtain ⟨v, rfl⟩ := hr hy'
  refine ⟨v, ?_, rfl⟩
  rw [e, connectedComponentIn_eq hz']
  exact hpre.subset_connectedComponentIn hy hsub hy'

/-- Both walls are drawn: the frontier of the lens is in the stub. -/
theorem frontier_sub {l : Lens} (hl : l.incident a (a.translate 1)) {α β γ δ : ℝ} (hA : Span l a α β)
    (hC : Span l (a.translate 1) γ δ) (h1 : β ≤ τ) (h2 : δ ≤ τ) : closure (phys l) ⊆ phys l ∪ S.trace := by
  rw [closure_phys h.tri.ha h.tri.hc hl, h.st]
  rintro _ ⟨y, hy, rfl⟩
  rcases closure_room h.tri.ha h.tri.hc hl hA hC hy with h' | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · left; rw [phys_eq]; exact ⟨y, h', rfl⟩
  · right; exact ⟨x, ⟨hA.s0.1.trans hx.1, hx.2.trans h1⟩, rfl⟩
  · right
    have hx' : x ∈ Icc 0 τ := ⟨hC.s0.1.trans hx.1, hx.2.trans h2⟩
    exact ⟨x, hx', (ex_translate a ⟨hx'.1, hx'.2.trans h.τI.2⟩).symm⟩

/-- A face of the stub: a component which is not the exterior one. It has no point of the closed exterior and none of `A`. -/
theorem face_off {z : Sph} (hz : z ∉ connectedComponentIn S.traceᶜ pole) :
    Disjoint (connectedComponentIn S.traceᶜ z) (closedExterior S) ∧ Disjoint (connectedComponentIn S.traceᶜ z) A.trace := by
  have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
  have ho : IsOpen (connectedComponentIn S.traceᶜ z) := hSc.isOpen_compl.connectedComponentIn
  have h1 : Disjoint (connectedComponentIn S.traceᶜ z) (closedExterior S) := by
    refine Disjoint.closure_right ?_ ho
    rw [disjoint_left]
    intro w hw hw'
    refine hz ?_
    have hzS : z ∈ S.traceᶜ := by
      by_contra hn
      rw [connectedComponentIn_eq_empty hn] at hw
      exact hw
    rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzS
  refine ⟨h1, disjoint_left.2 fun w hw hwA => ?_⟩
  rcases h.ext hwA with h2 | h2
  · exact connectedComponentIn_subset _ _ hw h2
  · exact disjoint_left.1 h1 hw h2

/-- One time inside a wall at which the line `a` is off its translates. -/
theorem single {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ x ∈ Ioo s t, x ∈ Ioo (0 : ℝ) 1 ∧ ∀ y ∈ I, ex a y = ex a x → y = x := by
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := N77_5Second.inner_interval hs hst ht
  have hpI : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, hpq.trans hq⟩
  have hqI : q ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans hpq, hq⟩
  obtain ⟨u, hu, hn⟩ := h.cuts.thin _ _ (N29_5Fin.lt_strictMono hpI hqI hpq)
  obtain ⟨x, hx, rfl⟩ := N29_5Fin.exists_lt u
  have hx1 := (N29_5Fin.lt_strictMono.lt_iff_lt hpI hx).1 hu.1
  have hx2 := (N29_5Fin.lt_strictMono.lt_iff_lt hx hqI).1 hu.2
  refine ⟨x, ⟨h1.trans hx1, hx2.trans h2⟩, hx, fun y hy e => ?_⟩
  rw [ex_mid hx] at e
  obtain ⟨hy', e⟩ := inner hy (Complex.exp_ne_zero _) e
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
  have e2 : a.pos (lt x) = deck n (a.pos (lt y)) := by
    rw [hn', deck]; congr 1; simp only [fullTurn]; push_cast; ring
  by_cases h0 : n = 0
  · subst h0
    have e3 : a.pos (lt x) = a.pos (lt y) := by rw [e2]; simp [deck]
    exact (N29_5Fin.lt_strictMono.injOn hx hy' ((pl h.tri.ha).inj e3)).symm
  · exact (hn n h0 ⟨_, e2.symm⟩).elim

/-- The lens lies in a bounded face of the stub: its walls are drawn by the time `τ`. -/
theorem wall_le {l : Lens} (hl : l.incident a (a.translate 1)) {z : Sph}
    (hz : z ∉ connectedComponentIn S.traceᶜ pole) (hsub : phys l ⊆ connectedComponentIn S.traceᶜ z) (e : Passage)
    (he : e = a ∨ e = a.translate 1) {s t : ℝ} (hs : Span l e s t)
    (ho : (e.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room) : t ≤ τ := by
  refine le_of_forall_lt fun r hr => ?_
  have hel : e.line := by rcases he with rfl | rfl; exacts [h.tri.ha, h.tri.hc]
  obtain ⟨x, hx, hx', hu⟩ := h.single (s := max s r) (le_max_of_le_left hs.s0.1) (max_lt hs.lt hr) hs.t1.2
  have hxI := Ioo_subset_Icc_self hx'
  have hex : ex e x = ex a x := by
    rcases he with rfl | rfl
    · rfl
    · exact ex_translate a hxI
  have hcl : ex a x ∈ closure (phys l) := by
    rw [closure_phys h.tri.ha h.tri.hc hl, ← hex]
    refine ⟨_, ho ?_, rfl⟩
    rw [(N77_5Second.between_span hel hs).2]
    exact ⟨_, ⟨x, ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, rfl⟩, rfl⟩
  have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
  have hxS : ex a x ∈ S.trace := by
    by_contra hn
    have ho : IsOpen (connectedComponentIn S.traceᶜ (ex a x)) := hSc.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw, hwl⟩ := mem_closure_iff.1 hcl _ ho (mem_connectedComponentIn hn)
    have h1 := connectedComponentIn_eq (hsub hwl)
    have h2 : ex a x ∈ connectedComponentIn S.traceᶜ z := by
      rw [h1, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn hn
    exact disjoint_left.1 (h.face_off hz).2 h2 (h.tr ▸ ⟨x, hxI, rfl⟩)
  rw [h.st] at hxS
  obtain ⟨y, hy, e1⟩ := hxS
  rw [hu y ⟨hy.1, hy.2.trans h.τI.2⟩ e1] at hy
  exact ((le_max_right _ _).trans_lt hx.1).trans_le hy.2

end Cfg

end IGBlueprint.Lib.N78_SlnFin
