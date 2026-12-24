import IGBlueprint.Lib.N78_SlnFinGeo

/-!
# Node 78.1, `OuterSuffix`: the enclosed lenses come first

`Fc S m`: the point `planeList m` is the first one of the list in a bounded face of `S`. `Fam`: the lenses of `A`, one for each component of the gap,
with the index of their first point. `Fam.order`: on `b` an enclosed lens is before a lens which is not enclosed.
`Fam.exists_sigma`: the time `σ` on `b` which separates them, with the times just before it in faces and the times after it outside.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner)

local notation "I" => unitInterval

/-- The first point of the list in a bounded face of `S`. -/
def Fc (S : Curve) (m : ℕ) : Prop :=
  pt (planeList m) ∈ S.traceᶜ ∧ pt (planeList m) ∉ connectedComponentIn S.traceᶜ pole ∧
    ∀ i < m, pt (planeList i) ∉ connectedComponentIn S.traceᶜ (pt (planeList m))

structure Fam (a b : Passage) (K : Set ℕ) (L : ℕ → Lens) : Prop where
  inc : ∀ m ∈ K, (L m).incident a (a.translate 1)
  mem : ∀ m ∈ K, planeList m ∈ (L m).physical
  min : ∀ m ∈ K, ∀ i < m, planeList i ∉ (L m).physical
  all : ∀ y ∈ gap a (a.translate 1), ∃ m ∈ K, points (L m).dom = connectedComponentIn (gap a (a.translate 1)) y

namespace Fam

variable {A S : Curve} {a b : Passage} {τ : ℝ} {K : Set ℕ} {L : ℕ → Lens} (F : Fam a b K L) (h : Cfg A a b S τ)
include F h

theorem cross {m : ℕ} (hm : m ∈ K) : (L m).crosses b.packedLine := h.part.2.2.2.2.2.1 _ (F.inc m hm)

theorem span {m : ℕ} (hm : m ∈ K) : ∃ s t, Span (L m) b s t :=
  N77_5Second.exists_span (F.inc m hm).1 h.tri.hb (F.cross h hm).1

theorem off_S {m : ℕ} (hm : m ∈ K) : phys (L m) ⊆ S.traceᶜ := fun _ hy hS =>
  disjoint_left.1 (h.phys_off (F.inc m hm)) hy (h.S_sub hS)

theorem enclosed {m : ℕ} (hm : m ∈ K) : phys (L m) ⊆ connectedComponentIn S.traceᶜ (pt (planeList m)) :=
  (h.phys_conn (F.inc m hm)).isPreconnected.subset_connectedComponentIn ⟨_, F.mem m hm, rfl⟩ (F.off_S h hm)

theorem face_disj {m : ℕ} (hm : m ∈ K) (hf : Fc S m) : Disjoint (phys (L m)) (closedExterior S) :=
  (h.face_off hf.2.1).1.mono_left (F.enclosed h hm)

/-- A lens which is not a face lies in the exterior. -/
theorem outer {m : ℕ} (hm : m ∈ K) (hf : ¬ Fc S m) : phys (L m) ⊆ connectedComponentIn S.traceᶜ pole := by
  have hz : pt (planeList m) ∈ S.traceᶜ := F.off_S h hm ⟨_, F.mem m hm, rfl⟩
  have key : pt (planeList m) ∈ connectedComponentIn S.traceᶜ pole := by
    by_contra hn
    refine hf ⟨hz, hn, fun i hi hi' => F.min m hm i hi ?_⟩
    have := h.sub_phys (F.inc m hm) isPreconnected_connectedComponentIn (h.face_off hn).2
      ⟨_, mem_connectedComponentIn hz, _, F.mem m hm, rfl⟩ hi'
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  rw [connectedComponentIn_eq key]
  exact F.enclosed h hm

/-- A lens with drawn walls is a face. -/
theorem drawn {m : ℕ} (hm : m ∈ K) {α β γ δ : ℝ} (hA : Span (L m) a α β) (hC : Span (L m) (a.translate 1) γ δ)
    (h1 : β ≤ τ) (h2 : δ ≤ τ) : Fc S m := by
  have hl := F.inc m hm
  have hz : pt (planeList m) ∈ phys (L m) := ⟨_, F.mem m hm, rfl⟩
  have hfr := h.frontier_sub hl hA hC h1 h2
  have key : ∀ D : Set Sph, IsPreconnected D → D ⊆ S.traceᶜ → (D ∩ phys (L m)).Nonempty → D ⊆ phys (L m) := by
    intro D hD hS hne
    refine (hD.subset_left_of_subset_union (phys_open _) (isClosed_closure (s := phys (L m))).isOpen_compl ?_ (fun y hy => ?_) hne)
    · exact disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)
    · by_cases hy' : y ∈ closure (phys (L m))
      · exact Or.inl ((hfr hy').resolve_right (hS hy))
      · exact Or.inr hy'
  refine ⟨F.off_S h hm hz, fun hn => ?_, fun i hi hi' => ?_⟩
  · exact pole_phys _ (key _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨_, hn, hz⟩
      (mem_connectedComponentIn h.npole))
  · obtain ⟨w, hw, e⟩ := key _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨_, mem_connectedComponentIn (F.off_S h hm hz), hz⟩ hi'
    exact F.min m hm i hi (OnePoint.coe_injective e ▸ hw)

theorem order {m j : ℕ} (hm : m ∈ K) (hj : j ∈ K) (hf : Fc S m) (hn : ¬ Fc S j) {s t s' t' : ℝ}
    (Sm : Span (L m) b s t) (Sj : Span (L j) b s' t') : t ≤ s' := by
  have hlm := F.inc m hm
  have hlj := F.inc j hj
  obtain ⟨α, β, Am⟩ := N77_5Second.exists_span hlm.1 h.tri.ha hlm.2.2.1
  obtain ⟨α', β', Aj⟩ := N77_5Second.exists_span hlj.1 h.tri.ha hlj.2.2.1
  obtain ⟨γ, δ, Cm⟩ := N77_5Second.exists_span hlm.1 h.tri.hc hlm.2.2.2.1
  obtain ⟨γ', δ', Cj⟩ := N77_5Second.exists_span hlj.1 h.tri.hc hlj.2.2.2.1
  have hne : points (L m).dom ≠ points (L j).dom := by
    intro e
    have e' : (L m).physical = (L j).physical := by rw [Lens.physical, Lens.physical, e]
    have : m = j := by
      rcases lt_trichotomy m j with c | c | c
      · exact (F.min j hj m c (e' ▸ F.mem m hm)).elim
      · exact c
      · exact (F.min m hm j c (e' ▸ F.mem j hj)).elim
    exact hn (this ▸ hf)
  have wa : ∀ {l : Lens}, l.incident a (a.translate 1) →
      (a.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  have wc : ∀ {l : Lens}, l.incident a (a.translate 1) →
      ((a.translate 1).packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.2]; exact N77_5Second.openTrace_closure hl.1 _
  rcases N77_5Second.wall_disjoint h.tri h.ab hlm hlj hne a (Or.inl rfl) Am Aj (wa hlm) (wa hlj)
    (F.cross h hm) (F.cross h hj) with h1 | h1
  · exact (N77_5Second.precedes_span h.tri.hb Sm Sj).1
      (h.part.2.2.2.2.2.2 _ _ hlm hlj ((N77_5Second.precedes_span h.tri.ha Am Aj).2 h1)).2
  · have h2 := (N77_5Second.precedes_span h.tri.hc Cj Cm).1
      (h.part.2.2.2.2.2.2 _ _ hlj hlm ((N77_5Second.precedes_span h.tri.ha Aj Am).2 h1)).1
    exact (hn (F.drawn h hj Aj Cj
      (h1.trans (Am.lt.le.trans (h.wall_le hlm hf.2.1 (F.enclosed h hm) a (Or.inl rfl) Am (wa hlm))))
      (h2.trans (Cm.lt.le.trans (h.wall_le hlm hf.2.1 (F.enclosed h hm) _ (Or.inr rfl) Cm (wc hlm)))))).elim

/-- A time of `b` in the gap is inside the span of its lens. -/
theorem find {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hg : b.pos (lt x) ∈ gap a (a.translate 1)) :
    ∃ m ∈ K, ex b x ∈ phys (L m) ∧ ∀ s t, Span (L m) b s t → x ∈ Ioo s t := by
  obtain ⟨m, hm, e⟩ := F.all _ hg
  have hroom : pt (lineArc b.pos x) ∈ (L m).room := by
    rw [N77_5Second.arc_mid hx]
    refine mem_image_of_mem _ ?_
    rw [e]; exact mem_connectedComponentIn hg
  refine ⟨m, hm, ?_, fun s t hs => ?_⟩
  · rw [phys_eq]; exact ⟨_, hroom, rfl⟩
  have ho : IsOpen (L m).room := N77_5Second.packed_openEmbedding.isOpenMap _ (L m).dom.isOpen
  have hc : ContinuousWithinAt (fun w => pt (lineArc b.pos w)) (Icc 0 1) x :=
    (N77_2Fin.arc_cont (pl h.tri.hb)) x (Ioo_subset_Icc_self hx)
  have h3 : ∀ᶠ w in 𝓝 x, w ∈ Icc s t := by
    have h4 := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
    filter_upwards [h4 (ho.mem_nhds hroom), Icc_mem_nhds hx.1 hx.2] with w hw hwI
    exact N77_5Second.mem_span h.tri.hb hs (F.cross h hm) hwI (subset_closure hw)
  have h5 : x ∈ interior (Icc s t) := mem_interior_iff_mem_nhds.2 h3
  rwa [interior_Icc] at h5

/-- Such times are dense. -/
theorem dense {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ x ∈ Ioo u v, x ∈ Ioo (0 : ℝ) 1 ∧
    ∃ m ∈ K, ex b x ∈ phys (L m) ∧ ∀ s t, Span (L m) b s t → x ∈ Ioo s t := by
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := N77_5Second.inner_interval hu huv hv
  obtain ⟨x, hx, hg⟩ := N77_5Second.exists_param h.tri hp hpq hq
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_le hx.1, hx.2.trans_lt hq⟩
  exact ⟨x, ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩, hxI, F.find h hxI hg⟩

theorem exists_sigma : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
    (∀ m ∈ K, Fc S m → ∀ s t, Span (L m) b s t → t ≤ σ) ∧
    (∀ m ∈ K, ¬ Fc S m → ∀ s t, Span (L m) b s t → σ ≤ s) ∧
    ∀ ε < σ, ε < 0 ∨ ∃ m ∈ K, Fc S m ∧ ∃ s t, Span (L m) b s t ∧ ε < t := by
  set T : Set ℝ := insert 0 {t | ∃ m ∈ K, Fc S m ∧ ∃ s, Span (L m) b s t} with hT
  have hb : BddAbove T := ⟨1, by
    rintro t (rfl | ⟨m, -, -, s, hs⟩)
    · exact zero_le_one
    · exact hs.t1.2⟩
  have h0 : 0 ≤ sSup T := le_csSup hb (mem_insert _ _)
  have hout : ∀ m ∈ K, ¬ Fc S m → ∀ s t, Span (L m) b s t → sSup T ≤ s := by
    intro m hm hn s t hs
    refine csSup_le ⟨0, mem_insert _ _⟩ ?_
    rintro u (rfl | ⟨j, hj, hf, v, hv⟩)
    · exact hs.s0.1
    · exact F.order h hj hm hf hn hv hs
  refine ⟨sSup T, h0, ?_, fun m hm hf s t hs => le_csSup hb (Or.inr ⟨m, hm, hf, s, hs⟩), hout, fun ε hε => ?_⟩
  · have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
    have ho : IsOpen (connectedComponentIn S.traceᶜ pole) := hSc.isOpen_compl.connectedComponentIn
    have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    have hc : ContinuousWithinAt (ex b) I 1 := N77_2Fin.exp_arc_cont (pl h.tri.hb) 1 h1
    have hN : ∀ᶠ x in 𝓝[I] (1 : ℝ), ex b x ∈ connectedComponentIn S.traceᶜ pole :=
      hc (ho.mem_nhds (by rw [ex_one]; exact mem_connectedComponentIn h.npole))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hN
    obtain ⟨x, hx, hxI, m, hm, hxm, hsp⟩ := F.dense h (u := max 0 (1 - δ)) (v := 1) (le_max_left _ _)
      (max_lt one_pos (by linarith)) le_rfl
    have hxC := hδ' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (1 - δ), hx.1, hx.2], Ioo_subset_Icc_self hxI⟩
    have hn : ¬ Fc S m := fun hf => disjoint_left.1 (F.face_disj h hm hf) hxm (subset_closure hxC)
    obtain ⟨s, t, hs⟩ := F.span h hm
    exact (hout m hm hn s t hs).trans_lt ((hsp s t hs).1.trans hxI.2)
  · obtain ⟨t, ht, h1⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ hε
    rcases ht with rfl | ⟨m, hm, hf, s, hs⟩
    · exact Or.inl h1
    · exact Or.inr ⟨m, hm, hf, s, t, hs, h1⟩

end Fam

end IGBlueprint.Lib.N78_SlnFin
