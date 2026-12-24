import IGBlueprint.Lib.N78_SlnFinGeo
import IGBlueprint.Lib.N77_2FinCor

/-!
# Node 78.1, `PastStep`: the lenses before a given lens

`a` is the lift of the held path `F`, `b` the lift of the moving path `M` between `a` and `a + 1`. `before`: a point of `b` in the gap which comes before
the lens `m` lies in a lens whose walls are before those of `m`. `contact`: a point of `b` on `a` or `a + 1` before `m` is before `m` there too.
`phys_moving`: in a lens before `m` the path `M` has only times before `m`. `sub_phys`, `phys_off`, `phys_conn` are those of `N78_SlnFinGeo` without a stub.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine Above)
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap triple_of)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex ex_mid ex_zero ex_one inner exists_clk)
open IGBlueprint.Lib.N78_SlnFin (phys ex_translate closure_phys closure_room)

local notation "I" => unitInterval

theorem clk_trace {X : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (hc : Clk X b φ ψ) : X.trace = ex b '' I := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ψ t, hc.mψ ht, by rw [← hc.run _ (hc.mψ ht), hc.φψ t ht]⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨φ t, hc.mφ ht, hc.run t ht⟩

theorem lifts_trace {X : Curve} {b : Passage} (h : b.lifts X) : X.trace = ex b '' I := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk h
  exact clk_trace hc

/-- A path which is in `U` before the time `θ` and off `U` from then on: a point in `U` has its whole past in `U`. -/
theorem past_in {X : Curve} {b : Passage} (h : b.lifts X) {U : Set Sph} {θ : ℝ} (hin : ∀ t ∈ Ico 0 θ, X.run t ∈ U)
    (hoff : ∀ t ∈ Icc θ 1, X.run t ∉ U) {x : ℝ} (hx : x ∈ I) (hU : ex b x ∈ U) : ex b '' Icc 0 x ⊆ U := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk h
  have h1 : φ x < θ := not_le.1 fun hle => hoff _ ⟨hle, (hc.mφ hx).2⟩ (by rw [hc.run x hx]; exact hU)
  rintro _ ⟨y, hy, rfl⟩
  have hyI : y ∈ I := ⟨hy.1, hy.2.trans hx.2⟩
  rw [← hc.run y hyI]
  exact hin _ ⟨(hc.mφ hyI).1, ((hc.mono.monotoneOn hyI hx hy.2).trans_lt h1)⟩

variable {F M : Curve} {a b : Passage} (h : orderedLifts a b (F, M))
include h

theorem mem_slit {z : ℂ} : z ∈ a.slitRegion ↔ pt z ∉ F.trace := by
  rw [lifts_trace h.1]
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

theorem comp {l : Lens} (hl : l.incident a (a.translate 1)) : IsComp a.slitRegion l.physical :=
  ((triple_of h).2.2.2.2.2.2.1 _ hl.2.1).1

theorem phys_conn {l : Lens} (hl : l.incident a (a.translate 1)) : IsConnected (phys l) := by
  obtain ⟨z, hz, e⟩ := comp h hl
  rw [phys, e]
  exact (isConnected_connectedComponentIn_iff.2 hz).image _ OnePoint.continuous_coe.continuousOn

theorem phys_off {l : Lens} (hl : l.incident a (a.translate 1)) : Disjoint (phys l) F.trace := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, -, e⟩ := comp h hl
  exact (mem_slit h).1 (connectedComponentIn_subset _ w (e ▸ hz))

/-- A connected set off `F` which meets the lens lies in it. -/
theorem sub_phys {l : Lens} (hl : l.incident a (a.translate 1)) {D : Set Sph} (hD : IsPreconnected D)
    (hA : Disjoint D F.trace) (hm : (D ∩ phys l).Nonempty) : D ⊆ phys l := by
  have hr : D ⊆ range pt := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact (disjoint_left.1 hA hy (by rw [lifts_trace h.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, ex_one a⟩)).elim
    | coe z => exact ⟨z, rfl⟩
  have hpre : IsPreconnected (pt ⁻¹' D) :=
    hD.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hr
  obtain ⟨w, -, e⟩ := comp h hl
  obtain ⟨_, hy, z, hz, rfl⟩ := hm
  have hsub : pt ⁻¹' D ⊆ a.slitRegion := fun z hz => (mem_slit h).2 (disjoint_left.1 hA hz)
  have hz' := hz
  rw [e] at hz'
  intro y hy'
  obtain ⟨v, rfl⟩ := hr hy'
  refine ⟨v, ?_, rfl⟩
  rw [e, connectedComponentIn_eq hz']
  exact hpre.subset_connectedComponentIn hy hsub hy'

/-- The closure of a lens: the lens and its two walls. -/
theorem closure_sub {l : Lens} (hl : l.incident a (a.translate 1)) {s t s' t' : ℝ} (hA : Span l a s t)
    (hC : Span l (a.translate 1) s' t') : closure (phys l) ⊆ phys l ∪ (ex a '' Icc s t ∪ ex a '' Icc s' t') := by
  have T := (triple_of h).1
  rw [closure_phys T.ha T.hc hl]
  rintro _ ⟨y, hy, rfl⟩
  rcases closure_room T.ha T.hc hl hA hC hy with h' | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · left; rw [N78_SlnFin.phys_eq]; exact ⟨y, h', rfl⟩
  · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inr ⟨x, hx, (ex_translate a ⟨hC.s0.1.trans hx.1, hx.2.trans hC.t1.2⟩).symm⟩)

theorem spans {l : Lens} (hl : l.incident a (a.translate 1)) :
    (∃ s t, Span l a s t) ∧ (∃ s t, Span l (a.translate 1) s t) ∧ ∃ s t, Span l b s t := by
  obtain ⟨T, -, hp⟩ := triple_of h
  exact ⟨N77_5Second.exists_span hl.1 T.ha hl.2.2.1, N77_5Second.exists_span hl.1 T.hc hl.2.2.2.1,
    N77_5Second.exists_span hl.1 T.hb (hp.2.2.2.2.2.1 l hl).1⟩

/-- **A point of `b` in the gap before the lens `m` is in a lens before `m`**, on all three lines. -/
theorem before {m : Lens} (hm : m.incident a (a.translate 1)) {α α₁ β β₁ γ γ₁ : ℝ} (A : Span m a α α₁) (B : Span m b β β₁)
    (C : Span m (a.translate 1) γ γ₁) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hxβ : x < β) (hg : b.pos (lt x) ∈ gap a (a.translate 1)) :
    ∃ l : Lens, l.incident a (a.translate 1) ∧ ex b x ∈ phys l ∧ (∃ s t, Span l a s t ∧ t ≤ α) ∧
      (∃ s t, Span l (a.translate 1) s t ∧ t ≤ γ) := by
  obtain ⟨T, hac, hp⟩ := triple_of h
  obtain ⟨-, l, hl, hd⟩ := hp.2.2.2.2.1 (connectedComponentIn (gap a (a.translate 1)) (b.pos (lt x))) ⟨_, hg, rfl⟩
  have hmem : b.pos (lt x) ∈ points l.dom := by rw [hd]; exact mem_connectedComponentIn hg
  have hroom : pt (lineArc b.pos x) ∈ l.room := by rw [N77_5Second.arc_mid hx]; exact mem_image_of_mem _ hmem
  obtain ⟨⟨s, t, Sa⟩, ⟨s', t', Sc⟩, ⟨p, q, Sb⟩⟩ := spans h hl
  have cl := hp.2.2.2.2.2.1 l hl
  have cm := hp.2.2.2.2.2.1 m hm
  have hxs := N77_5Second.mem_span T.hb Sb cl ⟨hx.1.le, hx.2.le⟩ (subset_closure hroom)
  have hne : points l.dom ≠ points m.dom := fun e => by
    have h1 : pt (lineArc b.pos x) ∈ closure m.room := by
      rw [N77_5Second.arc_mid hx]; exact subset_closure (mem_image_of_mem _ (e ▸ hmem))
    exact absurd (N77_5Second.mem_span T.hb B cm ⟨hx.1.le, hx.2.le⟩ h1).1 (not_le.2 hxβ)
  have oa : ∀ {j : Lens}, j.incident a (a.translate 1) → (a.packedLine.between j.entry j.exit).openTrace ⊆ closure j.room := fun {j} hj => by
    rw [hj.2.2.2.2.1]; exact N77_5Second.openTrace_closure hj.1 _
  have h1 : t ≤ α := by
    rcases N77_5Second.wall_disjoint T hac hl hm hne a (Or.inl rfl) Sa A (oa hl) (oa hm) cl cm with h1 | h1
    · exact h1
    · have h2 := (hp.2.2.2.2.2.2 m l hm hl ((N77_5Second.precedes_span T.ha A Sa).2 h1)).2
      have h3 := (N77_5Second.precedes_span T.hb B Sb).1 h2
      exact absurd (B.lt.trans_le (h3.trans hxs.1)) (not_lt.2 hxβ.le)
  have h2 := (hp.2.2.2.2.2.2 l m hl hm ((N77_5Second.precedes_span T.ha Sa A).2 h1)).1
  refine ⟨l, hl, ⟨_, mem_image_of_mem _ hmem, (ex_mid hx).symm⟩, ⟨s, t, Sa, h1⟩, ⟨s', t', Sc, (N77_5Second.precedes_span T.hc Sc C).1 h2⟩⟩

/-- **A contact of `b` before the lens `m`** is before `m` on the held line. -/
theorem contact {m : Lens} {α α₁ β β₁ γ γ₁ : ℝ} (A : Span m a α α₁) (B : Span m b β β₁) (C : Span m (a.translate 1) γ γ₁) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxβ : x < β) (hg : b.pos (lt x) ∉ gap a (a.translate 1)) :
    ex b x ∈ ex a '' Icc 0 α ∪ ex a '' Icc 0 γ := by
  have T := (triple_of h).1
  have hc := N77_2Fin.core_of_ordered h
  have hn : b.pos (lt x) ∈ range a.pos ∪ range (a.translate 1).pos := by
    by_contra hn; exact hg (N77_5Second.mem_gap T hn)
  have hxI := Ioo_subset_Icc_self hx
  rcases hn with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨z, hz, rfl⟩ := N29_5Fin.exists_lt y
    have hzI := Ioo_subset_Icc_self hz
    have e : lineArc a.pos z = lineArc b.pos x := by rw [N29_5Fin.lineArc_mid hz, N29_5Fin.lineArc_mid hx, hy]
    have e' : lineArc a.pos α = lineArc b.pos β := OnePoint.coe_injective (A.entry.symm.trans B.entry)
    have := (N29_5Fin.contact_lt_iff (pl T.ha) (pl T.hb) hc.lo hzI hxI A.s0 B.s0 e e').2 hxβ
    exact Or.inl ⟨z, ⟨hzI.1, this.le⟩, congrArg (fun w => expPacked (pt w)) e⟩
  · obtain ⟨z, hz, rfl⟩ := N29_5Fin.exists_lt y
    have hzI := Ioo_subset_Icc_self hz
    have e : lineArc b.pos x = lineArc (a.translate 1).pos z := by rw [N29_5Fin.lineArc_mid hz, N29_5Fin.lineArc_mid hx, hy]
    have e' : lineArc b.pos β = lineArc (a.translate 1).pos γ := OnePoint.coe_injective (B.entry.symm.trans C.entry)
    have := (N29_5Fin.contact_lt_iff (pl T.hb) (pl T.hc) hc.hi hxI hzI B.s0 C.s0 e e').1 hxβ
    exact Or.inr ⟨z, ⟨hzI.1, this.le⟩, (ex_translate a hzI).symm.trans (congrArg (fun w => expPacked (pt w)) e.symm)⟩

/-- **In a lens before `m` the moving path has only times before `m`.** -/
theorem phys_moving {l m : Lens} (hl : l.incident a (a.translate 1)) (hm : m.incident a (a.translate 1)) {α α₁ β β₁ s t : ℝ}
    (A : Span m a α α₁) (B : Span m b β β₁) (S : Span l a s t) (hle : t ≤ α) : phys l ∩ M.trace ⊆ ex b '' Icc 0 β := by
  obtain ⟨T, -, hp⟩ := triple_of h
  rintro z ⟨hz, hzM⟩
  rw [lifts_trace h.2.1] at hzM
  obtain ⟨x, hx, rfl⟩ := hzM
  have hoff := disjoint_left.1 (phys_off h hl) hz
  obtain ⟨v', ⟨v, hv, rfl⟩, e⟩ := hz
  obtain ⟨hx', e'⟩ := inner hx (Complex.exp_ne_zero _) e.symm
  have hn : b.pos (lt x) ∉ range a.pos ∪ range (a.translate 1).pos := by
    have key : ∀ y, ex b x ≠ ex a y ∨ y ∉ I := fun y => by
      by_contra hn
      rw [not_or, not_not, not_not] at hn
      exact hoff (by rw [lifts_trace h.1, hn.1]; exact ⟨y, hn.2, rfl⟩)
    rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> obtain ⟨w, hw, rfl⟩ := N29_5Fin.exists_lt y <;> have hwI := Ioo_subset_Icc_self hw
    · exact (key w).resolve_right (not_not.2 hwI) (by rw [ex_mid hx', ex_mid hw, hy])
    · exact (key w).resolve_right (not_not.2 hwI) (by rw [← ex_translate a hwI, ex_mid hx', ex_mid hw, hy])
  have hg := N77_5Second.mem_gap T hn
  have hvg : v ∈ gap a (a.translate 1) := by
    obtain ⟨w, -, e2⟩ := hl.2.1
    exact connectedComponentIn_subset _ w (e2 ▸ hv)
  have ev : b.pos (lt x) = v := hp.2.2.2.1.injOn hg hvg e'
  obtain ⟨-, -, ⟨p, q, Sb⟩⟩ := spans h hl
  have h1 : pt (lineArc b.pos x) ∈ closure l.room := by
    rw [N77_5Second.arc_mid hx', ev]; exact subset_closure (mem_image_of_mem _ hv)
  have h2 := N77_5Second.mem_span T.hb Sb (hp.2.2.2.2.2.1 l hl) hx h1
  have h3 := (hp.2.2.2.2.2.2 l m hl hm ((N77_5Second.precedes_span T.ha S A).2 hle)).2
  exact ⟨x, ⟨hx.1, h2.2.trans ((N77_5Second.precedes_span T.hb Sb B).1 h3)⟩, rfl⟩

end IGBlueprint.Lib.N78_Mxi
