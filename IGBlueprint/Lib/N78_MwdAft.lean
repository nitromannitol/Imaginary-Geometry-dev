import IGBlueprint.Lib.N78_MwdCom
import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N78_MxiGat

/-!
# Node 78.1, `LensStep`: the seeds are in lenses which are not before the gate

`seed_after`: a lens of the held path which holds a seed is not before the lens `m`: else its walls and the moving path in it are in the region, and the
auxiliary of the seed, which does not leave the lens, ends on one of them.
`late_of`: a moving line is in such a lens only from its entry in the lens `m` on.
`gate_start`: the time of the first visit of the gate, read on the lifted line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span gap triple_of)
open IGBlueprint.Lib.N77_5FinFst.Len (ex)
open IGBlueprint.Lib.N78_SlnFin (phys ex_translate)
open IGBlueprint.Lib.N78_Mxi (sub_phys phys_off phys_moving closure_sub past_in arr inside after_off finish_off aux_open)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {e : Exp} {δ : Decor} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} {a b : Passage} {n m : Lens}

/-- **A lens which holds a seed is not before the gate.** -/
theorem seed_after (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hn : n.incident a (a.translate 1))
    (hm : m.incident a (a.translate 1)) {α α₁ β β₁ c c₁ s t : ℝ} (A : Span m a α α₁) (B : Span m b β β₁) (C : Span m (a.translate 1) c c₁)
    (S : Span n a s t) (hg : ex a α ∈ (obs e δ x γ).region) {i : Bool} (hz : pt (e.seed i) ∈ phys n) : ¬ t ≤ α := by
  intro hle
  obtain ⟨T, -, hp⟩ := triple_of h
  obtain ⟨-, ⟨s', t', S'⟩, -⟩ := N78_Mxi.spans h hn
  have hle' : t' ≤ c := (N77_5Second.precedes_span T.hc S' C).1 (hp.2.2.2.2.2.2 n m hn hm ((N77_5Second.precedes_span T.ha S A).2 hle)).1
  have e1 : ex a c = ex a α := by rw [← ex_translate a C.s0]; exact congrArg expPacked (C.entry.symm.trans A.entry)
  have e2 : ex b β = ex a α := congrArg expPacked (B.entry.symm.trans A.entry)
  have pA : ex a '' Icc 0 α ⊆ (obs e δ x γ).region := past_in h.1 (inside hB j) (after_off hB j) A.s0 hg
  have pC : ex a '' Icc 0 c ⊆ (obs e δ x γ).region := past_in h.1 (inside hB j) (after_off hB j) C.s0 (by rw [e1]; exact hg)
  have pB : ex b '' Icc 0 β ⊆ (obs e δ x γ).region := past_in h.2.1 (inside hB (!j)) (after_off hB (!j)) B.s0 (by rw [e2]; exact hg)
  obtain ⟨c1, c2, c3⟩ := aux_open hB i
  have hstart : (E3.aux e x γ i).run 0 = pt (e.seed i) := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    exact (h7 i).2.2.2.2.1
  have hsub := sub_phys h hn c1 (c2.mono_right (by rw [pr_union x j]; exact subset_union_left)) ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩, by rw [hstart]; exact hz⟩
  have hoff := finish_off (δ := δ) hB i
  rcases closure_sub h hn S S' (closure_mono hsub c3) with h1 | h1 | h1
  · have h2 : (E3.aux e x γ i).finish ∈ (pr x i).trace := ⟨_, (arr hB i).1, (arr hB i).2.1⟩
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact disjoint_left.1 (phys_off h hn) h1 h2
    · exact hoff (pB (phys_moving h hn hm A B S hle ⟨h1, h2⟩))
  · exact hoff (pA (image_mono (Icc_subset_Icc S.s0.1 hle) h1))
  · exact hoff (pC (image_mono (Icc_subset_Icc S'.s0.1 hle') h1))

/-- **A moving line is in a lens which is not before `m` only after its entry in `m`.** -/
theorem late_of {F M : Curve} (h : orderedLifts a b (F, M)) (hn : n.incident a (a.translate 1)) (hm : m.incident a (a.translate 1))
    {α α₁ β β₁ s t : ℝ} (A : Span m a α α₁) (B : Span m b β β₁) (S : Span n a s t) (hle : ¬ t ≤ α) {σ : ℝ} (hσ : σ ≤ β) :
    Late b.pos σ (points n.dom) := by
  intro u hu hcl
  refine hσ.trans ?_
  obtain ⟨T, hac, hp⟩ := triple_of h
  have huI := Ioo_subset_Icc_self hu
  have key : ∀ {l : Lens}, points l.dom = points n.dom → pt (lineArc b.pos u) ∈ closure l.room := fun {l} hd => by
    rw [N77_5Second.arc_mid hu]
    show packed _ ∈ closure (packed '' points l.dom)
    rw [N77_5Second.mem_closure_packed, hd]; exact hcl
  by_cases hd : points n.dom = points m.dom
  · exact (N77_5Second.mem_span T.hb B (hp.2.2.2.2.2.1 m hm) huI (key hd.symm)).1
  have oa : ∀ {l : Lens}, l.incident a (a.translate 1) → (a.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  have h1 := (N77_5Second.wall_disjoint T hac hn hm hd a (Or.inl rfl) S A (oa hn) (oa hm) (hp.2.2.2.2.2.1 n hn) (hp.2.2.2.2.2.1 m hm)).resolve_left hle
  obtain ⟨-, -, ⟨p, q, Sb⟩⟩ := N78_Mxi.spans h hn
  have h2 := (N77_5Second.precedes_span T.hb B Sb).1 (hp.2.2.2.2.2.2 m n hm hn ((N77_5Second.precedes_span T.ha A S).2 h1)).2
  exact (B.lt.le.trans h2).trans (N77_5Second.mem_span T.hb Sb (hp.2.2.2.2.2.1 n hn) huI (key rfl)).1

/-- **The first visit of the gate**, read on the lifted line: it is not after the entry in `m`, and it is not the end. -/
theorem gate_start {M : Curve} {T : ℝ → ℝ} (C : Clk M b T) {β : ℝ} (hβ : β ∈ I) {g : Sph} (hg : ex b β = g) (hp : g ≠ pole) :
    ∃ σ ∈ Ico (0 : ℝ) 1, σ ≤ β ∧ T σ = M.firstTime {g} := by
  have e1 : M.run (T β) = g := (C.run β hβ).trans hg
  obtain ⟨f1, f2, f3⟩ := firstTime_spec (M := M) (p := g) ⟨_, C.maps hβ, e1⟩
  obtain ⟨σ, hσ, e2⟩ := C.onto f1
  refine ⟨σ, ⟨hσ.1, hσ.2.lt_of_ne ?_⟩, (C.mono.le_iff_le hσ hβ).1 (by rw [e2]; exact f3 _ (C.maps hβ) e1), e2⟩
  rintro rfl
  rw [← e2, C.run 1 m1, N77_5FinFst.Len.ex_one] at f2
  exact hp f2.symm

end IGBlueprint.Lib.N78_Mwd
