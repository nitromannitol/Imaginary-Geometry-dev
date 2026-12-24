import IGBlueprint.Lib.N78_XoneDetLin
import IGBlueprint.Lib.N78_XoneFinClk
import IGBlueprint.Lib.N77_5Second

/-!
# What determines the tip (78.1, single tips): the past in the lenses

`past_sub`: the past of the first line up to a point of the traversal of the lens `l` is contained in the past of the second line, if the other traversals
and the traversals of `l` up to the point agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N42_4Fin (Crs Gam crs_of)
open IGBlueprint.Lib.N77_5Second (Triple Span triple_of exists_span wall_disjoint openTrace_closure exists_param gap pl)

variable {B A A' : Curve}

/-- The points of the line in the gap are dense. -/
theorem gap_dense {a b c : Passage} (h : Triple a b c) {V : ℝ} (hV : 0 < V) (hV1 : V ≤ 1) {x : ℝ} (hx : x ∈ Icc 0 V) :
    x ∈ closure {y | y ∈ Ioo 0 V ∧ b.pos (N29_5Fin.lt y) ∈ gap a c} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hlt : max 0 (x - ε / 2) < min V (x + ε / 2) := max_lt (lt_min hV (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨p, hp1, hp2⟩ := exists_between hlt
  obtain ⟨q, hq1, hq2⟩ := exists_between hp2
  have hp0 : 0 < p := (le_max_left _ _).trans_lt hp1
  have hqV : q < V := hq2.trans_le (min_le_left _ _)
  obtain ⟨y, hy, hg⟩ := exists_param h hp0 hq1 (hqV.trans_le hV1)
  refine ⟨y, ⟨⟨hp0.trans_le hy.1, hy.2.trans_lt hqV⟩, hg⟩, ?_⟩
  have h3 : x - ε / 2 < y := (le_max_right _ _).trans_lt (hp1.trans_le hy.1)
  have h4 : y < x + ε / 2 := (hy.2.trans_lt hq2).trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Two lenses are ordered along the wall.** -/
theorem lens_order (h : Good B A) {l j : Lens} (hl : l ∈ Lns B) (hj : j ∈ Lns B) (hne : points l.dom ≠ points j.dom) :
    (heldLift' B).packedLine.precedes l.exit j.entry ∨ (heldLift' B).packedLine.precedes j.exit l.entry := by
  obtain ⟨T, hac, -⟩ := triple_of h.1
  obtain ⟨s, t, S⟩ := exists_span hl.1.1 T.ha hl.1.2.2.1
  obtain ⟨s', t', S'⟩ := exists_span hj.1.1 T.ha hj.1.2.2.1
  have ho : ∀ m ∈ Lns B, ((heldLift' B).packedLine.between m.entry m.exit).openTrace ⊆ closure m.room := fun m hm => by
    rw [hm.1.2.2.2.2.1]; exact openTrace_closure hm.1.1 _
  rcases wall_disjoint T hac hl.1 hj.1 hne _ (Or.inl rfl) S S' (ho l hl) (ho j hj) (h.2.1 l hl) (h.2.1 j hj) with e | e
  · exact Or.inl ((N77_5Second.precedes_span T.ha S S').2 e)
  · exact Or.inr ((N77_5Second.precedes_span T.ha S' S).2 e)

/-- **The past of the first line is in the past of the second.** -/
theorem past_sub {C : Set Lens} (hC : Cover B C) {l : Lens} (hl : l ∈ C) (h : Good B A) (h' : Good B A')
    (hj : ∀ j ∈ C, j ≠ l → trv B j A = trv B j A') {S S' S₁ S₁' V V' : ℝ} (K : Crs l (bl B A).pos S S') (K' : Crs l (bl B A').pos S₁ S₁')
    (hV : V ∈ Icc S S') (hV' : V' ∈ Icc S₁ S₁') (h0 : 0 < V)
    (he : Gam l (bl B A).pos '' Icc S V = Gam l (bl B A').pos '' Icc S₁ V') :
    lineArc (bl B A).pos '' Icc 0 V ⊆ lineArc (bl B A').pos '' Icc 0 V' := by
  obtain ⟨T, hac, -⟩ := triple_of h.1
  have pb := (core_of_ordered h.1).lg
  have pb' := (core_of_ordered h'.1).lg
  have hV1 : V ≤ 1 := hV.2.trans K.hS'.2
  have hV1' : V' ≤ 1 := hV'.2.trans K'.hS'.2
  have hcl : IsClosed (lineArc (bl B A').pos '' Icc 0 V') :=
    (isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn pb').mono (Icc_subset_Icc_right hV1'))).isClosed
  have key : ∀ y ∈ {y | y ∈ Ioo 0 V ∧ (bl B A).pos (N29_5Fin.lt y) ∈ gap (heldLift' B) ((heldLift' B).translate 1)},
      lineArc (bl B A).pos y ∈ lineArc (bl B A').pos '' Icc 0 V' := by
    rintro y ⟨hy, hg⟩
    have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hV1⟩
    obtain ⟨j, hjC, hU⟩ := hC.2.2 _ ⟨_, hg, rfl⟩
    have hjL := hC.1 hjC
    have hroom : pt (lineArc (bl B A).pos y) ∈ closure j.room := by
      refine subset_closure ?_
      rw [N77_5Second.arc_mid hyI]
      refine mem_image_of_mem _ ?_
      rw [hU]; exact mem_connectedComponentIn hg
    by_cases e : j = l
    · subst e
      have h1 := (K.mem y (Ioo_subset_Icc_self hyI)).1 hroom
      have h2 : Gam j (bl B A).pos y ∈ Gam j (bl B A').pos '' Icc S₁ V' := he ▸ mem_image_of_mem _ ⟨h1.1, hy.2.le⟩
      obtain ⟨w, hw, ew⟩ := h2
      refine ⟨w, ⟨K'.hS.1.trans hw.1, hw.2⟩, OnePoint.coe_injective ?_⟩
      exact (K'.spec hjL.1.1 ⟨hw.1, hw.2.trans hV'.2⟩).2.symm.trans ((congrArg j.chart ew).trans (K.spec hjL.1.1 h1).2)
    · obtain ⟨R, R', J⟩ := crs_of hjL.1.1 pb (h.2.1 j hjL)
      obtain ⟨Q, Q', J'⟩ := crs_of hjL.1.1 pb' (h'.2.1 j hjL)
      have h1 := (J.mem y (Ioo_subset_Icc_self hyI)).1 hroom
      have h2 : Gam j (bl B A).pos y ∈ Gam j (bl B A').pos '' Icc Q Q' := by
        rw [← J'.whole hjL.1.1 pb', ← show j.traversal (bl B A).packedLine = j.traversal (bl B A').packedLine from hj j hjC e, J.whole hjL.1.1 pb]
        exact mem_image_of_mem _ h1
      obtain ⟨w, hw, ew⟩ := h2
      have hne : points l.dom ≠ points j.dom := fun h3 => e (hC.2.1 hjC hl (SetLike.coe_injective h3.symm))
      have hord : Q' ≤ S₁ := by
        rcases lens_order h (hC.1 hl) hjL hne with h3 | h3
        · exfalso
          have h4 := h.2.2.1 l j (hC.1 hl) hjL h3
          rw [K.exit, J.entry, N29_5Fin.precedes_iff pb K.hS' J.hS] at h4
          exact absurd (hV.2.trans (h4.trans h1.1)) (not_le.2 hy.2)
        · have h4 := h'.2.2.1 j l hjL (hC.1 hl) h3
          rwa [J'.exit, K'.entry, N29_5Fin.precedes_iff pb' J'.hS' K'.hS] at h4
      refine ⟨w, ⟨J'.hS.1.trans hw.1, hw.2.trans (hord.trans hV'.1)⟩, OnePoint.coe_injective ?_⟩
      exact (J'.spec hjL.1.1 hw).2.symm.trans ((congrArg j.chart ew).trans (J.spec hjL.1.1 h1).2)
  rintro _ ⟨x, hx, rfl⟩
  have h1 := gap_dense T h0 hV1 hx
  have h2 := ((N29_5Fin.lineArc_continuousOn pb) x ⟨hx.1, hx.2.trans hV1⟩).mono
    (fun y (hy : y ∈ {y | y ∈ Ioo 0 V ∧ (bl B A).pos (N29_5Fin.lt y) ∈ gap (heldLift' B) ((heldLift' B).translate 1)}) =>
      (⟨hy.1.1.le, hy.1.2.le.trans hV1⟩ : y ∈ Icc (0 : ℝ) 1))
  have h3 := closure_mono (show lineArc (bl B A).pos '' _ ⊆ lineArc (bl B A').pos '' Icc 0 V' from image_subset_iff.2 key) (h2.mem_closure_image h1)
  rwa [hcl.closure_eq] at h3

end IGBlueprint.Lib.N78_XoneFin
