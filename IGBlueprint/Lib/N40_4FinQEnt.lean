import IGBlueprint.Lib.N40_4FinQSrt
import IGBlueprint.Lib.N42_4FinBsm

/-!
# Node 40.4: the entry history determines the line up to the entry

`entry_same`: two fields with the same data `beforeGap` have the same arc time of the entry, the same number of changes before it and the
same line up to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_mid precedes_iff)
open IGBlueprint.Lib.N42_4Fin (Crs ck ck_lt ck_mem lt_ck packed_ck before_some not_end)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {l : Lens} {d d' : Walls} {S S' S₁ S₁' : ℝ}

theorem before_len (hL : ProperLine (line u p h).pos) (C : Crs l (line u p h).pos S S') :
    before u p l h = ((run u p h).stages.filter fun x => decide (ck x.2 ≤ S)).length := by
  have e0 : changesAt u p h = (run u p h).stages.map fun x => pt (lineArc (line u p h).pos (ck x.2)) :=
    List.map_congr_left fun x _ => packed_ck x.2
  unfold before
  rw [e0, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
  rw [C.entry]; exact precedes_iff hL (Ioo_subset_Icc_self (ck_mem _)) C.hS

theorem U_of_noLift {e e' : PlaneRay} {s : ℝ} (hi : e.index s = e'.index s) (hn : e.noLift s = e'.noLift s) :
    ∀ t ≤ s, e.U t = e'.U t ∧ e.η t = e'.η t := by
  have h1 : ∀ r, fracTurn (e.U s) + (e.U (min r s) - e.U s) = fracTurn (e'.U s) + (e'.U (min r s) - e'.U s) :=
    fun r => congrFun (congrArg PlaneRay.U hn) r
  have h3 : ∀ r, e.η (min s r) = e'.η (min s r) := fun r => congrFun (congrArg PlaneRay.η hn) r
  have h4 : fracTurn (e.U s) = fracTurn (e'.U s) := by have := h1 s; simpa using this
  have h5 := N40_2Rep.index_mul e s
  have h6 := N40_2Rep.index_mul e' s
  have hU : e.U s = e'.U s := by rw [hi] at h5; linarith
  intro t ht
  refine ⟨?_, by have := h3 t; rwa [min_eq_right ht] at this⟩
  have := h1 t
  rw [min_eq_left ht, h4, hU] at this
  linarith

/-- **The same entry data.** -/
theorem entry_same (B : Btw u p d h) (B' : Btw u p d' h') (C : Crs l (line u p h).pos S S') (C' : Crs l (line u p h').pos S₁ S₁')
    (hb : beforeGap u p l h = beforeGap u p l h') :
    S₁ = S ∧ before u p l h' = before u p l h ∧ ∀ V ∈ Icc (0 : ℝ) S, lineArc (line u p h').pos V = lineArc (line u p h).pos V := by
  rcases C.entry_time with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · have h3 : S₁ = 0 := (C'.entry_eq B'.hb ⟨le_rfl, zero_le_one⟩ (by rw [h1, lineArc_zero])).symm
    subst h2
    refine ⟨h3, ?_, fun V hV => ?_⟩
    · have key : ∀ L : Instructions, (L.filter fun x => decide (ck x.2 ≤ 0)) = [] := fun L => by
        rw [List.filter_eq_nil_iff]
        intro x _; simp [(ck_mem x.2).1]
      rw [before_len B'.hb C', before_len B.hb C, h3, key, key]
    · rw [le_antisymm hV.2 hV.1, lineArc_zero, lineArc_zero]
  · have hne : l.entry ≠ pt (-1) := not_end h2
    rcases C'.entry_time with ⟨h3, -⟩ | ⟨s', h3, h4⟩
    · exact absurd h3 hne
    rw [before_some B hne h2, before_some B' hne h4] at hb
    have hb1 := Option.some.inj hb
    obtain rfl : s = s' := congrArg Prod.fst hb1
    have hi : (run u p h).e.index s = (run u p h').e.index s := congrArg (fun x => x.2.1) hb1
    have ho : (run u p h).observedTo s = (run u p h').observedTo s := congrArg (fun x => x.2.2) hb1
    have hn : (run u p h).e.noLift s = (run u p h').e.noLift s := congrArg Prod.fst ho
    have hst : (run u p h).stages.filter (fun i => decide (i.2 ≤ s)) = (run u p h').stages.filter (fun i => decide (i.2 ≤ s)) :=
      congrArg (fun x => x.2.1) ho
    have hU := U_of_noLift hi hn
    have hS : S₁ = S := h3.trans h1.symm
    refine ⟨hS, ?_, fun V hV => ?_⟩
    · have key : ∀ L : Instructions, (L.filter fun x => decide (ck x.2 ≤ S)) = L.filter fun x => decide (x.2 ≤ s) := fun L =>
        List.filter_congr fun x _ => decide_eq_decide.2 (by rw [h1]; exact ck_lt.2.le_iff_le)
      rw [before_len B'.hb C', before_len B.hb C, hS, key, key, hst]
    · rcases hV.1.eq_or_lt with h | h
      · rw [← h, lineArc_zero, lineArc_zero]
      · have h7 : V ∈ Ioo (0 : ℝ) 1 := ⟨h, hV.2.trans_lt (h1 ▸ (ck_mem s).2)⟩
        have h8 : N29_5Fin.lt V ≤ s := by
          have := N29_5Fin.lt_strictMono.monotoneOn h7 (ck_mem s) (h1 ▸ hV.2)
          rwa [lt_ck] at this
        rw [lineArc_mid h7, lineArc_mid h7, B.pos, B'.pos]
        refine congrArg _ (N29_1.tipLog_congr (hU _ h8).1 ?_).symm
        exact congrArg (insert 0) (image_congr fun t ht => (hU t (le_trans ht h8)).2)

end IGBlueprint.Lib.N40_4Fin
