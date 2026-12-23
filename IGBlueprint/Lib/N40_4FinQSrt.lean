import IGBlueprint.Lib.N42_4FinSnc
import IGBlueprint.Lib.N40_4FinSwd

/-!
# Node 40.4: the changes in a gap are consecutive

`sorted_split`: the entries of an increasing list between two bounds. `chg`: the changes `before` and `marks` of a gap in terms of the arc
times of the changes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc between_eq precedes_iff)
open IGBlueprint.Lib.N42_4Fin (Crs ck ck_lt ck_mem packed_ck)

theorem sorted_split {S S' : ℝ} (hS : S < S') (L : List ℝ) : L.Pairwise (· < ·) →
    let n := (L.filter fun t => decide (t ≤ S)).length
    let m := (L.filter fun t => decide (S < t ∧ t < S')).length
    n + m ≤ L.length ∧ (∀ i (hi : i < m), ∃ hj : n + i < L.length, (L.filter fun t => decide (S < t ∧ t < S'))[i] = L[n + i]) ∧
      ∀ hj : n + m < L.length, S' ≤ L[n + m] := by
  induction L with
  | nil => intro _; exact ⟨le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons x L ih =>
    intro hp
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    obtain ⟨a1, a2, a3⟩ := ih h2
    dsimp only at a1 a2 a3 ⊢
    by_cases hx : x ≤ S
    · have e1 : ((x :: L).filter fun t => decide (t ≤ S)) = x :: L.filter fun t => decide (t ≤ S) :=
        List.filter_cons_of_pos (by simpa using hx)
      have e2 : ((x :: L).filter fun t => decide (S < t ∧ t < S')) = L.filter fun t => decide (S < t ∧ t < S') :=
        List.filter_cons_of_neg (by simp [not_lt.2 hx])
      simp only [e1, e2, List.length_cons]
      refine ⟨by omega, fun i hi => ?_, fun hj => ?_⟩
      · obtain ⟨b1, b2⟩ := a2 i hi
        refine ⟨by omega, b2.trans ?_⟩
        simp only [Nat.add_right_comm _ 1 i, List.getElem_cons_succ]
      · simp only [Nat.add_right_comm _ 1, List.getElem_cons_succ]
        exact a3 (by omega)
    · have hx' : S < x := not_le.1 hx
      have e0 : (L.filter fun t => decide (t ≤ S)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht; simp [hx'.trans (h1 t ht)]
      have e1 : ((x :: L).filter fun t => decide (t ≤ S)) = [] := by
        rw [List.filter_cons_of_neg (by simp [hx']), e0]
      simp only [e0, List.length_nil, Nat.zero_add] at a1 a2 a3
      by_cases hx2 : x < S'
      · have e2 : ((x :: L).filter fun t => decide (S < t ∧ t < S')) = x :: L.filter fun t => decide (S < t ∧ t < S') :=
          List.filter_cons_of_pos (by simp [hx', hx2])
        simp only [e1, e2, List.length_nil, Nat.zero_add, List.length_cons]
        refine ⟨by omega, fun i hi => ?_, fun hj => ?_⟩
        · rcases i with - | i
          · exact ⟨by omega, rfl⟩
          · obtain ⟨b1, b2⟩ := a2 i (by omega)
            exact ⟨by omega, by simpa using b2⟩
        · simp only [List.getElem_cons_succ]; exact a3 (by omega)
      · have e2 : ((x :: L).filter fun t => decide (S < t ∧ t < S')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht
          have : S' ≤ t := by
            rcases List.mem_cons.1 ht with rfl | ht
            · exact not_lt.1 hx2
            · exact (not_lt.1 hx2).trans (h1 t ht).le
          simp [not_lt.2 this]
        simp only [e1, e2, List.length_nil, Nat.zero_add]
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => not_lt.1 hx2⟩

variable {p : Seed} {u : StrictPlan} {h : PlaneField} {l : Lens} {S S' : ℝ}

/-- The arc time of the `j`-th change. -/
def cht (u : StrictPlan) (p : Seed) (h : PlaneField) : List ℝ := (run u p h).stages.map fun x => ck x.2

/-- **The changes in the gap are consecutive.** -/
theorem chg (hu : u.valid) (hL : ProperLine (line u p h).pos) (C : Crs l (line u p h).pos S S') :
    before u p l h + (marks u p l h).length ≤ (run u p h).stages.length ∧
      (∀ i < (marks u p l h).length, ∃ hj : before u p l h + i < (run u p h).stages.length,
        (marks u p l h).getD i (pt 0) = pt (lineArc (line u p h).pos (ck ((run u p h).stages[before u p l h + i]).2)) ∧
          ck ((run u p h).stages[before u p l h + i]).2 ∈ Ioo S S') ∧
      ∀ hj : before u p l h + (marks u p l h).length < (run u p h).stages.length,
        S' ≤ ck ((run u p h).stages[before u p l h + (marks u p l h).length]).2 := by
  set L := (line u p h).pos with hLd
  have hs : (cht u p h).Pairwise (· < ·) :=
    List.pairwise_map.2 ((N42_4Fin.stg (p := p) (h := h) u hu).sorted.imp fun h => ck_lt.2 h)
  have hcm : ∀ t ∈ cht u p h, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht; exact Ioo_subset_Icc_self (ck_mem _)
  have e0 : changesAt u p h = (cht u p h).map fun U => pt (lineArc L U) := by
    unfold changesAt cht
    rw [List.map_map]
    exact List.map_congr_left fun x _ => packed_ck x.2
  have e1 : before u p l h = ((cht u p h).filter fun t => decide (t ≤ S)).length := by
    unfold before
    rw [e0, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun t ht => decide_eq_decide.2 ?_
    rw [C.entry]; exact precedes_iff hL (hcm t ht) C.hS
  have e2 : marks u p l h = ((cht u p h).filter fun t => decide (S < t ∧ t < S')).map fun U => pt (lineArc L U) := by
    unfold marks
    rw [e0, List.filter_map]
    congr 1
    refine List.filter_congr fun t ht => decide_eq_decide.2 ?_
    show pt (lineArc L t) ∈ _ ↔ _
    rw [C.entry, C.exit, (between_eq hL C.hS C.hS' C.lt).2]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
      rw [← N29_5Fin.lineArc_injOn hL (C.sub (Ioo_subset_Icc_self hy)) (hcm t ht) (OnePoint.coe_injective he)]
      exact hy
    · exact fun h => ⟨_, ⟨t, h, rfl⟩, rfl⟩
  obtain ⟨a1, a2, a3⟩ := sorted_split C.lt (cht u p h) hs
  have hlen : (cht u p h).length = (run u p h).stages.length := List.length_map _
  rw [e1]
  have e3 : (marks u p l h).length = ((cht u p h).filter fun t => decide (S < t ∧ t < S')).length := by rw [e2, List.length_map]
  rw [e3]
  refine ⟨hlen ▸ a1, fun i hi => ?_, fun hj => ?_⟩
  · obtain ⟨b1, b2⟩ := a2 i hi
    have b3 := List.getElem_mem hi
    have b4 : S < _ ∧ _ < S' := of_decide_eq_true (List.mem_filter.1 b3).2
    have b5 : (cht u p h)[(List.filter (fun t => decide (t ≤ S)) (cht u p h)).length + i] =
        ck ((run u p h).stages[(List.filter (fun t => decide (t ≤ S)) (cht u p h)).length + i]'(hlen ▸ b1)).2 := by
      simp only [cht, List.getElem_map]
    refine ⟨hlen ▸ b1, ?_, by rw [← b5, ← b2]; exact b4⟩
    rw [← b5, ← b2]
    simp only [e2]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  · have := a3 (hlen.symm ▸ hj)
    simpa only [cht, List.getElem_map] using this

end IGBlueprint.Lib.N40_4Fin
