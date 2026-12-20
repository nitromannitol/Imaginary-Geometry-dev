import IGBlueprint.Lib.N5_3MarkedBranch
import IGBlueprint.Lib.N5_3CellFiber

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

theorem marked_rep_of_first {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ}
    (hn : markFirst n c) :
    ∃ i : AllDisks c, allRepresentative i = incident c (rationalMark n) := by
  let p := incident c (rationalMark n)
  have hp := marked_incident_spec hc hn.1
  let i : AllDisks c := ⟨p.dom,p,hp.1,rfl⟩
  have h := representativeMark_exists hc i
  have hMark : representativeMark i n := ⟨hp,rfl⟩
  have hmin : ∀ m < n, ¬ representativeMark i m := by
    intro m hm hM
    have hv : markValid c m := disjoint_left.1 hM.1.1.2.2.2.2.2.2.1 hM.1.2.1
    obtain ⟨hs,he⟩ := (marked_same_disk hc hn.1 hv).1 hM.2
    exact (hn.2 m hm hv).elim (fun h => h hs) (fun h => h he)
  have he : Nat.find h = n := le_antisymm (Nat.find_min' h hMark)
    (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec h))
  refine ⟨i,?_⟩
  rw [allRepresentative,dif_pos h,he]

theorem marked_rep_unique {c : Curve} (hc : c.Simple ∧ halfChord c) {n m : ℕ}
    (hn : markFirst n c) (hm : markFirst m c)
    (he : (incident c (rationalMark n)).dom = (incident c (rationalMark m)).dom) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · obtain ⟨hs,ht⟩ := (marked_same_disk hc hm.1 hn.1).1 he
    exact ((hm.2 n h hn.1).elim (fun h => h hs) (fun h => h ht)).elim
  · exact h
  · obtain ⟨hs,ht⟩ := (marked_same_disk hc hn.1 hm.1).1 he.symm
    exact ((hn.2 m h hm.1).elim (fun h => h hs) (fun h => h ht)).elim

/-- Global labels are a rational initial mark, paired with a rational
branch mark for active cells, or none for an untouched cell. -/
abbrev MarkLabel := ℕ × Option ℕ

def markCellValid (side : Side) (z : Curve × Curve) (l : MarkLabel) : Prop :=
  markFirst l.1 z.1 ∧
    if markedSide l.1 = side then ∃ n, l.2 = some n ∧ markFirst n (markedBranch l.1 z)
    else l.2 = none

theorem measurable_markCellValid (side : Side) (l : MarkLabel) :
    MeasurableSet {z : Curve × Curve | markCellValid side z l} := by
  have h : MeasurableSet {z : Curve × Curve | markFirst l.1 z.1} := measurable_fst (measurable_markFirst l.1)
  by_cases hs : markedSide l.1 = side
  · cases hL : l.2 with
    | none => simp [markCellValid,hs,hL]
    | some n =>
      have he : {z : Curve × Curve | markCellValid side z l} =
          {z | markFirst l.1 z.1} ∩ {z | markFirst n (markedBranch l.1 z)} := by ext z; simp [markCellValid,hs,hL]
      rw [he]
      exact h.inter ((measurable_markedBranch l.1) (measurable_markFirst n))
  · cases hL : l.2 with
    | none => simpa [markCellValid,hs,hL] using h
    | some n => simp [markCellValid,hs,hL]


/-- A global marked label represents exactly the corresponding canonical
initial and (when active) inner disk label. -/
def markCorresponds {c y : Curve} {side : Side} (l : MarkLabel) (a : CellLabels c y side) : Prop :=
  markFirst l.1 c ∧ allRepresentative a.1 = incident c (rationalMark l.1) ∧
    if hs : (allRepresentative a.1).side = side then
      ∃ m, l.2 = some m ∧ markFirst m ((allRepresentative a.1).branch y) ∧
        allRepresentative (cellInner a.1 hs a.2) = incident ((allRepresentative a.1).branch y) (rationalMark m)
    else l.2 = none

theorem markedCell_of_label {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) (a : CellLabels c y side) :
    ∃ l, markCorresponds l a := by
  obtain ⟨n,hn,he⟩ := marked_rep hc a.1
  by_cases hs : (allRepresentative a.1).side = side
  · obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info a.1).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info a.1).1 hs)
    obtain ⟨m,hm,hm'⟩ := marked_rep ⟨hB,h₀,h₁,hT⟩ (cellInner a.1 hs a.2)
    exact ⟨⟨n,some m⟩,hn,he,by rw [dif_pos hs]; exact ⟨m,rfl,hm,hm'⟩⟩
  · exact ⟨⟨n,none⟩,hn,he,by rw [dif_neg hs]⟩

theorem markCorresponds_valid {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {l : MarkLabel} {a : CellLabels c y side} (h : markCorresponds l a) :
    markCellValid side (c,y) l := by
  obtain ⟨hn,he,ha⟩ := h
  have hs : (allRepresentative a.1).side = markedSide l.1 := he ▸ marked_incident_side hc hn.1
  refine ⟨hn,?_⟩
  by_cases ht : (allRepresentative a.1).side = side
  · rw [dif_pos ht] at ha
    obtain ⟨m,hm,hm',_⟩ := ha
    have hside := hs.symm.trans ht
    rw [if_pos hside]
    refine ⟨m,hm,?_⟩
    rw [markedBranch_spec hc hy hn.1 hside,←he]
    exact hm'
  · have hside : markedSide l.1 ≠ side := fun h => ht (hs.trans h)
    rw [if_neg hside]
    simpa [ht] using ha

theorem mark_valid_corresponds {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {l : MarkLabel} (hl : markCellValid side (c,y) l) :
    ∃ a : CellLabels c y side, markCorresponds l a := by
  obtain ⟨hn,hl⟩ := hl
  obtain ⟨i,hi⟩ := marked_rep_of_first hc hn
  have hs : (allRepresentative i).side = markedSide l.1 := hi ▸ marked_incident_side hc hn.1
  by_cases ht : markedSide l.1 = side
  · rw [if_pos ht] at hl
    obtain ⟨m,hm,hm'⟩ := hl
    have hsi := hs.trans ht
    have hbranch : markedBranch l.1 (c,y) = (allRepresentative i).branch y := by rw [hi]; exact markedBranch_spec hc hy hn.1 ht
    rw [hbranch] at hm'
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info i).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info i).1 hsi)
    obtain ⟨j,hj⟩ := marked_rep_of_first ⟨hB,h₀,h₁,hT⟩ hm'
    refine ⟨⟨i,innerLabel i hsi j⟩,hn,hi,?_⟩
    rw [dif_pos hsi,cellInner_innerLabel]
    exact ⟨m,hm,hm',hj⟩
  · rw [if_neg ht] at hl
    have hsi : (allRepresentative i).side ≠ side := fun h => ht (hs.symm.trans h)
    exact ⟨⟨i,passiveLabel i hsi⟩,hn,hi,by rw [dif_neg hsi]; exact hl⟩

theorem markCorresponds_unique_mark {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {l m : MarkLabel} {a : CellLabels c y side}
    (hl : markCorresponds l a) (hm : markCorresponds m a) : l = m := by
  have hn := marked_rep_unique hc hl.1 hm.1 (congrArg Pocket.dom (hl.2.1.symm.trans hm.2.1))
  apply Prod.ext hn
  by_cases hs : (allRepresentative a.1).side = side
  · have hl' := hl.2.2
    have hm' := hm.2.2
    rw [dif_pos hs] at hl' hm'
    obtain ⟨u,hu,hu',hu''⟩ := hl'
    obtain ⟨v,hv,hv',hv''⟩ := hm'
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info a.1).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info a.1).1 hs)
    have he := marked_rep_unique ⟨hB,h₀,h₁,hT⟩ hu' hv' (congrArg Pocket.dom (hu''.symm.trans hv''))
    rw [hu,hv,he]
  · have hl' := hl.2.2
    have hm' := hm.2.2
    rw [dif_neg hs] at hl' hm'
    exact hl'.trans hm'.symm

theorem markCorresponds_unique_cell {c y : Curve} {side : Side} {l : MarkLabel}
    {a a' : CellLabels c y side} (h : markCorresponds l a) (h' : markCorresponds l a') : a = a' := by
  have he : a.1 = a'.1 := by
    apply Subtype.ext
    exact (all_rep_info a.1).2.symm.trans ((congrArg Pocket.dom (h.2.1.trans h'.2.1.symm)).trans (all_rep_info a'.1).2)
  obtain ⟨i,j⟩ := a
  obtain ⟨i',j'⟩ := a'
  change i = i' at he
  subst i'
  congr 1
  by_cases hs : (allRepresentative i).side = side
  · have h1 := h.2.2
    have h2 := h'.2.2
    rw [dif_pos hs] at h1 h2
    obtain ⟨m,hm,_,hM⟩ := h1
    obtain ⟨n,hn,_,hN⟩ := h2
    have hmn := Option.some.inj (hm.symm.trans hn)
    subst n
    have he : cellInner i hs j = cellInner i hs j' := by
      apply Subtype.ext
      exact (all_rep_info (cellInner i hs j)).2.symm.trans
        ((congrArg Pocket.dom (hM.trans hN.symm)).trans (all_rep_info (cellInner i hs j')).2)
    exact (Equiv.cast (if_pos hs)).injective he
  · letI : Subsingleton (CellParts y side i) := by rw [CellParts,if_neg hs]; infer_instance
    exact Subsingleton.elim _ _

end IGBlueprint.Lib.N5_3
