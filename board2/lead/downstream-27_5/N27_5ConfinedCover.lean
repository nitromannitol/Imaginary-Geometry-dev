import IGBlueprint.Lib.N27_5FreshCover
import IGBlueprint.Lib.N27_5FirstCut

/-! ShortHelpers supplies a directed matching stretch whose earlier
helper history is confined. Restrict that stretch to the working
subarc and keep the entire old history in the observation region. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_5ConfinedCover
open N27_5FreshCover N27_5PieceClock N27_5FirstCut

/-- A confined helper matching through v covers each working interval
[p,q] after the merger, with a fresh corresponding helper interval
and with its whole earlier history contained in D. -/
theorem confinedHelper_subarc {a b : Passage} {k r u v p q : ℝ} {O D : Set ℂ}
    (hru : r<u) (hup : u≤p) (hpq : p<q) (hqv : q≤v)
    (ha : a.freshInterval r v) (h : a.confinedHelper b k r u v O)
    (hOD : O⊆D) (haD : a.pos '' Icc r v⊆D) :
    ∃ x y,b.freshInterval x y ∧ a.piece p q=b.piece x y ∧ b.earlier y⊆D := by
  obtain ⟨s,hs,t,ht,w,hw,htw,hOld,hMatch,hb,_⟩ := h
  have hsp : s<p := hs.2.trans_le hup
  have hsv : s<v := hsp.trans (hpq.trans_le hqv)
  have hSub : Icc s v⊆Icc r v := Icc_subset_Icc_left hs.1.le
  obtain ⟨haC,haI⟩ := freshInterval_geometry ha
  obtain ⟨hbC,hbI⟩ := freshInterval_geometry hb
  obtain ⟨R,hRc,hRm,hMap,hRt,hRw,hEq⟩ :=
    exists_piece_clock hsv htw (haC.mono hSub) hbC (haI.mono hSub) hbI hMatch.1
  have hp : p∈Icc s v := ⟨hsp.le,hpq.le.trans hqv⟩
  have hq : q∈Icc s v := ⟨hsp.le.trans hpq.le,hqv⟩
  have hSub' : Icc p q⊆Icc s v := Icc_subset_Icc hsp.le hqv
  have hxy := hRm hp hq hpq
  have hSubB : Icc (R p) (R q)⊆Icc t w := Icc_subset_Icc (hMap hp).1 (hMap hq).2
  have hTy : t≤R q := (hMap hq).1
  have hTq : Icc t (R q)⊆Icc t w := Icc_subset_Icc_right (hMap hq).2
  refine ⟨R p,R q,⟨hxy,hSubB.trans hb.2.1,fun x hx=>hb.2.2 x (hSubB hx)⟩,
    piece_eq_of_clock hsv (haC.mono hSub) hbC hRc hRm hMap hEq hpq hSub',?_⟩
  rw [earlier_eq_union (hTq.trans hb.2.1) (hbC.mono hTq) hTy]
  refine union_subset (hOld.trans hOD) ?_
  rintro _ ⟨x,hx,rfl⟩
  have hRI : x∈Icc (R s) (R q) := by rwa [hRt]
  obtain ⟨y,hy,hey⟩ := intermediate_value_Icc (hsp.le.trans hpq.le)
    (hRc.mono (Icc_subset_Icc_right hqv)) hRI
  rw [←hey,←hEq y (Icc_subset_Icc_right hqv hy)]
  exact haD (mem_image_of_mem _ (hSub (Icc_subset_Icc_right hqv hy)))

end IGBlueprint.Lib.N27_5ConfinedCover

#print axioms IGBlueprint.Lib.N27_5ConfinedCover.confinedHelper_subarc
