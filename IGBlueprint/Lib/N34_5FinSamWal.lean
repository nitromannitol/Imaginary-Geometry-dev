import IGBlueprint.Lib.N34_5FinSamPin
import IGBlueprint.Lib.N34_5FinDefs
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N29_7FinRec

/-!
# Node 34.5, step `SameStep`: the two walls are determined by the two rays

`wls_eq`: the pair of the grounded first ray and its companion depends on the relative index of the two sequences only.
`rel_index`: this index is `-d`, from the disks of the future (`Geo.one`, `Geo.many`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d n : ℤ}

theorem wls_eq {E E' : PlaneRay} (h : Nice E) (a b : ℤ) :
    wls (E.addIndex a).sequence (E'.addIndex b).sequence = (E.sequence, (E'.addIndex (b - a)).sequence) := by
  refine Prod.ext (N29_7Fin.ground_sequence h a) ?_
  show Ray.addIndex _ (Ray.groundIndex _) = _
  rw [N29_7Fin.groundIndex_sequence h, PlaneTurn.sequence_addIndex (E'.addIndex b), PlaneTurn.addIndex_addIndex, sub_eq_add_neg]

theorem sheet_pos {E : PlaneRay} (h : Nice E) (p : Seed) (θ : ℝ) (n j : ℤ) :
    (sheets p θ (E.addIndex n).sequence j).pos = line E (n + j) :=
  N29_1.logLine_pos (logProps h).toTipProps n j ⊤ rfl p θ

theorem gap_eq {E E' : ℂ → PlaneRay} (h : Nice (E v)) (h' : Nice (E' v)) (n : ℤ) :
    let b := incidentPair k ((E v).sequence, ((E' v).addIndex n).sequence) .right
    b.1.gapRegion b.2 = Gp E E' v n := by
  have h1 := sheet_pos h' (Seed.flow k 0 0) (-π / 2) n 0
  have h2 := sheet_pos h (Seed.flow k 0 0) (π / 2) 0 0
  rw [N26_1Fin.addIndex_zero] at h2
  rw [add_zero] at h1 h2
  show upSet (sheets _ _ _ 0).pos ∩ downSet (sheets _ _ _ 0).pos = _
  rw [h1, h2]
  rfl

/-- **The relative index of the walls.** -/
theorem rel_index (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) {c : Contour} (F : Full e e' S c c.through) (hv : v ∈ S)
    (hd : Alt (e v) (e' v) d) {w : Walls} (hw : w = ((e v).sequence, ((e' v).addIndex n).sequence))
    (h1 : k ≤ 2 → c.singleDisk k w v) (h2 : 2 < k → c.onDisks k w v .right) {l : Lens} (hl : l.atWalls k w .right) :
    n = -d := by
  have hg : (incidentPair k w .right).1.gapRegion (incidentPair k w .right).2 = Gp e e' v n := by
    rw [hw]; exact gap_eq (W.nL v hv) (W.nR v hv) n
  have hC : IsComp (Gp e e' v n) (points l.dom) := hg ▸ hl.1.2.1
  have hne : (Gp e e' v n).Nonempty := hC.imp fun _ h => h.1
  rcases le_or_gt k 2 with hk | hk
  · refine pin_comp W hv hd hC ?_
    have h3 := ((h1 hk).2 l hl).1
    have h4 : points (l.window v) = (fun x => x + v) '' (Complex.exp '' points l.dom) := by
      show interior ((fun x => x + v) '' (Complex.exp '' points l.dom)) = _
      refine IsOpen.interior_eq ((Homeomorph.addRight v).isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen))
    have h5 : points (l.window v) = Rt e e' d v := by
      rw [h3]; exact (sideStep k e e' S W hD c _ F v hv d hd).2.1
    have h6 : Rt e e' d v = (fun x => x + v) '' (Complex.exp '' Bd e e' d v (-d + 1)) := by
      rw [← image_comp]
      unfold Rt Bd
      rw [show (0 : ℤ) + 1 - d = -d + 1 by ring, show (0 : ℤ) + 1 = -d + 1 + d by ring]
      rfl
    have h7 : Complex.exp '' points l.dom = Complex.exp '' Bd e e' d v (-d + 1) :=
      (add_left_injective v).image_injective (h4.symm.trans (h5.trans h6))
    rw [h7]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨p + turn (-1), ?_, exp_turn _ _⟩
      have := (bd_shift W hv (d := d) (-1)).2 hp
      rwa [show -d + 1 + -1 = -d by ring] at this
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p + turn 1, (bd_shift W hv (d := d) 1).2 hp, exp_turn _ _⟩
  · refine pin_inj W hv hd hne fun p hp q hq hpq => ?_
    have h3 := (h2 hk).1
    refine h3.injOn (hg ▸ hp) (hg ▸ hq) ?_
    show Complex.exp p + v = Complex.exp q + v
    rw [hpq]

end IGBlueprint.Lib.N34_5Fin
