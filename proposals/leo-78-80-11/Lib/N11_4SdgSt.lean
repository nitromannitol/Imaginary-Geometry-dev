import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N7_3FinNext

/-! # Node 11.4, the walk side: the cursors of `Runs` have the state `St`

`runs_st`: every cursor which a pass can reach is in the state `St`, for some field. The step is the one of `N7_3Fin.st_step`, for any stage which fits. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor} {a : Stage}

/-- One whole stroke. -/
theorem st_next (hS : St k s u h c) (hF : Fit s c.w a) (hlt : a.life < ⊤) : St k s u h (nextC k c a) := by
  obtain ⟨x, hX, hw, ho⟩ := hF.stop_at hlt
  have ho' := ho hS.ord
  have hg : Hgt k s u (c.chart ∘ a.zipChart a.life.toNNReal) ((a.reword c.w a.life.toNNReal).heights k) := by
    rw [hw]
    exact hX.hgt hS.ord hS.trav hS.hgt hF.thin
  have hrel : FRel k s (c.chart ∘ a.zipChart a.life.toNNReal) h (a.active k c.h a.life.toNNReal) :=
    FRel.comp (f := c.chart) (ζ := a.zipChart a.life.toNNReal) hS.trav.emb hX.emb hS.rel
      (hX.frel c.h) fun y hy => hS.trav.of_opp (hX.emb.maps (realPt_mem y)) hy
  exact ⟨hS.trav.comp hX.trav hF.simple, hg, ho', hrel, rfl⟩

/-- One connector. -/
theorem st_conn (hk : ordinary k) (hS : St k s u h c) (hr : ¬c.w.ready) (hE : c.w.sites s ∩ s.ray ≠ ∅) : St k s u h (c.connect k s) := by
  have h1 : ¬isLast k s c := by unfold isLast; rw [ite_eq_right hr]; exact hE
  have h2 := (st_step hk hS (fun h => absurd h hr) h1).1
  have e : c.step k s = c.connect k s := by
    unfold Cursor.step
    rw [hS.run]; simp only [Bool.false_eq_true, ite_false, hr]
  rwa [e] at h2

/-- **Every cursor of `Runs` has the state `St`.** -/
theorem runs_st (hk : ordinary k) (hu : u.valid) (H : Runs k s u c) : ∃ h, St k s u h c := by
  induction H with
  | zero h => exact ⟨h, st_begin hu⟩
  | act c a _ _ _ hF hl _ _ ih => obtain ⟨h, hS⟩ := ih; exact ⟨h, st_next hS hF hl⟩
  | conn c _ hr hE ih => obtain ⟨h, hS⟩ := ih; exact ⟨h, st_conn hk hS hr hE⟩

end IGBlueprint.Lib.N11_4Sdg
