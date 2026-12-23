import IGBlueprint.Lib.N77_2FinOne
import IGBlueprint.Lib.N29_8PropDet
import IGBlueprint.Lib.N29_8PropCross
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N3_2

/-!
# Node 77.2: the laws in the lenses which are not scaled

The laws and the independence of `pairComponents'` concern scaled lenses. Every incident lens has a scaled chart with the same component,
the traversals differ by a dilation, and the chordal law does not depend on the scale.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin

theorem dil_entry (l : Lens) (r : ℝ) : (dil l r).entry = l.entry := by
  show (dil l r).chart (pt 0) = l.chart (pt 0)
  rw [dil_pt,mul_zero]

/-- Crossings do not see the scale. -/
theorem crosses_dil {l : Lens} {r : ℝ} {q : Curve} (h : (dil l r).crosses q) : l.crosses q := by
  unfold Lens.crosses at h ⊢
  rw [dil_entry] at h
  exact h

/-- **The traversal in the chart of another scale.** -/
theorem trav_dil {l : Lens} (hv : l.valid) {r : ℝ} (hr : 0 < r) {q : Curve} (hq : l.crosses q) :
    ((dil l r).traversal q).map (dilation r) = l.traversal q := by
  have hv' := valid_dil hr hv
  have htr : (q.between l.entry l.exit).trace ⊆ closure l.room := by rw [hq.2.1]; exact inter_subset_right
  have hc := N61_1.continuous_dilation hr.ne'
  have e : (dil l r).traversal q = (q.between l.entry l.exit).map (InverseOn (dil l r).chart (closure half)) := by
    unfold Lens.traversal
    rw [dil_entry]; rfl
  rw [e,N60_4Fin.map_comp ((N29_8Prop.continuousOn_inverse hv').mono htr) hc.continuousOn]
  refine N60_4Fin.map_congr fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := hv'.2.2.2.1.surjOn (show x ∈ closure (dil l r).room from htr hx)
  rw [Function.comp_apply,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy]
  exact (N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn (PocketExist.mapsTo_dil_closure hr hy)).symm

/-- The chordal law with the two weights at the seed does not depend on the scale. -/
theorem adj_scale {k : ℝ} (hk : 0 < k) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (chordal k (.adjacent a b)).map (fun A => A.map (dilation r)) = chordal k (.adjacent a b) := by
  have h1 := N61_1.chordal_wdil' (w := .adjacent a b) hk (N3_2.ordered_adj a b) hr
  have h2 : N61_1.wdil r (.adjacent a b) = .adjacent a b := by simp [N61_1.wdil,Word.adjacent]
  rw [h2] at h1
  exact h1.symm

variable {p : PairParameters} {A : Curve} {M : Measure Curve}

/-- The laws of `pairComponents'` hold for all incident lenses. -/
theorem laws_all (hk : 0 < p.q) [IsProbabilityMeasure M] (h : pairComponents' p A M) :
    (∀ l : Lens, l.incident (heldLift' A) ((heldLift' A).translate 1) →
      HasLawOn M (fun B => l.traversal (relativeLift (heldLift' A) B).packedLine) (chordal p.q p.word)) ∧
    AcrossLenses M (fun l => l.incident (heldLift' A) ((heldLift' A).translate 1))
      fun l B => l.traversal (relativeLift (heldLift' A) B).packedLine := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨-,h1,h2,h3⟩ := h
  set a := heldLift' A
  have ha := (cuts_of_ordered hB₀).1.line
  have ha1 := proper_deck ha 1
  have key (l : Lens) (hl : l.incident a (a.translate 1)) : ∃ r : ℝ, 0 < r ∧ (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled} := by
    obtain ⟨r,hr,hs⟩ := N29_8Prop.exists_scale (exists_walls (a := a) (c := a.translate 1) ha ha1 hl.1 hl.2.2).1
    exact ⟨r,hr,incident_dil hr hl,hs⟩
  have hae (l : Lens) (hl : l.incident a (a.translate 1)) {r : ℝ} (hr : 0 < r)
      (hd : (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled}) :
      (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =ᵐ[M]
        fun B => l.traversal (relativeLift a B).packedLine := by
    filter_upwards [h3] with B hB
    exact trav_dil hl.1 hr (crosses_dil (hB.2.1 _ hd))
  constructor
  · intro l hl
    obtain ⟨r,hr,hd⟩ := key l hl
    obtain ⟨h4,h5⟩ := h1 _ hd
    have hm := N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')
    refine ⟨(hm.comp_aemeasurable h4).congr (hae l hl hr hd),?_⟩
    rw [←Measure.map_congr (hae l hl hr hd)]
    have h6 : M.map (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =
        (M.map fun B => (dil l r).traversal (relativeLift a B).packedLine).map fun X => X.map (dilation r) :=
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h4).symm
    rw [h6,h5]
    exact adj_scale hk _ _ hr
  · intro n l hl hi
    choose r hr hd using fun i => key (l i) (hl i)
    have h4 := h2 n (fun i => dil (l i) (r i)) hd hi
    have h5 := h4.comp (fun i (X : Curve) => X.map (dilation (r i))) fun i => N61_1.measurable_cmap (N61_1.continuous_dilation (hr i).ne')
    exact h5.congr fun i => hae (l i) (hl i) (hr i) (hd i)

end IGBlueprint.Lib.N77_2Fin
