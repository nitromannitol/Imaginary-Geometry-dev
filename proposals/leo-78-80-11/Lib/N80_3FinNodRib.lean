import IGBlueprint.Lib.N80_3FinNodLin
import IGBlueprint.Lib.N80_3FinRdy

/-!
# Node 80.3: the ribbons with the three clauses of `linesGiven` which they use

`Used p I`: the experiment is a `twoGraphs`, both lines exist up to every level, graphs are unique. `usedStep_of`: this for every matched cut, from
the frozen text of 79.1, `ref_follows`, `line_reference_second` and `lines_nested`. `ribbonStep1_used`: `RibbonStep1` from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Nod

open IGBlueprint

/-- Three clauses of `linesGiven`. -/
def Used (p : PairParameters) (I : AnnularCut) : Prop :=
  I.twoGraphs p (I.experiment p) ∧ N79_1Pos.LinesExist p I ∧ ∀ᵐ h ∂I.gaussian p, ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B

def UsedStep : Prop := ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → Used p I

/-- Graphs are unique, from `lines_nested`. No match of the outer lines is needed. -/
theorem graphs_unique (hN : N79_1CmnInn.NestedLines) {p : PairParameters} (hp : p.good) {I : AnnularCut} (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B := by
  filter_upwards [hN p I hp hI hs false, hN p I hp hI hs true] with h h0 h1 s A B
  cases s
  exacts [graph_unique hI.2.2.2.1 h0, graph_unique hI.2.2.2.1 h1]

theorem usedStep_of (h79 : Open79_1) (hN : N79_1CmnInn.NestedLines) (hT : Fol.TipLine) (hS : type_of% @QLines.line_reference_second) : UsedStep :=
  fun p hp I hI hs hm => ⟨(h79 p I hp hI hs hm).1, linesExist_of hT hS hp hI hs, graphs_unique hN hp hI hs⟩

/-- **The uniform bound** (the proof of `ribbon_of` in `N80_3FinRibEnd`, with `Used` in place of `linesGiven`). -/
theorem ribbon_used (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep) (hId : N79_1Pos.IdentStep) (hLa : N79_1Pos.LandStep) (hTop : N79_1Pos.TopStep)
    (hL : UsedStep) {p : PairParameters} (hp : p.good) {M : OuterObservation} (hM : M.good) (hm : M.matched p) {a b K η : ℝ} (m : Bool → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) :
    ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
      |I.driver| ≤ K → RibbonFits I m η → Sure p I ε := by
  by_cases hex : ∃ I₀, Cut p M a b K η m I₀
  swap
  · exact ⟨1, one_pos, fun I i1 i2 i3 i4 i5 i6 => (hex ⟨I, i1, i2, i3, i4, i5, i6⟩).elim⟩
  obtain ⟨I₀, h₀⟩ := hex
  choose c hc hcr using right_const hm
  choose T hT using fun j => hU p hp j (m j) η (c j) hη (hc j)
  have fit : ∀ I, Cut p M a b K η m I → ∀ j, (place I j (T j)).fits p I m η j := fun I hI j =>
    fits_place hη (ha.trans_le hI.size.1) hI.fits (hcr j I m η hI.out (Rdy.edgeOrd hI.marked) hI.fits) (hT j)
  obtain ⟨C, hC⟩ := hF p hp M hM hm a b K η m ha hab hη
  set t : Bool → ℝ≥0∞ := fun j => N79_1Pos.chance p I₀ m η j (place I₀ j (T j))
  have ht : ∀ j, t j ≠ 0 := fun j =>
    hLa p I₀ m η hp h₀.marked h₀.sep (h₀.out ▸ hm) hη h₀.fits j _ (fit I₀ h₀ j)
  have hC1 : ((C + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  refine ⟨(t false * t true) ^ 2 / ((C + 1 : ℝ≥0) : ℝ≥0∞),
    ENNReal.div_pos (pow_ne_zero 2 (mul_ne_zero (ht false) (ht true))) ENNReal.coe_ne_top, fun I i1 i2 i3 i4 i5 i6 => ?_⟩
  have hI : Cut p M a b K η m I := ⟨i1, i2, i3, i4, i5, i6⟩
  have hs := ha.trans_le i4.1
  obtain ⟨hexp, hlin, huni⟩ := hL p hp I i1 i2 (i3 ▸ hm)
  obtain ⟨hmeas, hC'⟩ := hC I i1 i2 i3 i4 i5 i6 (fun j => place I j (T j)) (fit I hI)
  obtain ⟨G, g1, g2, g3⟩ := N79_1Pos.both_graphs hId hp i1 i2 (i3 ▸ hm) hlin hη i6 (T := fun j => place I j (T j)) (fit I hI) hmeas
    fun S hS => (hC' S hS).1
  have hle : ∀ j, t j ≤ N79_1Pos.chance p I m η j (place I j (T j)) := fun j =>
    chance_le (ha.trans_le h₀.size.1) hs j hp (hT j).1 (hT j).2.2.2.1 η
  refine ⟨G, g1, ?_, ?_⟩
  · refine ENNReal.div_le_of_le_mul' ?_
    refine (pow_le_pow_left₀ bot_le (mul_le_mul' (hle false) (hle true)) 2).trans (g2.trans ?_)
    gcongr
    simp
  · filter_upwards [g3, hexp.2, huni] with h h1 h2 h3 hG
    obtain ⟨A, B, hA, hA', hB, hB'⟩ := h1 hG
    have e1 := N79_1Pos.lineOrConst_eq h3 h2.1 hA'
    have e2 := N79_1Pos.lineOrConst_eq h3 h2.2 hB'
    rw [show I.experiment p h = (A, B) from Prod.ext e1 e2]
    exact hTop I m η i1 i2 hη i6 A B hA'.1 hB'.1 hA hB

/-- **`RibbonStep1`** (moduli at least 1). -/
theorem ribbonStep1_used (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep) (hId : N79_1Pos.IdentStep) (hLa : N79_1Pos.LandStep)
    (hTop : N79_1Pos.TopStep) (hL : UsedStep) : RibbonStep1 := fun _ hp _ hM hm _ _ _ _ m ha hab hη =>
  ribbon_used hU hF hId hLa hTop hL hp hM hm m (by linarith) hab hη

/-- **`UniqueStep`** from `lines_nested`. -/
theorem uniqueStep_of (hN : N79_1CmnInn.NestedLines) : Col.UniqueStep := fun p I hp hI hs _ => hN p I hp hI hs false

end IGBlueprint.Lib.N80_3Fin.Nod
