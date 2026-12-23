import IGBlueprint.Lib.Steps79
import IGBlueprint.Lib.N80_3FinRibTrv
import IGBlueprint.Lib.N80_3FinRibRgt
import IGBlueprint.Lib.N80_3FinEdg

/-!
# Node 80.3, part `RibbonStep`: the assembly

`ribbon_of`: one probability from below for all cuts, from the parts `FieldStep`, `IdentStep`, `LandStep`, `TopStep` of step 1a of 79.1, the
lines of 79.1 (`linesGiven`) and a chart of the unit tube (`UnitTubeStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- The unit tube of slope `m` and half width `2 * η` has a chart and a word: the heights of the start of the path `j` on the left edge, one
constant on the right edge, weight 0 at the two sides. No cut occurs. -/
def UnitTubeStep : Prop := ∀ (p : PairParameters), p.good → ∀ (j : Bool) (m η c : ℝ), 0 < η → goal p c → ∃ T : N79_1Pos.Tube, UnitTube p j m η c T

/-- What the other parts of 79.1 supply. -/
def LinesStep : Prop := ∀ p : PairParameters, p.good → ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p

/-- **The uniform bound**, for all moduli from which the disk angle is known to be increasing along the outer edge. -/
theorem ribbon_of (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep) (hId : N79_1Pos.IdentStep) (hLa : N79_1Pos.LandStep) (hTop : N79_1Pos.TopStep)
    (hL : LinesStep) {p : PairParameters} (hp : p.good) {M : OuterObservation} (hM : M.good) (hm : M.matched p) {a b K η : ℝ} (m : Bool → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hE : ∀ I : AnnularCut, I.marked → a ≤ I.modulus → EdgeOrd I) :
    ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
      |I.driver| ≤ K → RibbonFits I m η → Sure p I ε := by
  by_cases hex : ∃ I₀, Cut p M a b K η m I₀
  swap
  · exact ⟨1, one_pos, fun I i1 i2 i3 i4 i5 i6 => (hex ⟨I, i1, i2, i3, i4, i5, i6⟩).elim⟩
  obtain ⟨I₀, h₀⟩ := hex
  choose c hc hcr using right_const hm
  choose T hT using fun j => hU p hp j (m j) η (c j) hη (hc j)
  have fit : ∀ I, Cut p M a b K η m I → ∀ j, (place I j (T j)).fits p I m η j := fun I hI j =>
    fits_place hη (ha.trans_le hI.size.1) hI.fits (hcr j I m η hI.out (hE I hI.marked hI.size.1) hI.fits) (hT j)
  obtain ⟨C, hC⟩ := hF p hp M hM hm a b K η m ha hab hη
  set t : Bool → ℝ≥0∞ := fun j => N79_1Pos.chance p I₀ m η j (place I₀ j (T j))
  have ht : ∀ j, t j ≠ 0 := fun j =>
    hLa p I₀ m η hp h₀.marked h₀.sep (h₀.out ▸ hm) hη h₀.fits j _ (fit I₀ h₀ j)
  have hC1 : ((C + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  refine ⟨(t false * t true) ^ 2 / ((C + 1 : ℝ≥0) : ℝ≥0∞),
    ENNReal.div_pos (pow_ne_zero 2 (mul_ne_zero (ht false) (ht true))) ENNReal.coe_ne_top, fun I i1 i2 i3 i4 i5 i6 => ?_⟩
  have hI : Cut p M a b K η m I := ⟨i1, i2, i3, i4, i5, i6⟩
  have hs := ha.trans_le i4.1
  obtain ⟨hexp, hlin, -, -, huni, -⟩ := hL p hp I i1 i2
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

/-- **`RibbonStep1`** (moduli at least 1, all that 80.3 uses). -/
theorem ribbonStep1 (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep) (hId : N79_1Pos.IdentStep) (hLa : N79_1Pos.LandStep)
    (hTop : N79_1Pos.TopStep) (hL : LinesStep) : RibbonStep1 := fun _ hp _ hM hm _ _ _ _ m ha hab hη =>
  ribbon_of hU hF hId hLa hTop hL hp hM hm m (by linarith) hab hη fun _ hI h => edgeOrd_of Edg.edgeStep hI (ha.trans h)

/-- `RibbonStep` itself, if the disk angle is increasing along the outer edge for the small moduli too. -/
theorem ribbonStep (hE : ∀ I : AnnularCut, I.marked → EdgeOrd I) (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep) (hId : N79_1Pos.IdentStep)
    (hLa : N79_1Pos.LandStep) (hTop : N79_1Pos.TopStep) (hL : LinesStep) : RibbonStep := fun _ hp _ hM hm _ _ _ _ m ha hab hη =>
  ribbon_of hU hF hId hLa hTop hL hp hM hm m ha hab hη fun I hI _ => hE I hI

end IGBlueprint.Lib.N80_3Fin
