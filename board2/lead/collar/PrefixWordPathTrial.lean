import IGBlueprint.Lib.N4_1PrefixWord
import InteractingSLE.Spec.Sec5.StagedNodeClause
import InteractingSLE.Spec.Sec2.Assembly2Cont

/-! The image evolution indexed by the retained original labels is an
evolution for the actual finite prefix word, including its endpoint
state and continuation condition. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal ENNReal
open InteractingSLE Sec2
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

variable {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length) (g : ℝ → ℝ)

theorem prefixWord_coordinates :
    let u := prefixWord w hL hR g
    let eL := Fin.cast (prefixWord_left_length (w:=w) (hL:=hL) (hR:=hR) (g:=g))
    let eR := Fin.cast (prefixWord_right_length (w:=w) (hL:=hL) (hR:=hR) (g:=g))
    u.xL=(fun i => g (w.xL (Fin.castLE hL (eL i)))) ∧
    u.xR=(fun i => g (w.xR (Fin.castLE hR (eR i)))) ∧
    u.ρL=(fun i => w.ρL (Fin.castLE hL (eL i))) ∧
    u.ρR=(fun i => w.ρR (Fin.castLE hR (eR i))) := by
  intro u eL eR
  refine ⟨?_,?_,?_,?_⟩ <;> funext i
  · exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
  · exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
  · have h := congrArg Prod.snd (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
    exact h
  · have h := congrArg Prod.snd (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
    exact h

theorem prefixWord_path {q : ℝ} {W B : ℝ≥0 → ℝ} {VL : Fin nL → ℝ≥0 → ℝ}
    {VR : Fin nR → ℝ≥0 → ℝ} {T : ℝ≥0∞}
    (hp : IsSLEPathUpTo q (fun i => g (w.xL (Fin.castLE hL i))) (fun i => g (w.xR (Fin.castLE hR i)))
      (w.ρL ∘ Fin.castLE hL) (w.ρR ∘ Fin.castLE hR) W VL VR B T) :
    let u := prefixWord w hL hR g
    let eL := Fin.cast (prefixWord_left_length (w:=w) (hL:=hL) (hR:=hR) (g:=g))
    let eR := Fin.cast (prefixWord_right_length (w:=w) (hL:=hL) (hR:=hR) (g:=g))
    IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR W (fun i => VL (eL i)) (fun i => VR (eR i)) B T := by
  intro u eL eR
  obtain ⟨hxL,hxR,hρL,hρR⟩ := prefixWord_coordinates hL hR g
  rw [hxL,hxR,hρL,hρR]
  exact Sec5.CrossCond.StagedNode.isSLEPathUpTo_cast (prefixWord_left_length (w:=w) (hL:=hL) (hR:=hR) (g:=g)).symm
    (prefixWord_right_length (w:=w) (hL:=hL) (hR:=hR) (g:=g)).symm hp

theorem goodWord_cast {a b c d : ℕ} (hL : a=b) (hR : c=d)
    (ρL vL : Fin a → ℝ) (ρR vR : Fin c → ℝ) :
    Assembly2.GoodWord ρL ρR (vL,vR) ↔
    Assembly2.GoodWord (ρL ∘ Fin.cast hL.symm) (ρR ∘ Fin.cast hR.symm)
      (vL ∘ Fin.cast hL.symm,vR ∘ Fin.cast hR.symm) := by
  subst b d
  rfl

theorem threshold_cast {a b c d : ℕ} (hL : a=b) (hR : c=d)
    (ρL vL : Fin a → ℝ) (ρR vR : Fin c → ℝ) (W : ℝ) :
    ForceWord.ThresholdCondition ρL ρR W vL vR ↔
      ForceWord.ThresholdCondition (ρL ∘ Fin.cast hL.symm) (ρR ∘ Fin.cast hR.symm)
        W (vL ∘ Fin.cast hL.symm) (vR ∘ Fin.cast hR.symm) := by
  subst b d
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.prefixWord_path
#print axioms IGBlueprint.Lib.N4_1.goodWord_cast
#print axioms IGBlueprint.Lib.N4_1.threshold_cast
