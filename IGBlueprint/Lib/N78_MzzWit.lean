import IGBlueprint.Lib.N78_MxvTop

/-!
# Node 78.1, `EventStep`: a witness by equations

`wit_iff`: for a pair with the logarithms `sm`, `sh` of its seeds, a trial is a witness of the field `h` if and only if it is a success in `G` and the record outside the lens, the
traversal of the lens and the two auxiliaries have the values of `(x, h)`. (`N78_Mxv.piece_witness` is one half.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Classical

namespace IGBlueprint.Lib.N78_Mzz
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxf (Witness lensAtSeed pointAtSeed)
open IGBlueprint.Lib.N78_Mxv

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {e : Exp} {j : Bool} {sm sh : ℂ} {δ : Decor} {u D : ℝ} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}

theorem wit_iff (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh) (hs : e.side false ≠ e.side true) :
    Witness p e δ u D j G x h x' γ ↔ (x', γ) ∈ G ∧ Succeeds e δ u D x' γ ∧ rec j sm x' = rec j sm x ∧
      trv sm (sj j x') = (two p j (near e j (!j)) sm sh (pr x j) h).1 ∧ aux e x' γ (!j) = (two p j (near e j (!j)) sm sh (pr x j) h).2.1 ∧
      aux e x' γ j = (two p j (near e j (!j)) sm sh (pr x j) h).2.2.1 := by
  have ho := good_lifts hG
  obtain ⟨-, l1, l2⟩ := logs_lens hG hL
  have el : lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm := by unfold lensAtSeed; rw [l1]
  constructor
  · rintro ⟨h1, h2, q1, c, t1, t2, t3⟩
    refine ⟨h1, h2, Prod.ext q1 (funext fun i => ?_), ?_, ?_, ?_⟩
    · show out sm (pr x' j, pr x' (!j)) i = out sm (pr x j, pr x (!j)) i
      rw [q1]
      by_cases hc : Same (pr x j) (denseSeq ℂ i) (denseSeq ℂ i) ∧ ¬ Same (pr x j) sm (denseSeq ℂ i)
      · unfold out
        rw [ite_eq_left hc, ite_eq_left hc]
        have g : gapLensProp (heldLift (pr x j)) (denseSeq ℂ i) (gapLens (heldLift (pr x j)) (denseSeq ℂ i)) := Classical.epsilon_spec (same_self.1 hc.1)
        refine c _ g.1 g.2.1 fun hd => hc.2 ((same_iff ho).2 ⟨((same_iff ho).1 hL.2.2).1, same_self.1 hc.1, ?_⟩)
        rw [hd, el]
      · unfold out
        rw [ite_eq_right hc, ite_eq_right hc]
    · show trv sm (pr x' j, pr x' (!j)) = graphPath p.q (movingWord p j) h
      rw [q1]
      rw [el] at t1
      exact t1
    · unfold lensAtSeed pointAtSeed at t2
      rw [l1] at t2; exact t2
    · unfold lensAtSeed pointAtSeed at t3
      rw [l2, ← flag_other hs] at t3; exact t3
  · rintro ⟨h1, h2, v1, t1, t2, t3⟩
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 v1
    have q1 : pr x' j = pr x j := q1
    have q2 : out sm (pr x' j, pr x' (!j)) = out sm (pr x j, pr x (!j)) := q2
    have t1 : trv sm (pr x' j, pr x' (!j)) = graphPath p.q (movingWord p j) h := t1
    rw [q1] at q2 t1
    refine ⟨h1, h2, q1, ?_, ?_, ?_, ?_⟩
    · intro l hl hsc hd
      rw [el] at hd
      exact (out_read ho q2.symm hl hsc hd).symm
    · rw [el]; exact t1
    · unfold lensAtSeed pointAtSeed
      rw [l1]; exact t2
    · unfold lensAtSeed pointAtSeed
      rw [l2, ← flag_other hs]; exact t3

end IGBlueprint.Lib.N78_Mzz
