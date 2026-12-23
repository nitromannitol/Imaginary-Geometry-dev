import IGBlueprint.Lib.N47_3FinAsm
import IGBlueprint.Lib.N47_3FinMea
import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N47_3FinEar
import IGBlueprint.Lib.N47_3FinJoi
import IGBlueprint.Lib.N47_3FinCnt
import IGBlueprint.Lib.N47_2Fin

/-!
# Node 47.3: continuations from late comparison tips

`n47_3_of`: the corrected node 47.3 from the statements of nodes 35.3 and 42.2, its only hypotheses. The one change against the text of the shared
main is in `retains`: the path of a program is simple unless it is one point (`Z.Nontrivial → Z.Simple` in place of `Z.Simple`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The steps, all proved. -/
theorem steps3 : Steps3 := ⟨measStep, retainStep, earlyStep, joinStep, contStep⟩

/-- **Node 47.3** (corrected), from the statements of nodes 35.3 and 42.2. -/
theorem statement (h35 : Open35_3) (h42 : Open42_2) : Statement := statement_of steps3 h35 h42 (N47_2Fin.n47_2_of h35 h42)

/-- **Node 47.3** (corrected), with the two hypotheses, 35.3 and 42.2, written out. -/
theorem n47_3_of
    (h35 : ∀ (K : ℝ) (w : Word), 4 < K → w.branching K → ∀ (U : Region) (x y : Sph) (f : SphereMap), StripChart f U x y →
      FieldGraph K w (graphPath K w) ∧
      (∀ u ∈ H, interiorGraph K w u ∧
        (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
          Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
          (K < 8 → r.fuses (w.circular K u)))) ∧
      (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
      ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
        ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u) ((targetBranch K w v h).map f) ((targetBranch K w u h).map f))
    (h42 : ∀ (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap) (x : ℝ) (u : BoundaryPlan), 4 < K → w.legal →
      StripChart f U a y → e ∈ frontier half → e ≠ pt 0 → (e ≠ pole ∨ x ≠ 0 → w.branching K) → u.strict → tipComparison K w e x u f)
    (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate) (A : Set HitProgram) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H)
    (hd : D.forProfile w u) (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w) (ha : A.Countable) (hp : ∀ p ∈ A, p.offered D) :
    comparisons K w u (radialComparisons K w u) ∧ tippedWords D K w u E A :=
  statement h35 h42 D K w u E A hK hw hu hd hc he ha hp

end IGBlueprint.Lib.N47_3Fin
