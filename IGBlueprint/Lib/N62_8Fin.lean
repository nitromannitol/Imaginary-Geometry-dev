import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N62_8FinPr
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N62_8FinDetMrg
import IGBlueprint.Lib.N62_8FinDetHgt
import IGBlueprint.Lib.N62_8FinDetTest
import IGBlueprint.Lib.N62_8FinDetAsmE

/-!
# Node 62.8: continuation along a forward receiving wall

The frozen statement, from the six steps `rigidStep`, `stageStepD`, `pairStepE`, `testStep`, `heightStep`, `mergeStepE`.
No open input is used; 59.1 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint

/-- **62.8.** -/
theorem n62_8 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage)
    (hf : SameField B k P z θ h γ) (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      let X := (Y x).X.path
      ∀ d : Receiver, ∀ q, -2 < q → d.meets a (Y x).w q →
        d.transports k (θ j) (h x) (Y x) →
        ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ realPt '' d.base →
          q < avoid k ∧ ∀ u ∈ b.I, b.localArc u →
            d.F (X.run t) = pt (b.pos u) → d.continues X b t u :=
  n62_8_of_stepsE (fun _ hk => rigidStep hk) (fun _ hk => stageStepD hk) (fun _ hk => pairStepE hk)
    (fun _ hk => testStep hk) (fun _ hk => heightStep hk) (fun _ hk => mergeStepE hk) B k P z θ h γ Y hf hy

end IGBlueprint.Lib.N62_8Fin
