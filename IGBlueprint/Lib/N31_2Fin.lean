import IGBlueprint.Lib.Stm31_2
import IGBlueprint.Lib.N31_2FinAsm
import IGBlueprint.Lib.N31_2FinNet
import IGBlueprint.Lib.N31_2FinRec
import IGBlueprint.Lib.N31_2FinCopy
import IGBlueprint.Lib.N31_2FinEnd

/-!
# Node 31.2, "Escape and terminal IV 1.8"

`n31_2_of`: the frozen statement of 31.2 from the frozen statements of 31.1 and 30.5. Of 31.1 only the first conclusion (finite
nets in the plane) is used (`escape_of`, `n31_2_of_nets`); 30.5 is used for the second clause of 31.2 only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint

/-- **The first clause of 31.2** from the finite nets in the plane. -/
theorem escape_of (h31 : PlaneNets31_1) (U : Window) (m : ℂ → ℝ) (k : ℝ) (hU : properMean U m) (hk : flowing k)
    (z : ℂ) (hz : z ∈ points U) (θ : ℝ) :
    ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k), Ray.escapes U z x.1 :=
  clause_one netStep recruitStep copyStep finishStep h31 U m k hU hk z hz θ

/-- 31.2 from the first conclusion of 31.1 and the frozen 30.5. -/
theorem n31_2_of_nets (h31 : PlaneNets31_1) (h30 : Frozen30_5) : IGBlueprint.Lib.Stm.n31_2 :=
  n31_2_of_steps netStep recruitStep copyStep finishStep h31 h30

/-- **The frozen statement of 31.2 from the frozen statements of 31.1 and 30.5.** -/
theorem n31_2_of
    (h31_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
      (_hs : SameField b k P z (fun _ => θ) h γ) (_hz : range z = dyadicSeeds b.U),
      (b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)) ∧
      ∀ o s, 0 < s → insideCompactly (ballWin o (6*s)) b.U →
        ∀ᵐ x ∂P, finiteExits b.U z (γ x) o s)
    (h30_5 : ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
      {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
      (_hr : r.legal P) (_he : r.escapes P), r.terminal P) :
    (∀ (U : Window) m k, properMean U m → flowing k →
      ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k),
          Ray.escapes U z x.1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
      (r : SurveyRun d l Ω), d.b.U ≠ ⊤ → d.ordinary → r.legal P → r.terminal P :=
  n31_2_of_nets (fun P b k θ z h γ hs hz => (h31_1 P b k θ z h γ hs hz).1) h30_5

end IGBlueprint.Lib.N31_2Fin
