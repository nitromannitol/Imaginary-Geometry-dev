import IGBlueprint.Lib.N29_10FinLen
import IGBlueprint.Lib.N29_10FinRun
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_5Closed

/-!
# Node 29.10: failure of the physical first and last endpoints

`errors`: for every conical pair of rays which touch themselves, almost surely both prescriptions fail in some lens, and the
second ray crosses that lens. `n29_10`: the frozen statement, without hypotheses. The reversal (76.6) and the law of the second
ray (29.8) are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib

/-- **Both errors occur almost surely.** -/
theorem errors {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ∀ e : Side, ∃ l : Lens, l.based p (θ 0) (γ x 0) ∧
      physicalError l (Ray.limitPath ⊤ 0 (γ x 0)) e ∧ l.crosses (sheets p (θ 1) (γ x 1) 0).packedLine :=
  ae_errors step_laced step_contact step_lens step_path (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk hc hg hd

/-- **Node 29.10.** -/
theorem n29_10 : Goal :=
  assembly step_laced step_contact step_lens step_path (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)

end IGBlueprint.Lib.N29_10Fin
