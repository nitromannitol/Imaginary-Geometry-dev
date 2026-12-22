import IGBlueprint.S29PhaseData
import IGBlueprint.RegularStarts
import IGBlueprint.Lib.N29_16Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.16. A section change may depend on the observed field.
The independent draw is Haar on the indicated closed subgroup. -/
theorem n29_16 (p : Seed) (b : Background) (u : ℂ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hw : Complex.exp u ∈ points b.U) :
    let P := period p.q
    (∃! μ, HaarPhases P p.r μ) ∧
    (∀ μ, HaarPhases P p.r μ → PhaseRule b p u μ) ∧
    (p.A = p.σ → p.r = 2*P ∧ PhaseRule b p u (Measure.dirac 0)) ∧
    (p.A = -p.σ/2 → p.r = P/2 ∧ generatedPhases p.r P = {0} ∧
      ∀ v, ∀ᵐ h ∂b.law, ¬(offGraph b p u v h).startsTogether (offGraph b p u (v+p.r) h)) ∧
    ((¬∃ q : ℚ, p.r/P = q) →
      HaarPhases P p.r (uniformHeight P) ∧
      let ν := (uniformHeight p.r).map (modHeight P)
      ν.map (fun v => modHeight P (v+p.r)) ≠ ν ∧
        (∫ v, cis (fullTurn*v/P) ∂ν) =
          (cis (fullTurn*p.r/P)-1)/((fullTurn*p.r/P : ℝ)*Complex.I)) := by
  exact Lib.N29_16Fin.n29_16 p b u hp hk hb h₀ hw

end IGBlueprint
