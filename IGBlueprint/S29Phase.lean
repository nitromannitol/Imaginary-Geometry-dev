import IGBlueprint.RegularStarts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Representatives of real phases are in [0,P). -/
def modHeight (P x : ℝ) := x-P*⌊x/P⌋

def generatedPhases (P r : ℝ) :=
  Ico 0 P ∩ closure (range fun n : ℤ => modHeight P (n*r))

def HaarPhases (P r : ℝ) (μ : Measure ℝ) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ v ∂μ, v ∈ generatedPhases P r) ∧
  ∀ a ∈ generatedPhases P r, μ.map (fun v => modHeight P (v+a)) = μ

def uniformHeight (r : ℝ) := normalize (volume.restrict (Ico 0 r))

def PhaseRule (b : Background) (p : Seed) (u : ℂ) (μ : Measure ℝ) :=
  ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
    (∀ v, OffGraph b p u v (fun h => F (h,v))) ∧
    (∀ h v, F (h,v) = F (h,modHeight (period p.q) v)) ∧
    ∀ (j : Fld b.U → ℤ), Measurable j → ∀ v : ℝ,
      let experiment := fun (i : Fld b.U → ℤ) =>
        (b.law.prod μ).map (fun x => (x.1,F (x.1,v+x.2+i x.1*p.r)))
      experiment j = experiment (fun _ => 0)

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
  sorry

end IGBlueprint
