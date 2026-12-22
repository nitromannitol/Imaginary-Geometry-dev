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

end IGBlueprint
