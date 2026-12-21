import IGBlueprint.Lib.N24_3StrictAbsoluteExitLaw
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N20_0

variable {U : Window}
def strictExitStop (V : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  StrictPlaneRecordStop (J.map Prod.fst) PlaneRay.absolute τ ∧ ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V

def StrictExitPrescription (p : Seed) (m : ℂ → ℝ) (V : Window) (J : Measure (ExitPair U)) :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, strictExitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))

/-- A strict-stopping prescription gives the original compact-exit
prescription on the same measure. -/
theorem strictExitPrescription_original {p : Seed} {m : ℂ→ℝ} {V : Window}
    {J : Measure (ExitPair U)} (hJ : StrictExitPrescription p m V J) :
    ExitPrescription p m V J := by
  refine ⟨hJ.1,hJ.2.1,?_⟩
  intro τ hτ
  have hCont : ∀ᵐ x∂J,x.1∈planeCont :=
    hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  have hc : ∀ᵐ e∂J.map Prod.fst,e∈planeCont :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_planeCont).2 hCont
  exact hJ.2.2 τ ⟨strictAbsoluteRecordStop_of_recordStop hc hτ.1,hτ.2⟩

end IGBlueprint.Lib.N24_3
