import IGBlueprint.Lib.N28_2P3Ret
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_5FinHR

/-!
# Node 28.2, piece P3: the four remaining statements of the assembly

The clock of the ride and the measurability of the stop, the chart and the curve; each definition is the type of the
theorem named in its comment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_3K2 (GoodR)

/-- A reading of the curve in the half-plane is a landing reading of the ray. (`rides_tail`) -/
def RideGoal : Prop :=
  ∀ {e : PlaneRay} {T τ S ρ r k m : ℝ} {s : Side} {D : Set ℂ} {N : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ}
    {c : ℂ} {O : Window} {h : Fld O} (hg : e.geometricTo T) (hS : S ≤ T) (hτ : τ < S) (hr : r ∈ Ioo 0 fullTurn)
    (hN : N.valid) (hm : -2 < m) (hI : Inlay N (seen D (e.trace τ) (opn ρ r s e τ)) c G β)
    (hχ : ∀ z ∈ Hb N.outer, G z ≠ seat r ∧ phys (e.trace τ) (opn ρ r s e τ) (G z) = χ z)
    (hR : ReadsIn k m s N G χ α (tail (opn ρ r s e τ) e τ S) h),
    ∃ τ' ∈ Ioc τ S, LandRead k N s χ α h e.η τ τ'

/-- The exterior chart in the half-plane is measurable in the past. (`exists_phys`) -/
def PhysGoal : Prop :=
  ∀ {ρ r : ℝ} (hr : r ∈ Ioo 0 fullTurn) (s : Side) {D : Set ℂ} (hD : IsOpen D) {T : Set Rcd}
    (hT : ∀ y ∈ T, y ∈ GoodR ∧ y.2.geometricTo y.1),
    ∃ f : T × ℂ → ℂ, Measurable f ∧
      (∀ t : T, ∀ z ∈ Hp (opn ρ r s t.1.2 t.1.1), f (t, z) = phys (t.1.2.trace t.1.1) (opn ρ r s t.1.2 t.1.1) z) ∧
      MeasurableSet {q : T × ℂ | q.2 ∈ seen D (q.1.1.2.trace q.1.1.1) (opn ρ r s q.1.1.2 q.1.1.1)}

/-- The curve of the ray in the half-plane is measurable. (`aemeas_tail`) -/
def TailGoal : Prop :=
  ∀ {U V : Window} {p : Seed} {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ x ∂J, Adm p V x.1) {T : PlaneRay → ℝ} (hT : exitStop V J T) {r : ℝ} (hr : r ∈ Ioo 0 fullTurn) (s : Side),
    AEMeasurable (fun x : ExitPair U => tail (opn p.ρ r s x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V)) J

/-- The first return is a stop. (`ret_stop`) -/
def StopGoal : Prop :=
  ∀ {U V : Window} {p : Seed} {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ x ∂J, Adm p V x.1) (q q' : ℚ),
    exitStop V J (ret V q q')

/-- The four statements. -/
structure Rest : Prop where
  ride : RideGoal
  phys : PhysGoal
  tail : TailGoal
  stop : StopGoal

end IGBlueprint.Lib.N28_2P3
