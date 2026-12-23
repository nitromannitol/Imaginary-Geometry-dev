import IGBlueprint.S64TurnData
import IGBlueprint.S62ChordsData
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N51_1FinKrnOne
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N60_1FinDefs

/-!
# Node 64.3: the statement, and the steps

Inputs used: 35.3, 60.1, 25.6 (a ray in a constant field does not end at the pole), and from 57.2 only the first stems of the
banks at the root (`RootStem`). 49.2, 51.1 as statements and 63.7 are not used.

The proof. `d` is the fusion of the branch to `u`. Its unsigned field has a constant boundary value, given the cut. The root ray lands (43.2),
at a point `x` outside of any null set prescribed by the cut. The set of `x` which the chart sends to the boundary or to the tip is null.
* `LocalStep`: the root ray, seen through the chart and the exchange, is the parent ray up to a time before its end, if its landing point is in
  the half-plane.
* `AngleStep`: a ray is determined by the field with its angle; this removes the change by one period.
* `FibreStep`: a property which holds for almost every unsigned field, with the cut held fixed, holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (rootRay intrinsic firstLanding)
export IGBlueprint.Fusion (before outerCollar exposedShore)
export IGBlueprint (radialComparisons)
export IGBlueprint (rootBanks)
export IGBlueprint.Lib.N56_9Fin (geometricBanks)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N43_2Fin (Lands R25.Repaired25_6)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N51_1Fin.Krn (tt)

/-! ### The statement -/

section Rep

/-- **64.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList) (θ : ℝ)
    (_hK : narrow K) (_hw : w.branching K) (_hz : range z ⊆ H) (_ht : θ ∈ strictAngles),
    ∀ᵐ g ∂w.field K, ∀ i,
      let d := fusedAt K w g (z i)
      firstLanding d θ ∧ ∀ s : Side, firstLanding d (s.θ+π)

end Rep

/-! ### The part of 57.2 which is used -/

/-- **The first stems of the banks at the root** (last clause of `earlyBanks` in 57.2, at the target `i`). -/
def RootStem : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ᵐ g ∂(s.rootWord K).field K, ∀ t : Side,
  ((geometricBanks K (s.rootWord K) Complex.I g t).map (coverOut Complex.I)).through (frontier half) =
    (outwardArrival K (s.rootWord K) Complex.I (t.θ+π) g).stem

theorem rootStem_of (h : N57_2Fin.Statement) : RootStem := fun K s hK => by
  have h1 := ((h K hK).1 s Complex.I (by show (0:ℝ) < Complex.I.im; simp)).1.1.2.2
  rw [show -Complex.I⁻¹ = Complex.I by rw [Complex.inv_I, neg_neg]] at h1
  exact h1.mono fun g hg => hg.2.2

/-! ### The steps for one ray -/

/-- The codes of the ray are read from the field, and the ray lands. -/
def Good (k θ : ℝ) (b : Steps) (v : ℂ) (h : HField) : Prop := Phys k θ b v h ∧ ∃ q ∈ frontier half, Lands k θ b v h q

/-- **A ray is determined by the field with its angle** (deterministic). -/
def AngleStep : Prop := ∀ (k θ θ' : ℝ) (b b' : Steps) (v : ℂ) (h h' : HField), flowing k → v ∈ H → Good k θ b v h → Good k θ' b' v h' →
  shift h (θ * chi k) = shift h' (θ' * chi k) → halfPath k θ b v h = halfPath k θ' b' v h'

/-- **A ray in a chart is the start of the ray**, if it ends in the half-plane. -/
def LocalStep : Prop := ∀ (k θ : ℝ) (b b₀ : Steps) (u v : ℂ) (f : SphereMap) (α : ℂ → ℝ), flowing k → b.valid → u ∈ H → v ∈ H →
  ContinuousOn f (closure half) → IsUniformization f half (f '' half) → f '' half ⊆ half → Lift H (localCoord f) α → f (pt u) = pt v →
    ∀ᵐ g ∂b.law, ∀ h, g = coordField hWin (localCoord f) α (chi k) h → Good k θ b₀ v h → f (halfPath k θ b u g).finish ∈ half →
      ∃ i, ((halfPath k θ b u g).map f).StrictPrefix (Ray.geometry hWin v (halfRay k θ b₀ v h) i)

/-- The root ray as a function of the side and the unsigned field. -/
def rootArr (K : ℝ) (s : Side) (θ : ℝ) (h : HField) : Arrival :=
  ⟨dual K,θ,StepConstant (s.rootHeight K-period (dual K)),Complex.I,shift h (-period (dual K))⟩

/-- **The root ray lands**, outside of a given null set. -/
def LandStep : Prop := R25.Repaired25_6 → ∀ (K : ℝ) (s : Side) (θ : ℝ), narrow K → ∀ A : Set ℝ, volume A = 0 →
  ∀ᵐ h ∂s.rootLaw K, let a := rootArr K s θ h
    a.regularHit ∧ a.x ∉ A ∧ a.stem.trace ⊆ closure half ∧ Good (dual K) θ a.b Complex.I a.h

/-- **The first stems of the banks are the root rays** of the two extreme angles. -/
def StemStep : Prop := RootStem → ∀ (K : ℝ) (s t : Side), narrow K → ∀ᵐ h ∂s.rootLaw K,
  ((rootBanks K s Complex.I h t).map (coverOut Complex.I)).through (frontier half) = (rootArr K s (t.θ+π) h).stem

/-! ### The steps for the fusion -/

/-- The chart into the outward half-plane, and the lift of its angle. -/
def outChart (d : Fusion) : SphereMap := exchange ∘ Fusion.chart d
def outLift (d : Fusion) (z : ℂ) : ℝ := tt (Fusion.r d).W (Fusion.time d) z + 2 * (localCoord (outChart d) z).arg

/-- **The unsigned field is a change of coordinates of the outward field** (deterministic). -/
def ChartStep : Prop := ∀ d : Fusion, Ck d.u (Fusion.r d).W (Fusion.time d) →
  ContinuousOn (Fusion.chart d) (closure half) ∧ Fusion.chart d '' half ⊆ half ∧ Fusion.chart d (pt Complex.I) = pt d.u ∧
  ContinuousOn (outChart d) (closure half) ∧ IsUniformization (outChart d) half (outChart d '' half) ∧ outChart d '' half ⊆ half ∧
    Lift H (localCoord (outChart d)) (outLift d) ∧ outChart d (pt Complex.I) = pt (-d.u⁻¹) ∧
    shift (Fusion.unsigned d) (-(π * chi (dual d.K))) = coordField hWin (localCoord (outChart d)) (outLift d) (chi (dual d.K)) (centeredOut (dual d.K) d.g)

/-- **Almost no boundary point goes to the boundary or to the tip** (deterministic). -/
def ShoreStep : Prop := ∀ (d : Fusion) (B : Set Candidate), Fusion.cell d ⊆ half → exposedShore d B →
  volume {x : ℝ | Fusion.chart d (realPt x) ∉ half \ {(Fusion.past d).finish}} = 0

/-- The two fields have the same cut. -/
def Same (d e : Fusion) : Prop := Ck d.u (Fusion.r d).W (Fusion.time d) ∧ Ck e.u (Fusion.r e).W (Fusion.time e) ∧ Fusion.past d = Fusion.past e ∧
  Fusion.side d = Fusion.side e ∧ Fusion.chart d = Fusion.chart e ∧ outLift d = outLift e

/-- **The cut is held fixed.** `E` is any property which holds almost surely. -/
def FibreStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ E p : HField → Prop, (∀ᵐ g ∂w.field K, E g) →
  NullMeasurableSet {g | p g} (w.field K) →
  (∀ g₀, E g₀ → ∀ᵐ U ∂(Fusion.side (fusedAt K w g₀ u)).rootLaw K, ∀ g, E g → Same (fusedAt K w g₀ u) (fusedAt K w g u) →
    Fusion.unsigned (fusedAt K w g u) = U → p g) → ∀ᵐ g ∂w.field K, p g

/-- The two clauses which compare the root ray with the cut and with the parent. -/
def Lies (d : Fusion) (θ : ℝ) : Prop :=
  let q := (rootRay d θ).stem.map (Fusion.chart d)
  let b := outwardArrival d.K d.w d.u θ d.g
  q.finish ∈ half \ {(Fusion.past d).finish} ∧ ∃ i, (q.map exchange).StrictPrefix (Ray.geometry hWin b.z b.ray i)

/-- **These clauses are measurable.** -/
def MeasStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (θ : ℝ), narrow K → w.branching K → ∀ u ∈ H, NullMeasurableSet {g | Lies (fusedAt K w g u) θ} (w.field K)

/-- **The parent ray is read from the field and lands.** -/
def ParentStep : Prop := ∀ (K : ℝ) (w : Word) (θ : ℝ), narrow K → w.branching K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
  Good (dual K) (θ - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)

/-- **The two clauses**, from the steps. -/
def LiesStep : Prop := R25.Repaired25_6 → Open35_3 → N60_1Fin.Statement → ∀ (K : ℝ) (w : Word) (θ : ℝ), narrow K → w.branching K → ∀ u ∈ H,
  ∀ᵐ g ∂w.field K, Lies (fusedAt K w g u) θ

end IGBlueprint.Lib.N64_3Fin
