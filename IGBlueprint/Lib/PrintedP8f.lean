import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.RayFamilies
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# IG IV, Theorem 1.7: after the lines have met the law is one Gaussian

Statements only, nothing proved. Plain GFF (`Seed.flow κ 0 0`), `0 < κ < 4`, two lines from two
different interior points, `η₁` stopped at `τ`, all of `η₂`. On the event that `τ = 0` or that the
stopped `η₁` meets `η₂`, the field given the two lines has one conditional mean, a measurable
function of the record `H`, and no mixture over multiples of `2πχ`.

* `OneGaussianDomainStmt`: simply connected proper domain.
* `OneGaussianPlaneStmt`: the whole plane, field known modulo `2πχ`. The last part of
  `PlaneModPLawStmt` is the same under the premise that the event has full probability.
* `SecondLineDomainStmt`, `SecondLinePlaneStmt`: the one input which the proof needs and which is not
  in the library. Given all of `η₂`, the line `η₁` up to its exit of the component `U` of the
  complement of `η₂` that holds `z₁` is a flow line (`RaySample`) of a field on `U`.

**Less than the print.** As in the other statements on two interior lines: the domain contains `0`,
the lines do not start at `0`, the values on a line are stated arc by arc modulo `2πχ` (so the
constant on a line is written as `0`: `offLine` takes its own integer on each arc), and `z₁ ≠ z₂`.
Domains which are not simply connected are left out.

**The input says less than "the conditional field".** The boundary values of the field on `U` are only
said to be some harmonic function `m`, which may depend on `η₂`. In the plane version the winding
integers of `η₁` are counted from the first winding integer of `η₂`, because the field is known only modulo `2πχ`.

**Version 2.** In version 1 the line `η₁` was stopped at, and read with, `exhauster (around (otherSide ..) z₁)`.
`exhauster` is one `Classical.epsilon` per window, and here the window depends on `η₂`: nothing relates the
choices for different `η₂`, so the measurability of the reading of `η₁`, and with it the kernel `Q₀`, could
not be proved. Now one sequence `W y` of windows which exhausts the other side is part of the statement
(existence), and both sides are stopped at `W y n` and read there. `OneGaussianDomainStmt` and
`OneGaussianPlaneStmt` are unchanged. `SecondLinePlaneStmt` is in its own file (`PrintedP8fPlane`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- 1.7, simply connected proper domain: one Gaussian once the lines have met. -/
def OneGaussianDomainStmt : Prop :=
  ∀ (b : Background) (κ : ℝ) (u₁ u₂ : ℂ) (θ₁ θ₂ : ℝ)
    (hκ : 0 < κ) (hk : κ < 4) (hb : b.fits (Seed.flow κ 0 0)) (hU : b.U ≠ ⊤)
    (hsc : IsSimplyConnected (points b.U))
    (h₀ : 0 ∈ points b.U) (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (hne : Complex.exp u₁ ≠ Complex.exp u₂),
    let p := Seed.flow κ 0 0
    ∃ F₁ F₂ : Fld b.U → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      OffGraph b p u₁ (θ₁ * p.σ) F₁ ∧ OffGraph b p u₂ (θ₂ * p.σ) F₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
        IsProbabilityMeasure P → HasLawOn P h b.law →
        let a₁ := fun x => F₁ (h x)
        let a₂ := fun x => F₂ (h x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          let met := fun x => τ x = 0 ∨
            (offSet (offStopped (a₁ x) (τ x)) ∩ offWhole (a₂ x).sample).Nonempty
          AEMeasurable H P ∧
          ∃ M : (ℚ → Option Curve) × Curve → Fld b.U, Measurable M ∧
            (∀ᵐ x ∂P, met x →
              offOuter b.U b.m (K (H x)) (M (H x)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) (θ₁ * p.σ) 0 (K (H x)) (M (H x)) ∧
              offLine p (a₂ x) (Ici 0) (θ₂ * p.σ) 0 (K (H x)) (M (H x))) ∧
            ∀ φ : Test b.U, ∀ᵐ x ∂P, met x →
              condExp (readSigma P H) P (fun x => cis (h x φ)) x =
                charGaussian (M (H x) φ) (greenCov (points b.U \ K (H x)) φ φ)

/-- 1.7, the whole plane modulo `2πχ`: one Gaussian once the lines have met. -/
def OneGaussianPlaneStmt : Prop :=
  ∀ (κ : ℝ) (u₁ u₂ : ℂ) (θ₁ θ₂ : ℝ) (hκ : 0 < κ) (hk : κ < 4)
    (hne : Complex.exp u₁ ≠ Complex.exp u₂),
    let p := Seed.flow κ 0 0
    let b := Background.plane (period κ)
    ∃ F₁ F₂ : Fld b.U → OffRay,
      OffGraph b p u₁ (θ₁ * p.σ) F₁ ∧ OffGraph b p u₂ (θ₂ * p.σ) F₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
        IsProbabilityMeasure P → HasLawOn P g b.law →
        let a₁ := fun x => F₁ (g x)
        let a₂ := fun x => F₂ (g x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          let met := fun x => τ x = 0 ∨
            (offSet (offStopped (a₁ x) (τ x)) ∩ offWhole (a₂ x).sample).Nonempty
          AEMeasurable H P ∧
          ∃ M : (ℚ → Option Curve) × Curve → Fld b.U, Measurable M ∧
            (∀ᵐ x ∂P, met x →
              offOuter b.U b.m (K (H x)) (M (H x)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) (θ₁ * p.σ) 0 (K (H x)) (M (H x)) ∧
              offLine p (a₂ x) (Ici 0) (θ₂ * p.σ) 0 (K (H x)) (M (H x))) ∧
            ∀ φ : Test b.U, resonant (period κ) φ → ∀ᵐ x ∂P, met x →
              condExp (readSigma P H) P (fun x => cis (g x φ)) x =
                charGaussian (M (H x) φ) (greenCov (points b.U \ K (H x)) φ φ)

/-! ## The input -/

/-- The component of the complement of the line recorded by `e` which holds `z`. -/
def otherSide (D : Window) (z : ℂ) (e : OpenPath) : Window :=
  win (connectedComponentIn (points D \ closure (⋃ i, (e i).finiteTrace)) z)

/-- A line from `z` in `D`, stopped at the exits of the windows `W n`, and then its paths and winding
integers at those exits. No window is chosen here. -/
def cutReading (D : Window) (z : ℂ) (W : ℕ → Window) (a : Ray) : OpenPath × (ℕ → ℤ) :=
  let c : Ray := fun n => Ray.stop (around D z) (W n) a
  (fun n => ((c n).exitPath (W n)).map (translate z), fun n => (c n).index ((c n).exitTime (W n)))

/-- `W y` exhausts the side of the line `y` which holds `z`, seen from `z`. -/
def SideExhausts (D : Window) (z : ℂ) (W : OpenPath → ℕ → Window) : Prop :=
  ∀ y, z ∈ points (otherSide D z y) → Exhausts (around (otherSide D z y) z) (W y)

/-- Given `η₂`, the line `η₁` up to its exit of the other side is a flow line there. -/
def SecondLineDomainStmt : Prop :=
  ∀ (b : Background) (κ θ₁ θ₂ : ℝ) (z₁ z₂ : ℂ),
    0 < κ → κ < 4 → b.fits (Seed.flow κ 0 0) → b.U ≠ ⊤ → IsSimplyConnected (points b.U) →
    z₁ ∈ points b.U → z₂ ∈ points b.U → z₁ ≠ z₂ →
    ∃ W : OpenPath → ℕ → Window, SideExhausts b.U z₁ W ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b (Seed.flow κ 0 0) P ![z₁, z₂] ![θ₁, θ₂] h γ →
      let e := fun x => Ray.geometry b.U z₂ (γ x 1)
      let R := fun x => cutReading b.U z₁ (W (e x)) (γ x 0)
      AEMeasurable e P ∧ AEMeasurable R P ∧
      ∃ Q₀ : Kernel OpenPath (OpenPath × (ℕ → ℤ)), IsMarkovKernel Q₀ ∧
        P.map (fun x => (e x, R x)) = (P.map e).compProd Q₀ ∧
        ∀ᵐ y ∂P.map e, z₁ ∈ points (otherSide b.U z₁ y) →
          ∃ m : ℂ → ℝ,
            let bU := Background.proper (otherSide b.U z₁ y) m
            bU.fits (Seed.flow κ 0 0) ∧
            ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (h' : Ω' → Fld bU.U)
              (γ' : Ω' → Ray), IsProbabilityMeasure Q ∧ HasLawOn Q h' bU.law ∧
                RaySample bU (Seed.flow κ 0 0) Q z₁ θ₁ h' γ' ∧
                Q₀ y = Q.map (fun x => cutReading bU.U z₁ (W y) (γ' x))

end IGBlueprint.PrintedIV
