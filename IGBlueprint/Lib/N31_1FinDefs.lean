import IGBlueprint.S31NetsData
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N31_1FinMStm
import IGBlueprint.Lib.N31_1FinN3Stm

/-!
# Node 31.1: the remaining pieces, statements

The rays of one angle `θ` from all seeds of the plane are the functions `ln F θ z h` of one plane field `h` (node 28.4).
`Joined x y S`: the two paths have a common terminal part, and both are in `S` before it.

* `LiftLaw` (N6): the exact law of the lifted field outside the ray from `0`, given the ray up to the capacity time `0`.
* `BankMean` (N8): in a window at a bank the mean minus the argument is `± lam k` up to `Im v`.
* `JoinedLaw` (T2): the joining events are measurable up to null sets, and invariant under translations and dilations.
* `CoreEst` (E): the ray from `0` is joined in a fixed disc to a ray from an `ε`-dense set, except with a probability
  smaller than every power of `ε`.
* `HubOfCore`, `NetsOfHub`, `ExitsOfHub` (N4): from the estimate to finite nets and finite exits in the plane.
* `ExitTransfer` (N5): the exits in a proper window are the exits of the rays of a plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Fin (Bk ph Ar)
open IGBlueprint.Lib.N21_2Fin (planeField)

/-- The two paths have a common terminal part, and both are in `S` before it. -/
def Joined (x y : ℝ → ℂ) (S : Set ℂ) : Prop :=
  ∃ s t, Mat x y s t ∧ (∀ r ≤ s, x r ∈ S) ∧ ∀ r ≤ t, y r ∈ S

/-- The lift of the plane field, seen from `0` at the angle `θ`, for the integer `n`. -/
def lft (k θ : ℝ) (n : ℤ) (h : PlaneField) : PlaneField :=
  shift (moveField ⊤ 0 (θ * (sd k).σ) h) (-(n : ℝ) * (sd k).r)

/-- **Piece N6: the law of the lifted field at the capacity time zero.** `J` is the integer for which the lifted ray is
aligned with the field, and `ν` is any conditional law of the field given the ray up to the time `0`. -/
def LiftLaw : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ θ : ℝ,
    ∃ J : PlaneField → ℤ, Measurable J ∧
      (∀ᵐ h ∂plaw (sd k), ((ray F θ 0 h).addIndex (J h)).aligned (sd k) (moveField ⊤ 0 (θ * (sd k).σ) h)) ∧
      ∀ ν : Kernel PlaneRay PlaneField, IsMarkovKernel ν →
        (plaw (sd k)).map (fun h => ((ray F θ 0 h).absolute 0, h)) =
          ((plaw (sd k)).map fun h => (ray F θ 0 h).absolute 0) ⊗ₘ ν →
        ∀ᵐ h₀ ∂plaw (sd k),
          let e := ray F θ 0 h₀
          let W := win (e.exterior 0)
          (ν (e.absolute 0)).map (fun h => restrictField W (lft k θ (J h) h)) =
            (gffLaw dWin ((e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C)).map (planeField W e (sd k) 0)

/-- **Piece N8: the mean in a window at a bank.** -/
def BankMean : Prop :=
  ∀ {k : ℝ}, flowing k → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ e : PlaneRay, N29_7Fin.Fine e →
    ∀ (d : Side) (y₀ a Λ : ℝ), 0 < a → Λ₀ ≤ Λ → Λ * a ≤ 1 → (∀ x : ℝ, |x| ≤ Λ * a → y₀ + x ∈ Bk d e 0) →
      let u := fun v : ℂ => e.extMean (sd k) 0 (ph e 0 y₀ (a * v)) - chi k * Ar e 0 y₀ (a * v) (a * v)
      Harmonic (halfDisk 4) u ∧ ∀ v ∈ halfDisk 4, |u v - d.sign * lam k| ≤ v.im

/-- **Piece T2: the joining events.** -/
def JoinedLaw : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ θ : ℝ,
    (∀ z w : ℂ, ∀ S : Set ℂ, IsClosed S →
      NullMeasurableSet {h | Joined (ln F θ z h) (ln F θ w h) S} (plaw (sd k))) ∧
    ∀ (x : ℂ) (c C : ℝ) (Y : ℕ → ℂ),
      plaw (sd k) {h | ∀ n, ¬ Joined (ln F θ x h) (ln F θ (x + Real.exp c * Y n) h) (closedBall x (Real.exp c * C))} =
        plaw (sd k) {h | ∀ n, ¬ Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C)}

/-- **The core estimate.** -/
def CoreEst : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ θ : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ Y : ℕ → ℂ,
      (∀ p ∈ closedBall (0 : ℂ) C, ∃ n, ‖Y n - p‖ ≤ ε) →
      plaw (sd k) {h | ∀ n, ¬ Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C)} ≤ ENNReal.ofReal (K * ε ^ A)

/-- The dyadic points of the level `l`. -/
def mesh (l : ℕ) : Set ℂ := {z | ∃ a b : ℤ, z = ((a : ℂ) + b * Complex.I) / 2 ^ l}

/-- Every late dyadic point is joined to a point of the level before it, in a small disc. -/
def HubAt (L : ℂ → ℝ → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ N : ℕ, ∃ l₀, ∀ l ≥ l₀, ∀ x ∈ mesh (l + 1), ‖x‖ ≤ N →
    ∃ y ∈ mesh l, Joined (L x) (L y) (closedBall x (ρ ^ l))

/-- The paths from the dyadic points are transient, and none passes through another seed. -/
structure Tame (L : ℂ → ℝ → ℂ) : Prop where
  ridge : ∀ l, ∀ z ∈ mesh l, Ridge (L z) z
  avoid : ∀ l, ∀ z ∈ mesh l, ∀ w ∈ mesh l, z ≠ w → ∀ s, L z s ≠ w

/-- `p` is the first exit of the path `x` from the disc. -/
def ExitOf (x : ℝ → ℂ) (o : ℂ) (r : ℝ) (p : ℂ) : Prop :=
  ∃ t, x t = p ∧ dist p o = r ∧ ∀ s < t, x s ∈ ball o r

/-- **Piece N4a: Borel-Cantelli over the dyadic points.** -/
def HubOfCore : Prop :=
  CoreEst → JoinedLaw → ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ θ : ℝ, ∀ᵐ h ∂plaw (sd k), HubAt fun z => ln F θ z h

/-- **Piece N4b: finite nets.** -/
def NetsOfHub : Prop :=
  ∀ L : ℂ → ℝ → ℂ, Tame L → HubAt L → ∀ (z : ℕ → ℂ) (γ : ℕ → Ray), range z = dyadicSeeds ⊤ →
    (∀ i, planeBranch (z i) (γ i) = crv (L (z i)) (z i)) → joiningNets z γ

/-- **Piece N4c: finite exits in the plane.** -/
def ExitsOfHub : Prop :=
  ∀ L : ℂ → ℝ → ℂ, Tame L → HubAt L → ∀ (o : ℂ) (s : ℝ), 0 < s →
    {p | ∃ l, ∃ z ∈ mesh l, z ∈ ball o (2 * s) ∧ ExitOf (L z) o (4 * s) p}.Finite

/-- **Piece N5: the exits are those of a plane field.** `Q` is any set of plane fields of full measure. -/
def ExitTransfer : Prop :=
  ∀ {k : ℝ}, flowing k → PlaneGraph (sd k) → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U)
      (γ : Ω → ℕ → Ray), SameField b k P z (fun _ => θ) h γ →
    ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) b.U →
    ∀ Q : Set PlaneField, (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ᵐ x ∂P, ∃ g ∈ Q, ∀ i, z i ∈ ball o (2 * s) →
        ∃ p, exitsAt b.U (z i) (γ x i) o (4 * s) p ∧ ExitOf (ln F θ (z i) g) o (4 * s) p

end IGBlueprint.Lib.N31_1Fin
