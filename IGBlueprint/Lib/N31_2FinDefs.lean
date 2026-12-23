import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.2: the separate steps

Statements of the steps, each a `def … : Prop`. The rays of the angle `0` from the dyadic points of the plane are the
functions `L w = ln F 0 w g` of one plane field `g` (node 28.4). A proper domain is seen from the seed, so the seed is `0`.

* `NetStep`: the first conclusion of 31.1 gives finite nets: the rays from the dyadic points of a disc are joined, inside the
  disc of twice the radius, to finitely many of them (`Nets`).
* `RecruitStep`: in every time interval the ray from `0` merges for ever with a ray from a dyadic point that has stayed near
  (`Recruits`).
* `CopyStep`: up to the exit from the level `n` of the exhaustion the ray in the domain is the ray from `0` of a plane field in a
  given set of full measure, and for all `n` the dyadic rays near a fixed disc are the same up to their exit from it.
* `FinishStep`: deterministic. Infinitely many passages would give two passages with a common last arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (posAt)
open IGBlueprint.Lib.N31_1Fin (Joined)

/-- The dyadic points of the plane. -/
def dy : Set ℂ := dyadicSeeds ⊤

/-- The first conclusion of the frozen 31.1. -/
def PlaneNets31_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U)
    (γ : Ω → ℕ → Ray), SameField b k P z (fun _ => θ) h γ → range z = dyadicSeeds b.U →
    b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)

/-- The paths from the dyadic points of a disc are joined to finitely many of them in the disc of twice the radius. -/
def Nets (L : ℂ → ℝ → ℂ) : Prop :=
  ∀ (o : ℂ) (s : ℝ), 0 < s → ∃ J : Set ℂ, J.Finite ∧ J ⊆ dy ∩ ball o (2 * s) ∧
    ∀ w ∈ dy ∩ ball o s, ∃ j ∈ J, Joined (L w) (L j) (ball o (2 * s))

/-- In every time interval the path from `0` merges for ever with a path from a dyadic point that has stayed near. -/
def Recruits (L : ℂ → ℝ → ℂ) : Prop :=
  ∀ a b, a < b → ∀ ε > 0, ∃ w ∈ dy, ∃ s ∈ Ioo a b, ∃ t, Mat (L 0) (L w) s t ∧ ∀ r ≤ t, L w r ∈ ball (L 0 a) ε

/-- No arc of the path is in its past. -/
def Fwd (x : ℝ → ℂ) : Prop := ∀ a b, a < b → ¬ x '' Icc a b ⊆ x '' Iic a

/-- The properties of the plane rays which are used. -/
structure Fit (L : ℂ → ℝ → ℂ) : Prop where
  ridge : ∀ w ∈ dy, Ridge (L w) w
  fwd : Fwd (L 0)
  nets : Nets L
  recruits : Recruits L

/-- The path `x` leaves the disc, and `y` agrees with it up to this exit. -/
def SameTill (x y : ℝ → ℂ) (o : ℂ) (R : ℝ) : Prop :=
  ∃ T, dist (x T) o = R ∧ (∀ t < T, x t ∈ ball o R) ∧ ∀ t ≤ T, x t = y t

/-- **Step 1: finite nets.** -/
def NetStep : Prop :=
  PlaneNets31_1 → ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ᵐ g ∂plaw (sd k), Nets fun w => ln F 0 w g

/-- **Step 2: merging with dyadic rays in every time interval.** -/
def RecruitStep : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ᵐ g ∂plaw (sd k), Recruits fun w => ln F 0 w g

/-- **Step 3: the ray in a proper domain is a plane ray up to each level.** -/
def CopyStep : Prop :=
  ∀ {k : ℝ}, flowing k → PlaneGraph (sd k) → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) U →
    ∀ Q : Set PlaneField, (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ᵐ x ∂maximal (sd k) U m, ∃ g₀ ∈ Q, ∀ n, ∃ g ∈ Q,
        (∀ t ≤ Ray.endTime U x.1 n, posAt U x.1 t = ln F 0 0 g t) ∧
        ∀ w ∈ dy ∩ ball o (2 * s), SameTill (ln F 0 w g) (ln F 0 w g₀) o (4 * s)

/-- **Step 4: finitely many passages.** `y` is the path, `T n` are the exits from the levels. -/
def FinishStep : Prop :=
  ∀ (y : ℝ → ℂ) (T : ℕ → ℝ) (o : ℂ) (s : ℝ) (L₀ : ℂ → ℝ → ℂ), 0 < s → Monotone T → Fit L₀ →
    (∀ n, ∃ L, Fit L ∧ (∀ t ≤ T n, y t = L 0 t) ∧ ∀ w ∈ dy ∩ ball o (2 * s), SameTill (L w) (L₀ w) o (4 * s)) →
    (∀ᶠ n in atTop, y (T n) ∉ ball o (4 * s)) →
    ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → y t ∉ ball o s

end IGBlueprint.Lib.N31_2Fin
