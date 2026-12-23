import IGBlueprint.Lib.N37_4FinBnkC
import IGBlueprint.Lib.N37_4FinGrpSh
import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N37_4FinGrpLcs
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 37.4: the open parts of `BankPath`

`viewChange` is proved (N37_4FinBnkC). Open are the following parts. They do not depend on each other; a part `... → ...` may use its hypotheses.

Radial, one driver (deterministic):
* `HoldFlow`: a driver close to a constant sends a compact set off the radius to the point opposite to the tip.
* `TipOnce`: a new interior tip has one preimage. `RadiusStep`: at the first exit the radius goes to the tip inside of the ball.
Radial, laws:
* `NeverStep`: the radial path misses a compact set off the radius. `Approach`: it comes close to the target before it meets a set which does not
  separate. `MissStep`: both together, it misses each set which does not separate.
Plane:
* `OrbitStep`: a shift of the field off the past makes the later ray miss a window. `FreeLater`: a free position stays free for a short time.
* `CutStep`: the shift is cut off in the window; this gives the twin of `AwayTwin`.
* `TwinRead` (N37_4FinBnkA): the reading of the twins.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N22_1Fin (slide dirFld)

/-- **The hold.** The compact set `K` is off the radius to `cis w`. A driver which stays close to `w` for a long time does not visit `K`, and after
this time `K` is seen close to `- cis w`. -/
def HoldFlow : Prop := ∀ (w : ℝ) (K : Set ℂ), IsCompact K → K ⊆ closure D → (∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * cis w ∉ K) →
  ∀ η > 0, ∃ L₀ : ℝ≥0, ∀ L ≥ L₀, ∃ ε > 0, ∀ W : Angle, AllGen W → (∀ t ≤ L, |W t - w| ≤ ε) →
    (∀ t ≤ L, radialTip W t ∉ K) ∧ ∀ y ∈ closure D, radialInv W L y ∈ K → ‖y + cis w‖ < η

/-- **P'1.** The radial path misses a compact set off the radius for all times. -/
def NeverBack : Prop := ∀ q ρ μ w x : ℝ, flowing q → -2 < ρ → x ∈ Ioo (0 : ℝ) (2 * π) → ∀ K : Set ℂ, IsCompact K → K ⊆ closure D →
  (∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * cis w ∉ K) → 0 < OneRadial q ρ μ w x {r | ∀ t, r.tip t ∉ K}

def NeverStep : Prop := HoldFlow → NeverBack

/-- **A new interior tip has one preimage on the circle.** -/
def TipOnce : Prop := ∀ W : Angle, AllGen W → ∀ S : ℝ≥0, radialTip W S ∈ D → (∀ t < S, radialTip W t ≠ radialTip W S) →
  ∀ u ∈ circle, radialInv W S u = radialTip W S → u = cis (W S)

/-- **P'2.** When the tip comes to the ball of radius `ε` for the first time, the radius to the tip is the image of a path in the closed ball. -/
def RadiusOut : Prop := ∀ W : Angle, AllGen W → ∀ (S : ℝ≥0) (ε : ℝ), 0 < ε → ε < 1 → ‖radialTip W S‖ = ε → (∀ t < S, ε < ‖radialTip W t‖) →
  ∀ s ∈ Icc (0 : ℝ) 1, ‖radialInv W S ((s : ℂ) * cis (W S))‖ ≤ ε

def RadiusStep : Prop := TipOnce → RadiusOut

/-- The set `K` does not separate the start `cis w` from the target `0`. -/
def Opn (K : Set ℂ) (w : ℝ) : Prop := ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = cis w ∧ γ 1 = 0 ∧ cis w ∉ K ∧ ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ D ∧ γ t ∉ K

/-- **P'3, first half.** The path comes close to the target before it meets `K`. -/
def Approach : Prop := ∀ q ρ μ w x : ℝ, flowing q → -2 < ρ → x ∈ Ioo (0 : ℝ) (2 * π) → ∀ K : Set ℂ, IsCompact K → K ⊆ closure D → Opn K w →
  ∀ ε ∈ Ioo (0 : ℝ) 1, 0 < OneRadial q ρ μ w x {r | ∃ S : ℝ≥0, ‖r.tip S‖ = ε ∧ (∀ t < S, ε < ‖r.tip t‖) ∧ ∀ t ≤ S, r.tip t ∉ K}

/-- **P'3.** The radial path misses each compact set which does not separate. -/
def RadialMiss : Prop := ∀ q ρ μ w x : ℝ, flowing q → -2 < ρ → x ∈ Ioo (0 : ℝ) (2 * π) → ∀ K : Set ℂ, IsCompact K → K ⊆ closure D → Opn K w →
  0 < OneRadial q ρ μ w x {r | ∀ t, r.tip t ∉ K}

def MissStep : Prop := NeverBack → RadiusOut → Approach → RadialMiss

/-- **P'4.** For almost every plane field: if the ray is free at a rational time, a shift of the field off the past makes the later ray miss the window. -/
def PlaneMiss : Prop := ∀ (p : Seed) (F : WPField p.r → PlaneRay), p.good → flowing p.q → PlaneVersion p F → ∀ (s : ℚ) (i : Finset (ℕ × ℕ)),
  ∀ᵐ y ∂wpField p.r, (F y).η s ∉ closure (points (cw i)) → Free (F y) s (cw i) → ∃ c ∈ ixIn ((F y).exterior s),
    (∀ t ≤ (s : ℝ), (F (slide (dirFld ⊤ (sm c) 1) y)).η t = (F y).η t) ∧ ∀ t > (s : ℝ), (F (slide (dirFld ⊤ (sm c) 1) y)).η t ∉ closure (points (cw i))

def OrbitStep : Prop := RadialMiss → PlaneMiss

/-- **A free position stays free for a short time**, if it is visited for the first time. -/
def FreeLater : Prop := ∀ e : PlaneRay, e.generated → ∀ (T : ℝ) (V : Window), Bornology.IsBounded (points V) → e.η T ≠ 0 →
  e.η T ∉ closure (points V) → (∀ u < T, e.η u ≠ e.η T) → Free e T V →
    ∃ δ > 0, ∀ s ∈ Ioo T (T + δ), Free e s V ∧ ∀ u ∈ Icc T s, e.η u ∉ closure (points V)

/-- **P'5.** The shift is cut off in the window: a new twin whose first ray does not come back. -/
def CutStep : Prop := PlaneMiss → FreeLater → AwayTwin

/-- **`BankPath` from the open parts.** -/
theorem bankPath_of (h1 : HoldFlow) (h2 : NeverStep) (h3 : TipOnce) (h4 : RadiusStep) (h5 : Approach) (h6 : MissStep) (h7 : OrbitStep)
    (h8 : FreeLater) (h9 : CutStep) (h10 : TwinRead) : BankPath :=
  bankPath_from viewChange (h9 (h7 (h6 (h2 h1) (h4 h3) h5)) h8) h10 faceStep passStep measStep fieldStep (localStep passStep)

end IGBlueprint.Lib.N37_4Fin
