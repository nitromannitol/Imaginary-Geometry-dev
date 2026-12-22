import IGBlueprint.S22Data
import IGBlueprint.S23
import IGBlueprint.S22Data
import IGBlueprint.S24Data
import IGBlueprint.S25InteriorData
import IGBlueprint.S26Inverse
import IGBlueprint.Arrivals

/-! Node 27.1 (board draft, igc-c2): the exact frozen propositions of the declared inputs
22.1, 23.1, 24.3, 25.6 and 26.1, taken as explicit hypotheses of the conditional proof.
Each abbrev is the verbatim statement of the frozen theorem, universally closed. The root
`n27_1` instantiates them with the original declarations (see ROOT-PATCH.md). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Exact frozen proposition of `IGBlueprint.n22_1`. -/
abbrev H22 : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m)

/-- Exact frozen proposition of `IGBlueprint.n23_1`. -/
abbrev H23 : Prop :=
  ∀ (p : Seed), p.good → p.q < 4 →
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip

/-- Exact frozen proposition of `IGBlueprint.n24_3`. -/
abbrev H24 : Prop :=
  ∀ (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ), flowing k → c.good → properData c.U m →
    ∀ B, exitWindow B c.U → c.pair k m B ∧
      ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O

/-- Exact frozen proposition of `IGBlueprint.n25_6`. -/
abbrev H25 : Prop :=
  ∀ (k : ℝ), flowing k →
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed k z y.1 x s F α) ∧
        ∀ s F α, Aimed k z y.1 x s F α → terminalTest k d x α

/-- Exact frozen proposition of `IGBlueprint.n26_1`. -/
abbrev H26 : Prop :=
  ∀ (k : ℝ), flowing k → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i)))

/-- The statement of 27.1 at parameter k, for the root application. -/
abbrev Goal (k : ℝ) : Prop :=
  (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k

end IGBlueprint.Lib.N27_1
