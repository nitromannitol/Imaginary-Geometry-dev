import IGBlueprint.S61JumpData
import IGBlueprint.Lib.N52_1FinDefs

/-!
# Node 61.4: the steps

Neither 47.2 nor 52.1 is used as a statement. A pinch of the two arms is a contact of two rays of angles `π/2` and `-π/2` in the
outward field. Near such a contact both rays are followed by the two lines of one gate pair of height below `2 λ'`, and the later
contacts of the gate lines are not seen from either side (step 1 of 52.1). The rest is potential theory.

`Polar D E`: a nonnegative harmonic function on `D` tends to infinity at the points of `E`.
`NullAt A E z`: a small connected set off `A` near `z` lies in one of two open sets from which `E` is polar.
`GermStep`: near a point of an arm in the half-plane the arm is the first visit of a ray.
`MeetStep`: the facts at a fresh contact of two such rays.
`SideStep`: from these facts to `NullAt`, except at contacts which are not limits of earlier points of the other set.
`AnalyticStep`, `BrownStep`: a polar set is not seen by holomorphic maps of a half disc, nor by Brownian motion.
`MoveStep`: `NullAt` is invariant under `z ↦ -1/z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

/-- From inside `D` the set `E` is polar. -/
def Polar (D E : Set ℂ) : Prop :=
  IsOpen D ∧ ∃ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v D ∧ (∀ w ∈ D, 0 ≤ v w) ∧ ∀ e ∈ E, Tendsto v (𝓝[D] e) atTop

/-- Near `z` the set `E` is polar from every side of `A`. -/
def NullAt (A E : Set ℂ) (z : ℂ) : Prop :=
  ∃ O ∈ 𝓝 z, ∃ D : Bool → Set ℂ, (∀ i, Polar (D i) (E ∩ O)) ∧
    ∀ M ⊆ O, IsPreconnected M → Disjoint M A → ∃ i, M ⊆ D i

/-- The ray of the half-plane from `z`, as a passage. -/
def rayAt (k : ℝ) (b : Steps) (z : ℂ) (θ : ℝ) (h : HField) (m : ℤ) : Passage :=
  Passage.fromRay hWin z (halfRay k θ b z h) (.flow k 0 0) θ m

/-- The facts at a contact which are used. -/
def Meet (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  ∃ e : Side, a.onSide b s t e ∧ ∀ δ > 0, Box k (fun g => {h | GateFine k e g h}) a b s t e δ

/-- Near `s` the passage `a` runs through the whole set `X`. -/
def Germ (a : Passage) (s : ℝ) (X : Set ℂ) : Prop :=
  (∃ N ∈ 𝓝 s, a.pos '' N ⊆ X) ∧ ∀ N ∈ 𝓝 s, ∃ O ∈ 𝓝 (a.pos s), X ∩ O ⊆ a.pos '' N

/-- **Step 1.** The strong form of `PieceStep` of 47.2, in the plane. -/
def GermStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℕ → ℂ) (d : Candidate), 4 < K → w.branching K → denseList hWin z → d.valid K w →
    ∀ᵐ g ∂w.field K, d.available K w g → ∃ o : Sph, (∀ s, (d.front K w g s).start = o) ∧ ∀ s, ∀ e ∈ H,
      pt e ∈ (d.front K w g s).trace → pt e ≠ o → ∃ i τ, e ≠ z i ∧
        let a := rayAt (dual K) (w.outerSteps K) (z i) s.θ (centeredOut (dual K) g) 0
        a.fresh τ ∧ a.pos τ = e ∧ Germ a τ (d.front K w g s).finiteTrace

/-- **Step 2.** -/
def MeetStep : Prop :=
  ∀ (k : ℝ) (b : Steps) (z z' : ℂ) (s : Side), flowing k → b.valid → z ∈ H → z' ∈ H → ∀ᵐ h ∂b.law, ∀ σ τ : ℝ,
    let a := rayAt k b z s.θ h
    let a' := rayAt k b z' s.opp.θ h
    (a 0).freshAt (a' 0) σ τ → (a 0).pos σ ∈ H → (a 0).pos σ ≠ z → (a 0).pos σ ≠ z' →
      ∃ m n : ℤ, Meet k (a m) (a' n) σ τ

/-- **Step 3.** -/
def SideStep : Prop :=
  ∀ (k : ℝ) (a b : Passage) (s t : ℝ) (X Y : Set ℂ), flowing k → Meet k a b s t → a.pos s = b.pos t →
    Germ a s X → Germ b t Y →
      (∃ ε > 0, ∀ r ∈ Ioo (s - ε) s, a.pos r ∉ Y) ∨ NullAt X (X ∩ Y) (a.pos s)

/-- **Step 4.** -/
def AnalyticStep : Prop :=
  ∀ (D E : Set ℂ), Polar D E → ∀ (x₀ r : ℝ) (q : ℂ → ℂ), 0 < r → DifferentiableOn ℂ q (H ∩ ball (x₀ : ℂ) r) →
    ContinuousOn q (Hc ∩ ball (x₀ : ℂ) r) → MapsTo q (H ∩ ball (x₀ : ℂ) r) D →
      volume {x : ℝ | |x - x₀| < r ∧ q x ∈ E} = 0

/-- **Step 5.** -/
def BrownStep : Prop :=
  ∀ (D E : Set ℂ), Polar D E → ∀ (z : ℂ) (e : Experiment) (B C : ℝ≥0 → e.space → ℝ), e.prob →
    IsBrownianReal B e.law → IsBrownianReal C e.law → IndepFun (fun x t => B t x) (fun x t => C t x) e.law →
      ∀ r : ℝ≥0, ∀ᵐ x ∂e.law, let p := fun t => z + ↑(B t x) + ↑(C t x) * Complex.I
        ∀ t > r, (∀ s ∈ Ico r t, p s ∈ D) → p t ∉ E

/-- **Step 6.** -/
def MoveStep : Prop :=
  ∀ (A E : Set ℂ) (z : ℂ), z ≠ 0 → NullAt A E z → NullAt ((fun w => -w⁻¹) ⁻¹' A) ((fun w => -w⁻¹) ⁻¹' E) (-z⁻¹)

end IGBlueprint.Lib.N61_4Fin
