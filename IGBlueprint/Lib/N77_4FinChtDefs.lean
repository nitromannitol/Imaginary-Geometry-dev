import IGBlueprint.PlaneGrowth
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Node 77.4, the conformal chart of the annulus between two filled stubs: words and steps

The steps (planar coordinates, `M` is the outer stub seen in the disc which parametrizes the outside of the inner one):

* `StepNorm`: a simply connected region which is invariant under `period` is a strip or a half-plane, with the same translation;
* `StepCover`: the logarithmic cover `cov M` of the disc without `M` is connected and simply connected;
* `StepBand`: it is a strip;
* `StepEnds`: the left end of the strip goes to the circle, the right end to `M`;
* `StepSide`: a holomorphic map of a half-disc into the disc, which goes to the circle at the flat side, has a limit at the centre;
* `StepLight`: a holomorphic function on a half-disc which is constant on the flat side is constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### The words -/

def innerFill (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerFill (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ

def openStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m}
def closedStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 m}

noncomputable def period : ℂ := (fullTurn : ℂ) * Complex.I

/-- A conformal chart. `turn` fixes the direction of the angle. -/
structure StubChart (A D : Curve) (m : ℝ) (φ : ℂ → Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn φ (closedStrip m)
  periodic : ∀ z, φ (z + period) = φ z
  onto : φ '' openStrip m = (innerFill A ∪ outerFill D)ᶜ
  deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, φ z = φ w → ∃ k : ℤ, w = z + (k : ℂ) * period
  left : φ '' {z | z.re = 0} = frontier (innerFill A)
  right : φ '' {z | z.re = m} = frontier (outerFill D)
  light : ∀ p, IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p})
  holo : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => value (φ w)) z
  turn : ∃ Θ : ℂ → ℝ, ContinuousOn Θ (openStrip m) ∧
    (∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) ∧
    (∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)

/-- The statement to prove. -/
def Goal : Prop :=
  ∀ (A D : Curve), Disjoint (innerFill A) (outerFill D) →
    A.start = pt 0 → A.finish ≠ pt 0 → D.finish = pole → D.start ≠ pole →
    ∃ (m : ℝ) (φ : ℂ → Sph), StubChart A D m φ

/-! ### Planar words -/

theorem period_re : period.re = 0 := by simp [period]

theorem period_im : period.im = 2 * π := by simp [period, fullTurn]

theorem period_ne : period ≠ 0 := fun h => by
  have := congrArg Complex.im h
  rw [period_im] at this
  simp [Real.pi_ne_zero] at this

theorem exp_period : Complex.exp period = 1 := by
  rw [period, fullTurn]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- Compatible with the translation by `period`. -/
def Equiv' (G : ℂ → ℂ) (Q : Set ℂ) : Prop := ∀ z ∈ Q, G (z + period) = G z + period

def rightHalf : Set ℂ := {z | 0 < z.re}
def leftHalf : Set ℂ := {z | z.re < 0}

/-- The outer stub seen in the disc. -/
structure Good (M : Set ℂ) : Prop where
  cpt : IsCompact M
  conn : IsPreconnected M
  zero : (0 : ℂ) ∈ M
  nontriv : M.Nontrivial
  sub : M ⊆ Metric.ball 0 1
  compl : IsPreconnected (Metric.ball (0 : ℂ) 1 \ M)

/-- The logarithmic cover of the disc without `M`. -/
def cov (M : Set ℂ) : Set ℂ := {w | 0 < w.re ∧ Complex.exp (-w) ∉ M}

def halfDisk (σ : ℝ) (x : ℂ) (r : ℝ) : Set ℂ := {z | z ∈ Metric.ball x r ∧ 0 < σ * (z.re - x.re)}

/-! ### The steps -/

def StepNorm : Prop :=
  ∀ W : Set ℂ, IsOpen W → IsConnected W → IsSimplyConnected W → W ≠ univ → (∀ w, w + period ∈ W ↔ w ∈ W) →
    ∃ (Q : Set ℂ) (G : ℂ → ℂ), IsConformalBijection G Q W ∧ Equiv' G Q ∧
      ((∃ m : ℝ, 0 < m ∧ Q = openStrip m) ∨ Q = rightHalf ∨ Q = leftHalf)

def StepCover : Prop :=
  ∀ M : Set ℂ, Good M → IsOpen (cov M) ∧ IsConnected (cov M) ∧ IsSimplyConnected (cov M)

def StepBand : Prop :=
  ∀ M : Set ℂ, Good M → ∃ (m : ℝ) (G : ℂ → ℂ), 0 < m ∧ IsConformalBijection G (openStrip m) (cov M) ∧
    Equiv' G (openStrip m)

def StepEnds : Prop :=
  ∀ (M : Set ℂ) (m : ℝ) (G : ℂ → ℂ), Good M → 0 < m → IsConformalBijection G (openStrip m) (cov M) →
    Equiv' G (openStrip m) →
    (∀ r < (1 : ℝ), ∃ δ > 0, ∀ z ∈ openStrip m, z.re < δ → r < ‖Complex.exp (-G z)‖) ∧
    (∀ O : Set ℂ, IsOpen O → M ⊆ O → ∃ δ > 0, ∀ z ∈ openStrip m, m - δ < z.re → Complex.exp (-G z) ∈ O)

def StepSide : Prop :=
  ∀ (σ : ℝ) (x : ℂ) (r : ℝ) (g : ℂ → ℂ), (σ = 1 ∨ σ = -1) → 0 < r → DifferentiableOn ℂ g (halfDisk σ x r) →
    MapsTo g (halfDisk σ x r) (Metric.ball 0 1) →
    (∀ ρ < (1 : ℝ), ∃ δ > 0, ∀ z ∈ halfDisk σ x r, σ * (z.re - x.re) < δ → ρ < ‖g z‖) →
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ Tendsto g (𝓝[halfDisk σ x r] x) (𝓝 ξ)

def StepLight : Prop :=
  ∀ (σ : ℝ) (x : ℂ) (r : ℝ) (f : ℂ → ℂ) (c : ℂ), (σ = 1 ∨ σ = -1) → 0 < r →
    DifferentiableOn ℂ f (halfDisk σ x r) →
    ContinuousOn f {z | z ∈ Metric.ball x r ∧ 0 ≤ σ * (z.re - x.re)} →
    (∀ z ∈ Metric.ball x r, z.re = x.re → f z = c) → ∀ z ∈ halfDisk σ x r, f z = c

end IGBlueprint.Lib.N77_4Cht
