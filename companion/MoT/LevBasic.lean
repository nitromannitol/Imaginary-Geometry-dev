import QuantumZipper.Proofs.Probability.BMExistence
import Mathlib

/-!
# Probabilistic words, part 1: processes, Brownian motion, Lévy and stable processes, point processes

Conventions.
* One-sided time is `ℝ≥0`, two-sided time is `ℝ`; a process is `X : T → Ω → E`. The law of a process is the law of `ω ↦ (t ↦ X t ω)`
  on the product σ-algebra; for right continuous or continuous paths this is the usual law. "Same law" is `IdentDistrib`.
* Properties of paths hold almost surely; nothing is asked of the probability space, in particular not completeness.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The path of a process. -/
def path {T E : Type*} (X : T → Ω → E) (ω : Ω) : T → E := fun t => X t ω

/-- A function as an element of the space of continuous paths (compact-open topology, Borel σ-algebra); junk: the zero path. -/
def toC {E : Type*} [TopologicalSpace E] [Zero E] (f : ℝ≥0 → E) : C(ℝ≥0, E) :=
  if h : Continuous f then ⟨f, h⟩ else 0

/-- Lebesgue measure on `[0,∞)` as a measure on `ℝ≥0`. -/
def leb : Measure ℝ≥0 := (volume.restrict (Ici (0 : ℝ))).map Real.toNNReal

/-! ## Planar Brownian motion with correlation -/

/-- Covariance of two-sided standard Brownian motion with value zero at time zero; equal to `min s t` for `s, t ≥ 0`. -/
def bmCov (s t : ℝ) : ℝ := (|s| + |t| - |t - s|) / 2

/-- Planar Brownian motion from the origin, both coordinates of variance rate `σ²` and with correlation `ρ`
(text §2.1: "equal positive coordinate variance rates and correlation `-1<ρ<1`"; paper, Theorem 1.9). `ι` reads the time set in `ℝ`. -/
structure IsPlanarBMOn {T : Type*} [TopologicalSpace T] (ι : T → ℝ) (σ ρ : ℝ) (Z : T → Ω → ℝ × ℝ) (P : Measure Ω) : Prop where
  gauss : IsGaussianProcess Z P
  mean₁ : ∀ t, ∫ ω, (Z t ω).1 ∂P = 0
  mean₂ : ∀ t, ∫ ω, (Z t ω).2 ∂P = 0
  cov₁₁ : ∀ s t, cov[fun ω => (Z s ω).1, fun ω => (Z t ω).1; P] = σ ^ 2 * bmCov (ι s) (ι t)
  cov₂₂ : ∀ s t, cov[fun ω => (Z s ω).2, fun ω => (Z t ω).2; P] = σ ^ 2 * bmCov (ι s) (ι t)
  cov₁₂ : ∀ s t, cov[fun ω => (Z s ω).1, fun ω => (Z t ω).2; P] = ρ * σ ^ 2 * bmCov (ι s) (ι t)
  cont : ∀ᵐ ω ∂P, Continuous (path Z ω)

/-- One-sided correlated planar Brownian motion. -/
abbrev IsPlanarBM (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (P : Measure Ω) : Prop := IsPlanarBMOn (fun t : ℝ≥0 => (t : ℝ)) σ ρ Z P

/-- Two-sided correlated planar Brownian motion, zero at time zero (the pair `(L,R)` of Theorem 1.9). -/
abbrev IsPlanarBM2 (σ ρ : ℝ) (Z : ℝ → Ω → ℝ × ℝ) (P : Measure Ω) : Prop := IsPlanarBMOn (fun t : ℝ => t) σ ρ Z P

/-! ## Lévy processes and stable processes -/

/-- Lévy process: starts at zero, independent and stationary increments, right continuous paths with left limits.
The time set is `ℝ≥0`, or `ℝ` for the process indexed by the whole line. -/
structure IsLevy {T E : Type*} [Preorder T] [Zero T] [Sub T] [TopologicalSpace T] [NormedAddCommGroup E] [MeasurableSpace E]
    (X : T → Ω → E) (P : Measure Ω) : Prop where
  meas : ∀ t, AEMeasurable (X t) P
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  indep : HasIndepIncrements X P
  stat : ∀ s t, s ≤ t → IdentDistrib (fun ω => X t ω - X s ω) (X (t - s)) P P
  cadlag : ∀ᵐ ω ∂P, IsCadlag (path X ω)

/-- The jump `ΔX_t = X_t - X_{t-}`; at time zero `X_{0-} = X_0`, so there is no jump. -/
def jump {T E : Type*} [LinearOrder T] [TopologicalSpace E] [Sub E] (x : T → E) (t : T) : E := x t - Function.leftLim x t

/-- Paper §1.4.2: "an `α`-stable process is a Lévy process with `t^{-1/α} X_t = X_1` in law for all `t > 0`". -/
structure IsStable (α : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop extends IsLevy X P where
  scale : ∀ t : ℝ≥0, 0 < t → IdentDistrib (fun ω => (t : ℝ) ^ (-1 / α) * X t ω) (X 1) P P

/-- Paper: "totally asymmetric if all of its jumps have the same sign", here upward; the zero process is excluded. -/
structure IsAsymStable (α : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop extends IsStable α X P where
  jumps : ∀ᵐ ω ∂P, ∀ t, 0 ≤ jump (path X ω) t
  nontriv : ¬ ∀ᵐ ω ∂P, X 1 ω = 0

/-- The spectrally positive strictly `p`-stable process of speed `c`: `E exp(-λ X_t) = exp(c t λ^p)`, `λ ≥ 0`
(text §27: "`E e^{-λX_t}=e^{tλ^p}`", there `c = 1`). For `1 < p < 2`. Equality forces integrability, the right side is not `0`. -/
structure IsPosStable (p c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop extends IsLevy X P where
  laplace : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l → ∫ ω, Real.exp (-l * X t ω) ∂P = Real.exp (c * t * l ^ p)

/-- Subordinator with exponent `c q^β`: Lévy, nondecreasing, `E exp(-q T_v) = exp(-c v q^β)`. For `0 < β ≤ 1`; for `β = 1`, `T_v = c v`. -/
structure IsStableSub (β c : ℝ) (T : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop extends IsLevy T P where
  mono : ∀ᵐ ω ∂P, Monotone (path T ω)
  laplace : ∀ (v : ℝ≥0) (q : ℝ), 0 ≤ q → ∫ ω, Real.exp (-q * T v ω) ∂P = Real.exp (-(c * v * q ^ β))

/-- Two independent spectrally positive strictly `p`-stable processes with the same law. -/
structure IsPosStablePair (p c : ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ) (P : Measure Ω) : Prop where
  fst : IsPosStable p c (fun t ω => (X t ω).1) P
  snd : IsPosStable p c (fun t ω => (X t ω).2) P
  indep : IndepFun (path fun t ω => (X t ω).1) (path fun t ω => (X t ω).2) P

/-- `c_p = p(p-1)/Γ(2-p)`: the jump measure of the process with `E e^{-λX_t}=e^{tλ^p}` is `c_p z^{-1-p} dz` on `z > 0`. -/
def cStable (p : ℝ) : ℝ := p * (p - 1) / Real.Gamma (2 - p)

/-! ## Filtrations -/

/-- `X` is a process with independent increments relative to `𝓕`: adapted, the increments after `t` are independent of `𝓕 t`,
and `𝓕` contains the (measurable) null sets: "the usual augmentation", possibly with more information in `𝓕`. -/
structure IsIncrFilt {E : Type*} [Sub E] [MeasurableSpace E] (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  adapted : ∀ t, Measurable[𝓕 t] (X t)
  indep : ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (t + u) ω - X t ω) MeasurableSpace.pi) P
  null : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A

/-! ## Poisson point processes -/

/-- `N` is a Poisson point process with intensity `M`: on disjoint sets of finite intensity the counts are independent Poisson
variables. For σ-finite `M` this determines the law of `N`. -/
structure IsPoisson {S : Type*} [MeasurableSpace S] (N : Ω → Measure S) (M : Measure S) (P : Measure Ω) : Prop where
  law : ∀ A, MeasurableSet A → M A ≠ ⊤ →
    HasLaw (fun ω => N ω A) ((poissonMeasure (M A).toNNReal).map fun k : ℕ => (k : ℝ≥0∞)) P
  indep : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, M (A i) ≠ ⊤) →
    Pairwise (Function.onFun Disjoint A) → iIndepFun (fun i ω => N ω (A i)) P

/-- The point measure `∑_{v : J v} δ_{(v, m v)}` of marks `m v` at the labels `v` with `J v`. -/
def markMeasure {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (m : ℝ≥0 → S) : Measure (ℝ≥0 × S) :=
  Measure.sum fun v : J => Measure.dirac ((v : ℝ≥0), m v)

/-- Given `𝓢`, the marks at the random set of labels `J` are independent with the laws `κ v`. Labels are chosen by the information `𝓢`
only ("using an `𝓢`-measurable enumeration", Lemma 2.6): for finitely many different `𝓢`-measurable labels in `J`, and `G ∈ 𝓢`,
`P(G, m(V_i) ∈ A_i for all i) = ∫_G ∏ κ(V_i)(A_i) dP`. -/
def CondIndepMarks {S : Type*} [MeasurableSpace S] (P : Measure Ω) (𝓢 : MeasurableSpace Ω) (J : Ω → Set ℝ≥0) (m : ℝ≥0 → Ω → S)
    (κ : ℝ≥0 → Ω → Measure S) : Prop :=
  ∀ (n : ℕ) (V : Fin n → Ω → ℝ≥0), (∀ i, Measurable[𝓢] (V i)) → (∀ᵐ ω ∂P, ∀ i, V i ω ∈ J ω) →
    (∀ᵐ ω ∂P, Function.Injective fun i => V i ω) → ∀ G, MeasurableSet[𝓢] G → ∀ A : Fin n → Set S, (∀ i, MeasurableSet (A i)) →
      P (G ∩ {ω | ∀ i, m (V i ω) ω ∈ A i}) = ∫⁻ ω in G, ∏ i, κ (V i ω) ω (A i) ∂P

/-! ## A standard Brownian motion on a fixed space -/

/-- Standard Brownian motion on the space of i.i.d. Gaussian sequences. -/
def stdBM : ℝ≥0 → (ℕ → ℝ) → ℝ := Classical.choose QuantumZipper.BMExist.exists_isBrownianReal_stdP

theorem isBrownianReal_stdBM : IsBrownianReal stdBM LQGDimension.ExistAsm.stdP :=
  Classical.choose_spec QuantumZipper.BMExist.exists_isBrownianReal_stdP

/-- Law on continuous paths of standard Brownian motion on the line (Wiener measure). -/
def wiener : Measure C(ℝ≥0, ℝ) := LQGDimension.ExistAsm.stdP.map fun ω => toC (path stdBM ω)

/-- Law of standard planar Brownian motion from the origin, as a complex path. -/
def wienerC : Measure C(ℝ≥0, ℂ) := (wiener.prod wiener).map fun w => toC fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I

end MoT.Lev
