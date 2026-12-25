import MoT.LevBasic

/-! # Definitions and lemmas for `LevRegen` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Deterministic words -/

/-- `D(t) = min (F ∩ [t,∞))`. -/
def next (F : Set ℝ≥0) (t : ℝ≥0) : ℝ≥0 := sInf (F ∩ Ici t)

/-- `(F - s) ∩ [0,∞)`. -/
def shiftSet (F : Set ℝ≥0) (s : ℝ≥0) : Set ℝ≥0 := {t | s + t ∈ F}

/-- `(a,b)` is a gap of the closed set `F`: a bounded component of the complement. -/
structure IsGap (F : Set ℝ≥0) (a b : ℝ≥0) : Prop where
  lt : a < b
  left : a ∈ F
  right : b ∈ F
  empty : ∀ t ∈ Ioo a b, t ∉ F

/-- The number of gaps `(a,b)` with `b ≤ t` and `b - a > δ`. (It is finite: at most `t/δ`.) -/
def gapCount (F : Set ℝ≥0) (δ : ℝ) (t : ℝ≥0) : ℕ := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1}.ncard

/-- Right inverse of a clock, `T_v = inf {t : ℓ_t > v}`. -/
def invR (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : ℝ≥0 := sInf {t | v < ℓ t}

/-- Left inverse of a clock, `T_{v-} = inf {t : ℓ_t ≥ v}`. -/
def invL (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : ℝ≥0 := sInf {t | v ≤ ℓ t}

/-- The labels which carry a gap: `T_{v-} < T_v`. -/
def gapLabels (ℓ : ℝ≥0 → ℝ≥0) : Set ℝ≥0 := {v | invL ℓ v < invR ℓ v}

/-- A clock of `F` on `[0,∞)`: continuous, nondecreasing, from zero to infinity, and its measure `dℓ` has support exactly `F`. -/
structure IsClock (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous ℓ
  mono : Monotone ℓ
  zero : ℓ 0 = 0
  top : Tendsto ℓ atTop atTop
  supp : ∀ t, t ∈ F ↔ ∀ ε, 0 < ε → ℓ (t - ε) < ℓ (t + ε)

/-- Formula (gapclock) of Lemma 2.1: `ℓ_t = Γ(1-β) lim_{δ↓0} δ^β #{gaps (a,b): b ≤ t, b - a > δ}`, locally uniformly in `t`. -/
def GapClock (β : ℝ) (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop :=
  TendstoLocallyUniformly (fun (δ : ℝ) (t : ℝ≥0) => Real.Gamma (1 - β) * δ ^ β * gapCount F δ t) (fun t => (ℓ t : ℝ)) (𝓝[>] 0)

/-- The increment path of `x` over the interval `(a,b)`, constant after the lifetime: `e(u) = x_{a + u ∧ (b-a)} - x_a`. -/
def piece {E : Type*} [Sub E] (x : ℝ≥0 → E) (a b : ℝ≥0) (u : ℝ≥0) : E := x (a + min u (b - a)) - x a

/-! ## The hypothesis and the conclusion of Lemma 2.1 -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The hypotheses of Lemma 2.1 (regeneration together with an observed process `X`).
`observed`: "`F ∩ [0,t]` is observed by time `t`", up to null sets, so that no completeness of the space is needed.
`restart`: at each finite stopping time `S` with `S ∈ F` almost surely, the pair `((F-S) ∩ [0,∞), X_{S+·} - X_S)` is independent
of `𝓕_S` and has the law of `(F, X)`. -/
structure IsRegen (𝓕 : Filtration ℝ≥0 mΩ) (F : Ω → Set ℝ≥0) (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  null : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A
  closed : ∀ᵐ ω ∂P, IsClosed (F ω)
  zero_mem : ∀ᵐ ω ∂P, 0 ∈ F ω
  unbdd : ∀ᵐ ω ∂P, ¬ BddAbove (F ω)
  dilation : ∀ c : ℝ≥0, 0 < c → IdentDistrib (fun ω => next ((fun t => c * t) '' F ω)) (fun ω => next (F ω)) P P
  observed : ∀ s t, s ≤ t → ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | (F ω ∩ Icc s t).Nonempty} =ᵐ[P] A
  adapted : ∀ t, Measurable[𝓕 t] (X t)
  cadlag : ∀ᵐ ω ∂P, IsCadlag (path X ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  restart : ∀ (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)), (∀ᵐ ω ∂P, S ω ∈ F ω) →
    IdentDistrib (fun ω => (next (shiftSet (F ω) (S ω)), fun t => X (S ω + t) ω - X (S ω) ω))
      (fun ω => (next (F ω), path X ω)) P P ∧
    ∀ G, MeasurableSet[hS.measurableSpace] G → ∀ A : Set ((ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)), MeasurableSet A →
      P (G ∩ {ω | (next (shiftSet (F ω) (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) ∈ A}) =
        P G * P {ω | (next (shiftSet (F ω) (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) ∈ A}

/-- The conclusion of Lemma 2.1: `ℓ` is the normalized local time of index `β` of the regenerative set `F` observed with `X`. -/
structure IsLocalTime (𝓕 : Filtration ℝ≥0 mΩ) (F : Ω → Set ℝ≥0) (X : ℝ≥0 → Ω → E) (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (P : Measure Ω) :
    Prop where
  adapted : ∀ t, Measurable[𝓕 t] (ℓ t)
  clock : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω)
  /-- the inverse is the subordinator with `E e^{-qT_v} = e^{-v q^β}` -/
  sub : IsStableSub β 1 (fun v ω => (invR (path ℓ ω) v : ℝ)) P
  /-- `F` is the closed range of this subordinator -/
  range : ∀ᵐ ω ∂P, F ω = closure (Set.range (invR (path ℓ ω)))
  /-- `(T_v, X_{T_v})` is a Lévy process -/
  levy : IsLevy (fun v ω => ((invR (path ℓ ω) v : ℝ), X (invR (path ℓ ω) v) ω)) P
  gaps : β < 1 → ∀ᵐ ω ∂P, GapClock β (F ω) (path ℓ ω)

/-! ## Lemma 2.2: the marks -/

/-- The mark of the gap with label `v`: its increment path (constant after the lifetime) and its lifetime. -/
def gapMark (ℓ : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (v : ℝ≥0) : C(ℝ≥0, E) × ℝ≥0 :=
  (toC (piece x (invL ℓ v) (invR ℓ v)), invR ℓ v - invL ℓ v)

end MoT.Lev
