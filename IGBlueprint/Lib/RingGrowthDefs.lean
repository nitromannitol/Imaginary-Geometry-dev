import IGBlueprint.Lib.N30_1FinKoebeDefs

/-!
# Ring growth: statement and pieces

`D` is a simply connected plane domain, `K0 ⊆ D` a nontrivial compact connected set and `γ` a curve in `D` from the frontier of
`K0`. `K t` is `K0 ∪ γ [0,t]` with its holes filled. If the `K t` grow strictly, then `D \ K t` is the conformal image of a ring
`exp (-m t) < ‖z‖ < 1` with the unit circle going to the frontier of `D`, `m` is continuous and strictly decreasing, and `m → 0`
along times where the tip comes to the frontier. `Statement` is the theorem; the `Goal…` propositions are the pieces on the disc.
No field enters.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

/-- The points of `D \ A` whose component in `D \ A` lies in no compact subset of `D`. -/
def outer (D A : Set ℂ) : Set ℂ :=
  {x | x ∈ D \ A ∧ ∀ C : Set ℂ, IsCompact C → C ⊆ D → ¬ connectedComponentIn (D \ A) x ⊆ C}

/-- `A` with the holes it cuts out of `D`. -/
def fill (D A : Set ℂ) : Set ℂ := D \ outer D A

/-- The theorem. -/
def Statement : Prop :=
  ∀ (D K0 : Set ℂ) (γ : ℝ → ℂ) (K : ℝ → Set ℂ), IsOpen D → IsSimplyConnected D → D ≠ univ →
    IsCompact K0 → IsConnected K0 → K0.Nontrivial → K0 ⊆ D →
    ContinuousOn γ (Ico 0 1) → MapsTo γ (Ico 0 1) D → γ 0 ∈ frontier (outer D K0) →
    (∀ t, K t = fill D (K0 ∪ γ '' Icc 0 t)) → StrictMonoOn K (Ico 0 1) →
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ closure (D \ K t)) →
    ∃ (m : ℝ → ℝ) (f : ℝ → ℂ → ℂ),
      (∀ t ∈ Ico (0 : ℝ) 1, 0 < m t ∧ DifferentiableOn ℂ (f t) (Ann (Real.exp (-m t)) 1) ∧
        BijOn (f t) (Ann (Real.exp (-m t)) 1) (D \ K t) ∧
        ∀ C : Set ℂ, IsCompact C → C ⊆ D → ∃ ρ < 1, ∀ z ∈ Ann (Real.exp (-m t)) 1, ρ < ‖z‖ → f t z ∉ C) ∧
      ContinuousOn m (Ico 0 1) ∧ StrictAntiOn m (Ico 0 1) ∧
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ico (0 : ℝ) 1) → Tendsto (fun n => infDist (γ (u n)) Dᶜ) atTop (𝓝 0) →
        Tendsto (fun n => m (u n)) atTop (𝓝 0)

/-! ### In the unit disc -/

/-- The compact sets whose complement in the disc is a ring. -/
structure Hull (K : Set ℂ) : Prop where
  compact : IsCompact K
  conn : IsConnected K
  nt : K.Nontrivial
  sub : K ⊆ ball 0 1
  zero : (0 : ℂ) ∈ K
  compl : IsConnected (ball 0 1 \ K)

/-- `f` maps the ring of modulus `m` onto `ball 0 1 \ K`, outer circle to outer circle. -/
structure RingMap (K : Set ℂ) (m : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < m
  diff : DifferentiableOn ℂ f (Ann (Real.exp (-m)) 1)
  bij : BijOn f (Ann (Real.exp (-m)) 1) (ball 0 1 \ K)
  out : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann (Real.exp (-m)) 1, ρ < ‖z‖ → 1 - ε < ‖f z‖
  back : ∀ ρ < 1, ∃ r < 1, ∀ z ∈ Ann (Real.exp (-m)) 1, r < ‖f z‖ → ρ < ‖z‖

/-- Existence of the ring map. -/
def GoalMap : Prop := ∀ K : Set ℂ, Hull K → ∃ m f, RingMap K m f

/-- An essential holomorphic map of rings does not shrink the modulus, and at equal modulus it is a rotation. -/
def GoalGrow : Prop := ∀ (r s : ℝ) (g : ℂ → ℂ), 0 < r → r < 1 → 0 < s → DifferentiableOn ℂ g (Ann r 1) →
  MapsTo g (Ann r 1) (Ann s 1) → (∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → 1 - ε < ‖g z‖) →
  s ≤ r ∧ (s = r → ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun z => c * z) (Ann r 1))

/-- Continuity of the modulus from the left. The last set hypothesis allows a hole to be closed at time `t`. -/
def GoalLeft : Prop := ∀ (K : ℝ → Set ℂ) (a t : ℝ), a < t → (∀ s ∈ Icc a t, Hull (K s)) → MonotoneOn K (Icc a t) →
  (∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ ball 0 1 → (V \ K t).Nonempty →
    (∀ s ∈ Ico a t, Disjoint V (K s)) → Disjoint V (K t)) →
  ∀ (m : ℝ → ℝ) (f : ℝ → ℂ → ℂ), (∀ s ∈ Icc a t, RingMap (K s) (m s) (f s)) → Tendsto m (𝓝[<] t) (𝓝 (m t))

/-- Continuity of the modulus from the right. -/
def GoalRight : Prop := ∀ (K : ℝ → Set ℂ) (t b : ℝ), t < b → (∀ s ∈ Icc t b, Hull (K s)) → MonotoneOn K (Icc t b) →
  (∀ C : Set ℂ, IsCompact C → C ⊆ ball 0 1 \ K t → ∀ᶠ s in 𝓝[>] t, Disjoint C (K s)) →
  ∀ (m : ℝ → ℝ) (f : ℝ → ℂ → ℂ), (∀ s ∈ Icc t b, RingMap (K s) (m s) (f s)) → Tendsto m (𝓝[>] t) (𝓝 (m t))

/-- Length and area: a hull which comes near the unit circle has a small modulus. -/
def GoalLength : Prop := ∀ (K : Set ℂ) (m : ℝ) (f : ℂ → ℂ), Hull K → RingMap K m f →
  ∀ b ∈ K, 1 / 2 ≤ ‖b‖ → m * Real.log (1 / (2 * (1 - ‖b‖))) ≤ 2 * Real.pi ^ 2

/-- The filled hulls of a curve. -/
def GoalFill : Prop := ∀ (K0 : Set ℂ) (γ : ℝ → ℂ) (K : ℝ → Set ℂ), IsCompact K0 → IsConnected K0 → K0.Nontrivial →
  K0 ⊆ ball 0 1 → (0 : ℂ) ∈ K0 → ContinuousOn γ (Ico 0 1) → MapsTo γ (Ico 0 1) (ball 0 1) → γ 0 ∈ K0 →
  (∀ t, K t = fill (ball 0 1) (K0 ∪ γ '' Icc 0 t)) →
  (∀ t ∈ Ico (0 : ℝ) 1, Hull (K t) ∧ γ t ∈ K t) ∧ MonotoneOn K (Ico 0 1) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ ball 0 1 → (V \ K t).Nonempty →
    (∀ s ∈ Ico (0 : ℝ) t, Disjoint V (K s)) → Disjoint V (K t)) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ C : Set ℂ, IsCompact C → C ⊆ ball 0 1 \ K t → ∀ᶠ s in 𝓝[>] t, Disjoint C (K s))

end IGBlueprint.Lib.RingGrowth
