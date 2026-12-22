import IGBlueprint.S30AccessData

/-!
# Node 30.1: Koebe's circle domain theorem, definitions and the pieces of the proof

The frozen conclusion of 30.1 asks for a chart from a circular domain on every face, so it contains
Koebe's theorem for finitely connected plane domains. This file has the definitions and the exact
statements (as propositions `Goal…`) of independent pieces. No analysis is done here.

Route. All maps are normalized at infinity (`f z - z → 0`). Starting from `n` holes `K 0 j`, one
hole after the other (cyclically) is mapped to a round disc (`Setup`). `it h i` is the composed map
after `i` steps.

* `GoalDecay`: `it h (i+n) - it h i → 0`. After `i` steps every hole contains nested reflected
  copies of the domain up to depth `i / n`; Cauchy's formula over the rings of one level, the
  length-area estimate and the pigeonhole principle over the disjoint levels give the bound `C n/i`.
* `GoalLimit`: hence every single step tends to the identity, and a normal limit is a map onto the
  complement of disjoint closed discs.
* `GoalBoundary`, `GoalCharts`: extension to the boundary, by Schwarz reflection.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

/-! ### Exterior maps and rings -/

/-- The round annulus. -/
def Ann (a b : ℝ) : Set ℂ := {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b}

/-- `f` is univalent off `K` and `f z = z + o(1)` at infinity. -/
structure Uni (K : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f Kᶜ
  inj : InjOn f Kᶜ
  inf : Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 0)

/-- **Exterior Riemann maps.** Input: `SphereRiemann`, `InteractingSLE.exists_isConformalBijection_ball`
and an inversion; `r` is the capacity. -/
def GoalRiemann : Prop := ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial → IsConnected Kᶜ →
  ∃ (c : ℂ) (r : ℝ) (g : ℂ → ℂ), 0 < r ∧ Uni (closedBall c r) g ∧
    BijOn g (closedBall c r)ᶜ Kᶜ

/-- **Uniform bound of the normalized maps** (area theorem; compare `KoebeAreaBound`). -/
def GoalBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (f : ℂ → ℂ), 0 < R → Uni (closedBall 0 R) f →
  ∀ z, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ C * R

/-- `a` maps the annulus `1 < |ζ| < q` onto a ring around the compact set `K`. -/
structure Ring (K : Set ℂ) (q : ℝ) (a : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ a (Ann 1 q)
  inj : InjOn a (Ann 1 q)
  disj : Disjoint (a '' Ann 1 q) K
  opn : ∀ s, 1 < s → s ≤ q → IsOpen (K ∪ a '' Ann 1 s)
  cpt : ∀ s, 1 < s → s < q → IsCompact (K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s})

variable {n : ℕ}

/-- The domain with holes `K j`. -/
def dom (K : Fin n → Set ℂ) : Set ℂ := (⋃ j, K j)ᶜ

/-- Disjoint rings around all holes. -/
structure Rings (K : Fin n → Set ℂ) (q : ℝ) (ψ : Fin n → ℂ → ℂ) : Prop where
  one_lt : 1 < q
  ring : ∀ j, Ring (K j) q (ψ j)
  off : ∀ j l, j ≠ l → Disjoint (ψ j '' Ann 1 q) (K l)
  disj : ∀ j l, j ≠ l → Disjoint (ψ j '' Ann 1 q) (ψ l '' Ann 1 q)
  holes : ∀ j l, j ≠ l → Disjoint (K j) (K l)

/-- **Cauchy's theorem inside one ring**, with the winding numbers. Proof: the Cauchy integral of
`F` over `|ζ| = s`, as a function of the outer variable, continues to an entire function which
vanishes at infinity (the jump across the curve is the residue at `ζ`, computed in the annulus). -/
def GoalInner : Prop := ∀ (K : Set ℂ) (q : ℝ) (a : ℂ → ℂ), 1 < q → Ring K q a →
  ∀ s, 1 < s → s < q →
    (∀ F : ℂ → ℂ, DifferentiableOn ℂ F (K ∪ a '' Ann 1 q) →
      (∮ ζ in C(0, s), F (a ζ) * deriv a ζ) = 0) ∧
    (∀ w ∈ K, (∮ ζ in C(0, s), deriv a ζ / (a ζ - w)) = 2 * π * I) ∧
    ∀ w ∉ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s}, (∮ ζ in C(0, s), deriv a ζ / (a ζ - w)) = 0

/-- **The residue theorem for a domain with holes**, with one simple pole `x₀` of residue `R`
outside the rings. Same proof as `GoalInner`, with one Cauchy integral for each hole. -/
def GoalResidue : Prop := ∀ (n : ℕ) (K : Fin n → Set ℂ) (q : ℝ) (ψ : Fin n → ℂ → ℂ), Rings K q ψ →
  ∀ (G : ℂ → ℂ) (x₀ R : ℂ), x₀ ∈ dom K → (∀ j, x₀ ∉ ψ j '' Ann 1 q) →
    DifferentiableOn ℂ G (dom K \ {x₀}) →
    Tendsto (fun x => (x - x₀) * G x) (𝓝[≠] x₀) (𝓝 R) →
    Tendsto (fun x => x * G x) (Bornology.cobounded ℂ) (𝓝 0) →
    ∀ s : Fin n → ℝ, (∀ j, 1 < s j ∧ s j < q) →
      ∑ j, (∮ ζ in C(0, s j), G (ψ j ζ) * deriv (ψ j) ζ) = -(2 * π * I * R)

/-- **Schwarz reflection in a circle** without assuming boundary values. Proof: with
`g = (u - c)/r` and `g* ζ = 1 / conj (g (1 / conj ζ))` the integrals of `g w/(w-ζ)` over `|w| = s`
and of `g* w/(w-ζ)` over `|w| = 1/s` have the same limits as `s → 1`, so the Cauchy integral over
the boundary of `1/s < |w| < s` continues both. Injectivity: two boundary points with one value give,
by the open mapping theorem, two outer points with one value. -/
def GoalReflect : Prop := ∀ (q : ℝ) (u : ℂ → ℂ) (c : ℂ) (r : ℝ), 1 < q → 0 < r →
  DifferentiableOn ℂ u (Ann 1 q) → InjOn u (Ann 1 q) → (∀ ζ ∈ Ann 1 q, r < ‖u ζ - c‖) →
  (∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖u ζ - c‖ < r + ε) →
  ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Ann q⁻¹ q) ∧ InjOn v (Ann q⁻¹ q) ∧ EqOn v u (Ann 1 q) ∧
    ∀ ζ ∈ Ann 1 q, v ((starRingEnd ℂ ζ)⁻¹) = c + r ^ 2 / starRingEnd ℂ (u ζ - c)

/-- **Length and area**: a common radius on which two univalent images of circles are short. -/
def GoalLength : Prop := ∀ (q : ℝ) (a b : ℂ → ℂ), 1 < q →
  DifferentiableOn ℂ a (Ann 1 q) → InjOn a (Ann 1 q) →
  DifferentiableOn ℂ b (Ann 1 q) → InjOn b (Ann 1 q) →
  Bornology.IsBounded (a '' Ann 1 q) → Bornology.IsBounded (b '' Ann 1 q) →
  ∃ s, 1 < s ∧ s < q ∧
    (∫ θ in (0 : ℝ)..2 * π, s * ‖deriv a (circleMap 0 s θ)‖) ^ 2 +
      (∫ θ in (0 : ℝ)..2 * π, s * ‖deriv b (circleMap 0 s θ)‖) ^ 2 ≤
    2 * π / Real.log q * (MeasureTheory.volume.real (a '' Ann 1 q) +
      MeasureTheory.volume.real (b '' Ann 1 q))

/-! ### The iteration -/

/-- Admissible holes. -/
structure Config (K : Fin n → Set ℂ) : Prop where
  comp : ∀ j, IsCompact (K j)
  conn : ∀ j, IsConnected (K j)
  nt : ∀ j, (K j).Nontrivial
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  dom : IsConnected (dom K)

/-- The hole which is made round in step `i`. -/
def sg (n : ℕ) [NeZero n] (i : ℕ) : Fin n := Fin.ofNat n i

/-- The composed map after `i` steps. -/
def it (h : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | i + 1 => h i ∘ it h i

/-- The iteration: `h i` maps the outside of the hole `sg n i` onto the outside of a round disc. -/
structure Setup [NeZero n] (K : ℕ → Fin n → Set ℂ) (q R : ℝ) (ψ : Fin n → ℂ → ℂ) (c : ℕ → ℂ)
    (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : Prop where
  cfg : ∀ i, Config (K i)
  pos : ∀ i, 0 < r i
  uni : ∀ i, Uni (K i (sg n i)) (h i)
  img : ∀ i, BijOn (h i) (K i (sg n i))ᶜ (closedBall (c i) (r i))ᶜ
  hole : ∀ i, K (i + 1) (sg n i) = closedBall (c i) (r i)
  next : ∀ i j, j ≠ sg n i → K (i + 1) j = h i '' K i j
  rings : ∀ i, Rings (K i) q (fun j => it h i ∘ ψ j)
  onto : ∀ i, BijOn (it h i) (dom (K 0)) (dom (K i))
  tot : ∀ i, Uni (⋃ j, K 0 j) (it h i)
  one_le : 1 ≤ R
  far : ∀ i j, K i j ∪ (it h i ∘ ψ j) '' Ann 1 q ⊆ ball 0 R
  bd : ∀ i, ∀ x ∈ dom (K 0), ‖it h i x - x‖ ≤ R

/-- **The iteration exists.** From `GoalRiemann` and `GoalBound`: recursion on `i`, the rings
`ψ j ζ = g j (c j + r j ζ)` for the exterior maps of the holes `K 0 j` and `q` close to `1`. -/
def GoalSetup : Prop := ∀ (n : ℕ) [NeZero n] (K₀ : Fin n → Set ℂ), Config K₀ →
  ∃ (K : ℕ → Fin n → Set ℂ) (q R : ℝ) (ψ : Fin n → ℂ → ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ)
    (h : ℕ → ℂ → ℂ), K 0 = K₀ ∧ Setup K q R ψ c r h

/-- One full cycle changes the composed map less and less. -/
def Decay (n : ℕ) (R : ℝ) (h : ℕ → ℂ → ℂ) : Prop := ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ x : ℂ,
  2 * R + 1 ≤ ‖x‖ → ‖it h (i + n) x - it h i x‖ ≤ ε

/-- **Decay of the cycles.** Words `w : List (Fin n)` without equal neighbours label the reflected
copies of the domain. `cp 0 w = id`, `cp (i+1) [] = h i ∘ cp i []`,
`cp (i+1) (j :: w) = ρ i ∘ h i ∘ cp i w` if `j = sg n i` (`ρ i` the reflection in the circle of
centre `c i` and radius `r i`), and `= h i ∘ cp i (j :: w)` otherwise. For `|w| n ≤ i`:

1. `cp i w` is injective on `dom (K 0)`, holomorphic for even and antiholomorphic for odd length,
   maps into `K i j` if `w = j :: _`, and different words have disjoint images.
2. (`GoalReflect`) for `w ++ [j]` without equal neighbours there is one holomorphic or
   antiholomorphic `v` on `Ann q⁻¹ q` with `v = cp i w ∘ ψ j` on `Ann 1 q` and
   `v (1 / conj ζ) = cp i (w ++ [j]) (ψ j ζ)`.
3. Let `z = it h i x`, `α = cp i w ∘ ψ j`, `β = cp (i+n) w ∘ ψ j` on `|ζ| = s`, and
   `J w j = ∫ (β - α) ∂_θ α / (α - z) dθ`; it does not depend on `s`. By 2 `J (w ++ [j]) j = J w j`; by
   `GoalResidue` `∑ j, J w j = 0` for `w ≠ []`, and `= -2πi (it h (i+n) x - it h i x)` for `w = []`.
   So `∑_{|w| = m, w ++ [j]} J w j` is, up to the sign, the same for all `m < i / n`.
4. All rings of all levels are disjoint and lie in `ball 0 R`; subtract a constant from `β - α`
   (`∫ ∂_θ α/(α - z) = 0` as `‖z‖ > R`), use `GoalLength` and choose the best level. -/
def GoalDecay : Prop := ∀ (n : ℕ) [NeZero n] (K : ℕ → Fin n → Set ℂ) (q R : ℝ) (ψ : Fin n → ℂ → ℂ)
  (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ), Setup K q R ψ c r h → Decay n R h

/-- The conclusion of Koebe's theorem for given holes. -/
def Round (K : Fin n → Set ℂ) : Prop := ∃ (c : Fin n → ℂ) (r : Fin n → ℝ) (f : ℂ → ℂ),
  (∀ j, 0 < r j) ∧ (∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
  DifferentiableOn ℂ f (dom K) ∧ BijOn f (dom K) (dom fun j => closedBall (c j) (r j)) ∧
  Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)

/-- **The limit.** Tools: `QuantumZipper.CA.montel`, `hurwitz_injOn`, `hurwitz_eventually_exists_eq`.

1. `it h (i+n) - it h i → 0` locally uniformly on `dom (K 0)` with derivatives (normal family, `bd`).
2. For `x` far out and `z = it h i x`, `GoalResidue` for the rings of step `i` and
   `G = (it h (i+1) - it h i) (it h i)' / (it h i - z)`: the rings `j ≠ sg n i` give `0` (`GoalInner`,
   `h i` is holomorphic there); for `j = sg n i` subtract the vanishing integral of
   `(it h (i+1) - it h (i+n)) (it h (i+n))' / (it h (i+n) - z)` (`h (i+n-1) ∘ ⋯ ∘ h (i+1)` is
   holomorphic on that hole of step `i+1`). By 1 the difference tends to `0`, so
   `it h (i+1) - it h i → 0`.
3. Take a subsequence with `it h (i k + l) → F` for all `l`, and centres and radii of the discs made
   in step `i k + l`, `l < n`, convergent to `c l`, `r l ≥ 0`. The inverse maps converge on
   `U = (⋃ closedBall (c l) (r l))ᶜ` to a univalent `G` with values in `dom (K 0)` and `F ∘ G = id`.
4. `r l > 0`: else `G` extends over `c l`, its value lies in `dom (K 0)` as holes are nontrivial
   continua, `F` takes the value `c l`, but `it h (i k + l + 1)` omits its centre (Hurwitz).
5. The discs are disjoint: the winding number of `F ∘ ψ l` (`GoalInner`) is `1` on the disc `l` and
   `0` on the others. So `U` is connected and `F` maps `dom (K 0)` onto `U`. -/
def GoalLimit : Prop := ∀ (n : ℕ) [NeZero n] (K : ℕ → Fin n → Set ℂ) (q R : ℝ) (ψ : Fin n → ℂ → ℂ)
  (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ), Setup K q R ψ c r h → Decay n R h → Round (K 0)

/-- **Koebe's circle domain theorem** for `n` holes. -/
def GoalKoebe : Prop := ∀ (n : ℕ) (K : Fin n → Set ℂ), Config K → Round K

theorem koebe_of (h1 : GoalSetup) (h2 : GoalDecay) (h3 : GoalLimit) : GoalKoebe := by
  intro n K hK
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun j => j.elim0, fun j => j.elim0, id, fun j => j.elim0, fun j => j.elim0,
      differentiableOn_id, ?_, tendsto_id⟩
    have : dom K = dom fun j : Fin 0 => closedBall (j.elim0 : ℂ) (j.elim0 : ℝ) := by
      unfold dom; simp
    rw [← this]
    exact bijOn_id _
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨L, q, R, ψ, c, r, h, rfl, hs⟩ := h1 n K hK
    exact h3 n L q R ψ c r h hs (h2 n L q R ψ c r h hs)

/-! ### The boundary and the faces of a window -/

/-- **Boundary extension** of a conformal map from a circular domain. For a boundary circle the
cluster set of `φ` is connected, so it lies in one component `C`; with the chart `G` of `Cᶜ` the
map `G⁻¹ ∘ φ` on a collar has modulus tending to `1`, so it extends by `GoalReflect`. -/
def GoalBoundary : Prop := ∀ (O A : Set ℂ) (φ : ℂ → ℂ), circularDomain O → IsOpen A →
  IsConnected A → IsCompact (closure A) → DifferentiableOn ℂ φ O → BijOn φ O A →
  (∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ) →
  ∃ F : SphereMap, Extended F (pt '' O) (pt '' A)

/-- **Charts of the filled faces.** `Cᶜ` is a component of the complement of that component of the
union of the finitely many boundary curves which contains the frontier of `C`; that component is a
locally connected continuum (`N30_1AttachedChart`), so `SphereRiemann.exists_extended` applies. -/
def GoalCharts : Prop := ∀ (V : Window), smoothBoundary V → ∀ (m : ℕ) (w : Fin m → ℝ → ℂ),
  (∀ i, ContinuousOn (w i) (Icc 0 1)) → (∀ i, InjOn (w i) (Icc 0 1)) →
  ∀ A : Set ℂ, IsComp (points V \ ⋃ i, w i '' Icc 0 1) A → IsCompact (closure A) →
    ∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ

/-- **Circular uniformization of the faces.** From `GoalKoebe`, `GoalBoundary`, `GoalCharts` and
`N30_1WindowConnectivity.finite_complementary_components_of_window_arcs`: invert at a point `p` of
the face, apply `GoalKoebe` to the images of the finitely many complementary components, and map the
outside of one of the discs to the unit disc (then `p` goes to `0`, a removable singularity). -/
def GoalFaces : Prop := ∀ (V : Window), smoothBoundary V → IsCompact (closure (points V)) →
  ∀ (m : ℕ) (w : Fin m → ℝ → ℂ), (∀ i, ContinuousOn (w i) (Icc 0 1)) →
  (∀ i, InjOn (w i) (Icc 0 1)) → ∀ A : Set ℂ, IsComp (points V \ ⋃ i, w i '' Icc 0 1) A →
    ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A)

end IGBlueprint.Lib.N30_1FinKoebe
