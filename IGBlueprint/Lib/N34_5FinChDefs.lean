import IGBlueprint.Lib.N34_5FinDefs

/-!
# Node 34.5, step `ChainStep`: definitions and parts

`γ` is the contour with the target at the origin and `b` is the time of the target. `Srv γ t` is the component of the origin off the past.

* `Clk`: the logarithmic clock `A` and the domains `U`.
* `Lifted`: the path after a mark in the closed unit disk, through the boundary extension `G` of the chart.
* `Walled`: the two walls of the disk at a mark, on the two arcs of the unit circle.
* `Rules`: what is used of the two families of rays.
* `Flow`: a line of the boundary flow of the radial equation. `Ordered`: the marks are compatible with these lines.

The parts, each a `def … : Prop`.
* Analysis, no rays: `RadStep` (the clock), `DiamStep` (length and area), `DriveStep` (the driving function), `AngleStep` (the
  second lift), `FrameStep` (the boundary values of the chart).
* Deterministic, abstract: `GrowStep` (local growth), `ColStep` (the walls and the boundary flow).
* From the contour and the rays: `RuleStep`, `LensStep`, `WallStep`, `LiftStep`, `LateStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)

/-! ### The clock -/

/-- The component of the origin off the past. -/
def Srv (γ : ℝ → ℂ) (t : ℝ) : Set ℂ := connectedComponentIn (γ '' Iic t)ᶜ 0

/-- A path from infinity which is at the origin at the time `b` only. -/
structure Inc (γ : ℝ → ℂ) (b : ℝ) : Prop where
  cont : Continuous γ
  bot : Tendsto γ atBot (Bornology.cobounded ℂ)
  zero : ∀ t, γ t = 0 ↔ t = b

/-- The clock and the domains, with a normalized chart at each level. -/
structure Clk (γ : ℝ → ℂ) (b : ℝ) (A : ℝ → ℝ) (U : ℝ → Window) : Prop where
  cont : ContinuousOn A (Iio b)
  mono : MonotoneOn A (Iio b)
  onto : A '' Iio b = univ
  dom : ∀ t < b, points (U (A t)) = Srv γ t
  chart : ∀ a, ∃ F, normalizedDisk (U a) a F

/-- **The clock**: minus the logarithm of the conformal radius of the component of the origin is continuous. -/
def RadStep : Prop := ∀ γ b, Inc γ b → ∃ A U, Clk γ b A U

/-! ### The driving function -/

/-- **Length and area**: a connected set in the closed disk has a small diameter if its image is in a small disk. -/
def DiamStep : Prop := ∀ M c ε : ℝ, 0 < c → 0 < ε → ∃ ρ > 0, ∀ (f : ℂ → ℂ) (G : ℂ → Sph) (E : Set ℂ) (p : ℂ),
  DifferentiableOn ℂ f D → InjOn f D → f 0 = 0 → ‖deriv f 0‖ ≤ M → c ≤ ‖p‖ → ContinuousOn G (closure D) →
  (∀ z ∈ D, G z = pt (f z)) → E ⊆ closure D → IsPreconnected E → (∀ z ∈ E, ∃ y, G z = pt y ∧ ‖y - p‖ < ρ) →
    ∀ z ∈ E, ∀ z' ∈ E, ‖z - z'‖ ≤ ε

/-- **Local growth at the points `W i` gives the driving function.** The charts `F a` have the levels `a`, the levels `s i` are
dense, and near each level the part of the unit disk which is removed between two marks is near the point of the first one. -/
def DriveStep : Prop := ∀ {ι : Type} (U : ℝ → Window) (F : ℝ → SphereMap) (s : ι → ℝ) (W : ι → ℂ), DenseRange s →
  (∀ a a', a ≤ a' → points (U a') ⊆ points (U a)) → (∀ a, normalizedDisk (U a) a (F a)) → (∀ i, ‖W i‖ = 1) →
  (∀ a, ∀ ε > 0, ∃ δ > 0, ∀ i j, s i < s j → |s i - a| < δ → |s j - a| < δ →
    ∀ z ∈ D, localCoord (F (s i)) z ∉ points (U (s j)) → ‖z - W i‖ < ε) →
  ∃ w : ℝ → ℝ, Continuous w ∧ w 0 ∈ Ico 0 fullTurn ∧ (∀ i, cis (w (s i)) = W i) ∧
    ∀ a a', a < a' → ∀ z ∈ D,
      localCoord (F a') z = localCoord (F a) (radialInv (fun t => w (a + t)) (a' - a).toNNReal z)

/-- The path `γ` after the time `T` in the closed unit disk: it enters the component at the time `σ`, at the point `W`. -/
structure Lifted (γ : ℝ → ℂ) (b T : ℝ) (G : ℂ → Sph) (W : ℂ) (σ : ℝ) (β : ℝ → ℂ) : Prop where
  le : T ≤ σ
  lt : σ < b
  out : ∀ t < σ, γ t ∉ Srv γ T
  cont : ContinuousOn β (Icc σ b)
  maps : ∀ t ∈ Icc σ b, β t ∈ closure D ∧ G (β t) = pt (γ t)
  start : β σ = W
  thin : ∀ t ∈ Icc σ b, ∀ t' ∈ Icc σ b, t < t' → ∃ r ∈ Icc t t', β r ∈ D

/-- **Local growth.** The hypothesis is `DiamStep`. On an interval of constancy of the clock the lifted path cannot move along the
circle, because of `Lifted.thin`. -/
def GrowStep : Prop := DiamStep → ∀ {ι : Type} (γ : ℝ → ℂ) (b : ℝ) (A : ℝ → ℝ) (U : ℝ → Window) (F : ℝ → SphereMap) (T : ι → ℝ)
  (G : ι → ℂ → Sph) (W : ι → ℂ) (σ : ι → ℝ) (β : ι → ℝ → ℂ), Inc γ b → Clk γ b A U → (∀ a, normalizedDisk (U a) a (F a)) →
  (∀ i, T i < b) → (∀ i, ‖W i‖ = 1) → (∀ i, ContinuousOn (G i) (closure D)) →
  (∀ i, ∀ z ∈ D, G i z = pt (localCoord (F (A (T i))) z)) → (∀ i, Lifted γ b (T i) (G i) (W i) (σ i) (β i)) →
  ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ i j, A (T i) < A (T j) → |A (T i) - a| < δ → |A (T j) - a| < δ →
    ∀ z ∈ D, localCoord (F (A (T i))) z ∉ points (U (A (T j))) → ‖z - W i‖ < ε

/-! ### The second lift -/

/-- A line of the boundary flow of the radial equation with the driver `w`, between two copies of the driver. -/
def Flow (w : ℝ → ℝ) (s t : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc s t) ∧ (∀ r ∈ Icc s t, θ r ∈ Ioo (w r - 2 * π) (w r)) ∧
    ∀ r ∈ Icc s t, HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc s t) r

/-- The lines of the boundary flow keep the order with the marks `v i`, and the lines between a line and a mark exist. -/
structure Ordered {ι : Type} (w : ℝ → ℝ) (s v : ι → ℝ) : Prop where
  lo : ∀ i j θ, s i ≤ s j → Flow w (s i) (s j) θ → θ (s j) < v j → θ (s i) ≤ v i ∧
    ∀ x ∈ Ico (θ (s j)) (v j), ∃ θ', Flow w (s i) (s j) θ' ∧ θ' (s j) = x
  hi : ∀ i j θ, s i ≤ s j → Flow w (s i) (s j) θ → v j < θ (s j) → v i ≤ θ (s i) ∧
    ∀ x ∈ Ioc (v j) (θ (s j)), ∃ θ', Flow w (s i) (s j) θ' ∧ θ' (s j) = x

/-- **The second lift** exists at all levels, solves the equation off the collisions, and has locally bounded variation (34.1). -/
def AngleStep : Prop := ∀ {ι : Type} (w : ℝ → ℝ) (s v : ι → ℝ), Continuous w → DenseRange s →
  (∀ i, v i ∈ Ioo (w (s i) - 2 * π) (w (s i))) → Ordered w s v →
    ∃ V : ℝ → ℝ, (∀ i, V (s i) = v i) ∧ separatorODE univ w V ∧ LocallyBoundedVariationOn V univ

/-- The rules for the two families of rays: a ray is not constant, two rays of one family which have a common arc have a common
end, and a ray does not follow a ray of the other family backwards. -/
structure Rules {ι : Type} (x y : ι → ℝ → ℂ) : Prop where
  move : ∀ i a b, a < b → (∃ t ∈ Icc a b, x i t ≠ x i a) ∧ ∃ t ∈ Icc a b, y i t ≠ y i a
  left : ∀ i j a b (φ : ℝ → ℝ), a < b → ContinuousOn φ (Icc a b) → StrictMonoOn φ (Icc a b) →
    (∀ t ∈ Icc a b, x j t = x i (φ t)) → ∀ t, a ≤ t → x j t ∈ range (x i)
  right : ∀ i j a b (φ : ℝ → ℝ), a < b → ContinuousOn φ (Icc a b) → StrictMonoOn φ (Icc a b) →
    (∀ t ∈ Icc a b, y j t = y i (φ t)) → ∀ t, a ≤ t → y j t ∈ range (y i)
  cross : ∀ i j a b (φ : ℝ → ℝ), a < b → ContinuousOn φ (Icc a b) → StrictAntiOn φ (Icc a b) →
    ¬ ∀ t ∈ Icc a b, x j t = y i (φ t)
  cross' : ∀ i j a b (φ : ℝ → ℝ), a < b → ContinuousOn φ (Icc a b) → StrictAntiOn φ (Icc a b) →
    ¬ ∀ t ∈ Icc a b, y j t = x i (φ t)

/-- **The walls of the disk at a mark**, for the chart `f` with the boundary values `G`: the arc `(v, w)` is on the ray `x` and
the arc `(w - 2π, v)` is on the ray `y`. -/
structure Walled (f : ℂ → ℂ) (G : ℂ → Sph) (x y : ℝ → ℂ) (w v : ℝ) : Prop where
  cont : ContinuousOn G (closure D)
  val : ∀ z ∈ D, G z = pt (f z)
  gap : v ∈ Ioo (w - 2 * π) w
  right : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (w - 2 * π) v) ∧ StrictMonoOn τ (Ioo (w - 2 * π) v) ∧
    ∀ a ∈ Ioo (w - 2 * π) v, G (cis a) = pt (y (τ a))
  left : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo v w) ∧ StrictAntiOn τ (Ioo v w) ∧ ∀ a ∈ Ioo v w, G (cis a) = pt (x (τ a))
  miss : ∀ t, x t ∉ f '' D ∧ y t ∉ f '' D

/-- **The walls and the boundary flow.** -/
def ColStep : Prop := ∀ {ι : Type} (w : ℝ → ℝ) (f : ℝ → ℂ → ℂ) (s v : ι → ℝ) (G : ι → ℂ → Sph) (x y : ι → ℝ → ℂ), Continuous w →
  Rules x y → (∀ a, DifferentiableOn ℂ (f a) D ∧ InjOn (f a) D) →
  (∀ a a', a < a' → ∀ z ∈ D, f a' z = f a (radialInv (fun t => w (a + t)) (a' - a).toNNReal z)) →
  (∀ i, Walled (f (s i)) (G i) (x i) (y i) (w (s i)) (v i)) → Ordered w s v

/-! ### The marks of the contour -/

/-- **The boundary values of the chart** `f` of the domain of `g`, with the target at the origin. `T` is the change of the
coordinates from the half-plane to the unit disk. -/
structure Frame (g : SphereMap) (u : ℂ) (f : ℂ → ℂ) (G : ℂ → Sph) (w v : ℝ) (T : SphereMap) : Prop where
  strip : StripChart T disc (cpt w) (cpt v)
  gap : v ∈ Ioo (w - 2 * π) w
  cont : ContinuousOn G (closure D)
  val : ∀ z ∈ D, G z = pt (f z)
  bdry : ∀ ζ ∈ closure half, ∃ ω ∈ closure D, T ζ = pt ω ∧ G ω = translate (-u) (g ζ)

/-- **Two charts of one domain**, one of the half-plane and one of the unit disk. -/
def FrameStep : Prop := ∀ (g F : SphereMap) (U V : Window) (u : ℂ) (a : ℝ), Extended g half (onSphere V) → normalizedDisk U a F →
  (∀ z, z ∈ points U ↔ z + u ∈ points V) →
    ∃ G w v T, Frame g u (localCoord F) G w v T ∧ EqOn (translate u ∘ F ∘ T) g half

/-- **The rays of the points of the list obey the rules.** -/
def RuleStep : Prop := ∀ k e e' S, World k e e' S → ∀ {ι : Type} (q : ι → ℂ), (∀ i, q i ∈ S) → ∀ u : ℂ,
  Rules (fun i t => pth e (q i) t - u) (fun i t => pth e' (q i) t - u)

/-- The path with the target at the origin. -/
def cen (c : Contour) (u : ℂ) (t : ℝ) : ℂ := c.η t - u

/-- **The disk at a mark** is the component of the target. -/
def LensStep : Prop := ∀ k u q L R c, flowing k → Sites q u → Geo k q L R c → ∀ i, c.through (q i) < c.through u →
  let l := lns k (L i) (R i) (q i) u
  l.atWalls k (wls (L i) (R i)) .right ∧ u ∈ points (l.window (q i)) ∧
    Extended (l.chartAt (q i)) half (onSphere (l.window (q i))) ∧
    ∀ z, z ∈ Srv (cen c u) (c.through (q i)) ↔ z + u ∈ points (l.window (q i))

/-- **The walls of the disk at a mark.** -/
def WallStep : Prop := ∀ k u q L R c e e', flowing k → Sites q u → Geo k q L R c → World k e e' (range q) →
  Full e e' (range q) c c.through → (∀ i, ∃ j : ℤ, L i = ((e (q i)).addIndex j).sequence) →
  (∀ i, ∃ j : ℤ, R i = ((e' (q i)).addIndex j).sequence) → ∀ i, c.through (q i) < c.through u →
  ∀ f G w v T, Frame ((lns k (L i) (R i) (q i) u).chartAt (q i)) u f G w v T → f '' D = Srv (cen c u) (c.through (q i)) →
    Walled f G (fun t => pth e (q i) t - u) (fun t => pth e' (q i) t - u) w v

/-- **The path in the disk at a mark.** -/
def LiftStep : Prop := ∀ k u q L R c, flowing k → Sites q u → Geo k q L R c → ∀ i, c.through (q i) < c.through u →
  ∀ f G w v T, Frame ((lns k (L i) (R i) (q i) u).chartAt (q i)) u f G w v T → f '' D = Srv (cen c u) (c.through (q i)) →
    ∃ σ β, Lifted (cen c u) (c.through u) (c.through (q i)) G (cis w) σ β

/-- **The later marks are in the disk of the target** if the future is connected. -/
def LateStep : Prop := ∀ k u q L R c, flowing k → Sites q u → Geo k q L R c → 8 ≤ dual k → ∀ i j,
  c.through (q i) < c.through (q j) → c.through (q j) < c.through u → q j - u ∈ Srv (cen c u) (c.through (q i))

end IGBlueprint.Lib.N34_5Fin
