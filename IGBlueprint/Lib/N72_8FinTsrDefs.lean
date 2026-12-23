import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N72_8FinLnrLaw

/-!
# Node 72.8, `SeenReal`: the parts

A sample runs along the bank through a real landing `z = Φ x₀` (`RealRide`). It is restarted shortly before the landing.

* `Tail`: the restarted stage with the chart `Ψ` (the chart of the past, then the ride) on an open set `N` about its path up to a time beyond the landing. `N` is chosen so small that its
  real points are of two kinds only: points of the two sides of the past which lie over the open half-plane, near the root, with the height `±λ`; and points of the line near `x₀`, with the
  height `η` of the word of the ride at `x₀`. The older contacts of the past with the line, seen from its far side, are kept out of `N`: they have the height `±λ` and lie over the circle.
* `Twin`: a tube chart of `N` and data `b` of a countable list, with a field `G` in the given tests whose walk is the path of the restarted stage in the tube.
* `HgtStep`: the height `η` is the height of the cover at the landing, and the limit of the argument is a multiple of `2π`. So `η` lies in a countable list.
* `RestStep`: the restart. `WalkStep`: the tube, the partner, and the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Lnr (pl)

/-- **The stage alone**: a stage `Z` of the word `v` which starts between the two sides of a past, and an open set `N` about its path up to the time `T`. The real points of `N` other than
the root are no marks; their height is that of the side of the past, or `η`, and then the reading there is above `-2`. -/
structure Stem (k η : ℝ) (v : Word) (Z : Stage) (N : Set ℂ) (T : ℝ) : Prop where
  opening : openingWord v = Word.adjacent 0 0
  opn : IsOpen N
  zero : (0 : ℂ) ∈ N
  marks : ∀ x : ℝ, (x : ℂ) ∈ N → x ≠ 0 → x ∉ v.marks
  hgt : ∀ x : ℝ, (x : ℂ) ∈ N → x ≠ 0 → v.heights k x = (if x < 0 then -lam k else lam k) ∨ (v.heights k x = η ∧ (x < 0 → η < lam k) ∧ (0 < x → -lam k < η))
  time : T ∈ Ioo (0 : ℝ) 1
  start : Z.path.run 0 = pt 0
  simple : InjOn Z.path.run (Icc 0 T)
  path : ∀ o ∈ Icc 0 T, ∃ z ∈ N, 0 ≤ z.im ∧ Z.path.run o = pt z

/-- **The restarted stage along the curve `A`**: the chart `Ψ` with the argument `α` takes it to `A`, and its field is the field `g` in this chart. -/
structure Tail (k : ℝ) {W : Window} (g : Fld W) (A : ℝ → ℂ) (t a₀ η : ℝ) (v : Word) (Z : Stage) (h : HField) (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (N : Set ℂ) (κ : ℝ → ℝ) (l r : ℝ) : Prop
    extends Stem k η v Z N (κ r) where
  cont : ContinuousOn Ψ (N ∩ {z | 0 ≤ z.im})
  diff : DifferentiableOn ℂ Ψ (N ∩ H)
  inj : InjOn Ψ (N ∩ H)
  maps : MapsTo Ψ (N ∩ H) (points W)
  lift : Lift (N ∩ H) Ψ α
  fld : restrictField (win (N ∩ H)) h = coordField (win (N ∩ H)) Ψ α (chi k) g
  low : 0 < l
  left : l < t
  right : t < r
  high : r < 1
  clk : ContinuousOn κ (Icc l r)
  mono : StrictMonoOn κ (Icc l r)
  mem : MapsTo κ (Icc l r) (Ioo 0 1)
  run : ∀ o ∈ Icc l r, A o = Ψ (value (Z.path.run (κ o)))
  /-- A real point is on a side of the past, over the open half-plane, or on the line; the points on the line are an open set. -/
  real : ∀ x : ℝ, (x : ℂ) ∈ N → x ≠ 0 → 0 < (Ψ x).im ∨
    (v.heights k x = η ∧ Tendsto α (𝓝[H] (x : ℂ)) (𝓝 a₀) ∧ ∀ᶠ x' : ℝ in 𝓝 x, (Ψ x').im = 0)
  /-- The path does not come back to a side of the past. -/
  off : ∀ o ∈ Icc 0 (κ r), ∀ x : ℝ, x ≠ 0 → Z.path.run o = pt (x : ℂ) → (Ψ x).im = 0

/-- **A walk in a tube which is the path of the stage.** `G` is a field of the data `b` for the plan of one turn of the angle of the side `s`. -/
structure Twin (k : ℝ) (s : Side) (v : Word) (Z : Stage) (h : HField) (N : Set ℂ) (T : ℝ) (τ : Tube) (b : Steps) (G : HField) (σ : ℝ → ℝ) : Prop where
  good : τ.Good
  ext : ∃ F : SphereMap, ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧ (∀ z : ℂ, 0 ≤ z.im → F (pt z) = pt (τ.ψ z)) ∧ F pole ∈ half ∧
    ∀ w ∈ closure half, ∃ z ∈ N, F w = pt z
  valid : b.valid
  permits : b.permits k (pl s)
  root : (0 : ℝ) ∈ b.changes
  wall : ∀ x : ℝ, x ∉ b.changes → x ∉ τ.J → τ.ψ x ∈ H
  value : ∀ x ∈ τ.J, x ∉ b.changes → b.value x + s.θ * chi k = v.heights k (τ.ψ x).re
  simple : (Outward.result k b (pl s) G).state.past.Simple
  chord : halfChord (Outward.result k b (pl s) G).state.past
  fld : restrictField τ.V (shift G (s.θ * chi k)) = coordField τ.V τ.ψ τ.β (chi k) h
  clk : ContinuousOn σ (Icc 0 T)
  mono : StrictMonoOn σ (Icc 0 T)
  mem : MapsTo σ (Icc 0 T) (Ico 0 1)
  zero : σ 0 = 0
  run : ∀ o ∈ Icc 0 T, ∃ z : ℂ, (Outward.result k b (pl s) G).state.past.run (σ o) = pt z ∧ Z.path.run o = pt (τ.ψ z) ∧
    (z ∈ points τ.V ∨ ∃ y ∈ τ.J, z = (y : ℂ) ∧ ∃ r > 0, H ∩ ball (y : ℂ) r ⊆ points τ.V)

/-- **Part 1, the height at the landing.** The word of a ride has at `x₀` the height of the cover at the landing, moved by the angle; and the argument of the chart has a multiple of `2π`
as its limit on the line. -/
def HgtStep : Prop := ∀ p, Fit p → ∀ s : Side, ∃ E, FullS (dual p.K) E ∧ ∀ᵐ x ∂markedLaw p, ∀ W : Window, points W ⊆ H → InjOn (localCoord coneProjection) (points W) →
  ∀ w Y h, (w, (Y, h)) ∈ E → ∀ A t Φ a a₀ x₀ ρ ε κ, RealRide (dual p.K) (shift (Goi.plane p x W) (s.θ * chi (dual p.K))) A t w Y h Φ a a₀ x₀ ρ ε κ → ¬p.realMark (Φ x₀).re →
    (∃ n : ℤ, a₀ = n * (2 * π)) ∧ w.heights (dual p.K) x₀ = p.coverHeight (Φ x₀).re + s.θ * chi (dual p.K) - chi (dual p.K) * a₀

/-- **Part 2, the restart.** A ride through a real point can be restarted before it, so that the new stage is a sample of `E'`. All points of the new chart are points of the old one. -/
def RestStep : Prop := ∀ k, flowing k → ∀ E', FullS k E' → ∃ E, FullS k E ∧ ∀ w Y h, (w, (Y, h)) ∈ E → ∀ {W : Window}, points W ⊆ H → ∀ (g : Fld W) A t Φ a a₀ x₀ ρ ε κ,
  t ∈ Ioo (0 : ℝ) 1 → RealRide k g A t w Y h Φ a a₀ x₀ ρ ε κ →
    ∃ v Z h', (v, (Z, h')) ∈ E' ∧ ∃ Ψ α N κ' l r, Tail k g A t a₀ (w.heights k x₀) v Z h' Ψ α N κ' l r ∧
      ∀ z ∈ N, 0 ≤ z.im → Ψ z ∈ Φ '' ({z | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ)

/-- **Part 3, the walk.** The list `ℋ` of the heights is chosen before. Each stage of `E` with its set `N` has a tube with a walk in the tests `S'`. -/
def WalkStep : Prop := TubePartner → LocalGo → TubeExists → ∀ k, flowing k → ∀ ℋ : Set ℝ, ℋ.Countable → ∀ S' : WalkTests, Full k S' → ∀ s : Side, ∃ E, FullS k E ∧
  ∀ v Z h, (v, (Z, h)) ∈ E → ∀ η ∈ ℋ, ∀ N T, Stem k η v Z N T → ∃ τ b G σ, G ∈ S' b (pl s) ∧ Twin k s v Z h N T τ b G σ

end IGBlueprint.Lib.N72_8Fin.Tsn
