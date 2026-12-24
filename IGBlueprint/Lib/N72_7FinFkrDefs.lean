import IGBlueprint.Lib.N72_7FinFnrSpt
import IGBlueprint.Lib.N72_7FinFtuFin

/-!
# Node 72.7, the foot at the critical weight: the parts

At `p.c = crit p.K` the path after the collision fills the line on the side of its mark: it visits all of `[0, 1 + foot]`, in this order. The right wall is the left wall one turn
down, so near the foot the right bank is the left side of the path near `1 + foot`, one turn down. There the path is the path of the word `Wc` (one mark of the critical weight at `0`
on the right), from a landing of a level `s < 1 + foot` on. Its left side comes to the line first at `Q` (the place of `1 + foot`), and then runs along the line to the root: the
target of the walk need not be changed. One turn down the field is higher by `π χ` and the angle is lower by `π`: this is the walk of the right bank.

The turn `e` of the chart in the outward coordinate tends to `-2π` on the line right of the root (it is `0` on the left).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

/-- **The passage through the foot at the critical weight.** -/
def FootCrit : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Visit p S x .right (banks p x .right) t

namespace Fkr

open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut Sees one)
open IGBlueprint.Lib.N72_5Fin (bs fr)
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu)
open IGBlueprint.Lib.N72_7Fin.Fnr (Et aft rootField)
open QuantumZipper (H)

/-- One mark of the critical weight at the root, on the right. -/
def Wc (K : ℝ) : Word := .one .right 0 (crit K)

/-- The path of this word. -/
def cp (K : ℝ) (g : HField) : Curve := graphPath K (Wc K) g

/-! ### One chord: the walk on its left side -/

/-- `Q > 0` is the last new point of the right line up to the time `v₁`; it is visited at the time `v₀`, and not again. -/
structure ExtremeP (X : Curve) (Q v₀ v₁ : ℝ) : Prop where
  pos : 0 < Q
  mem : 0 < v₀ ∧ v₀ < v₁ ∧ v₁ < 1
  hit : X.run v₀ = realPt Q
  last : ∀ t ∈ Icc (0 : ℝ) v₁, ∀ y : ℝ, X.run t = realPt y → y ≤ Q
  once : ∀ t ∈ Ioc v₀ v₁, X.run t ≠ realPt Q
  fin : ∀ t ∈ Icc (0 : ℝ) v₁, X.run t ≠ pole

/-- `A` ends at `Q` and is on the edge of the domain of `X` up to `v₁` which has the line just beyond `Q` on its boundary. -/
def OuterP (X : Curve) (Q v₁ : ℝ) (A : Curve) : Prop :=
  A.Simple ∧ A.finish = realPt Q ∧ A.trace \ {realPt Q} ⊆ half ∧
    ∃ D : Region, IsComp (half \ (X.part 0 v₁).trace) D ∧ (∃ ε > 0, realPt '' Ioo Q (Q + ε) ⊆ closure D) ∧ A.trace ⊆ frontier D

/-- `L` follows, after its part `C`, the end of `A` to `Q`, and then the line from `Q` to the root. The frame of `L` is moved by `x₀`. -/
def Along (x₀ : ℝ) (C L : Curve) (Q : ℝ) (A : Curve) : Prop :=
  halfChord L ∧ L.Simple ∧ ∃ κ₀ κ₁ κ : ℝ, 0 ≤ κ₀ ∧ κ₀ ≤ κ₁ ∧ κ₁ < κ ∧ κ < 1 ∧ L.part 0 κ₀ = C ∧
    (∃ c ∈ Ico (0 : ℝ) 1, (L.part κ₁ κ).map (fr x₀) = A.part c 1) ∧ (L.part κ 1).map (fr x₀) = linePiece Q 0

/-- **The left side at a tip after the visit of `Q`**, from countably many programs. -/
def SideP : Prop := ∀ K : ℝ, 4 < K → ∃ B : Set Candidate, B.Countable ∧ (∀ d ∈ B, d.e = pole ∧ d.valid K (Wc K)) ∧
  ∀ᵐ g ∂(Wc K).field K, ∀ Q v₀ v₁ : ℝ, ExtremeP (cp K g) Q v₀ v₁ → ∀ A, OuterP (cp K g) Q v₁ A →
    ∃ d ∈ B, Along d.x (cu (dual K) (bs d K (Wc K)) d.plan (slitField d K g)) (cu (dual K) (bs d K (Wc K)) (up d.plan (Side.left).θ .left) (slitField d K g)) Q A

/-- **A walk of lower angle in a higher field** is the same curve, almost surely (no path, no cone). The plan changes, as its tests read the angles. -/
def AngleStep : Prop := ∀ (k : ℝ) (b : Steps) (u : BoundaryPlan) (θ a : ℝ) (s : Side), flowing k → b.valid → (up u θ s).valid → b.permits k (up u θ s) →
  ∃ u' : BoundaryPlan, (up u' (θ - a) s).valid ∧ (b.withHeight (a * chi k)).permits k (up u' (θ - a) s) ∧
    ∀ᵐ h ∂b.law, cu k (b.withHeight (a * chi k)) u' (shift h (a * chi k)) = cu k b u h ∧
      cu k (b.withHeight (a * chi k)) (up u' (θ - a) s) (shift h (a * chi k)) = cu k b (up u θ s) h

/-- **All that is used of the walks**: one tested walk of the angle of the right side, in the field which is higher by `π χ`. -/
def WalkedP (K : ℝ) (S : WalkTests) (g : HField) (Q : ℝ) (A : Curve) : Prop :=
  ∃ (x₀ : ℝ) (b' : Steps) (u' : BoundaryPlan),
    let G := shift (moveField hWin x₀ 0 (centeredOut (dual K) g)) (π * chi (dual K))
    b'.valid ∧ (up u' (Side.right).θ .left).valid ∧ b'.permits (dual K) (up u' (Side.right).θ .left) ∧ G ∈ S b' (up u' (Side.right).θ .left) ∧
      Along x₀ (cu (dual K) b' u' G) (cu (dual K) b' (up u' (Side.right).θ .left) G) Q A

/-! ### The picture near the copy of the foot -/

/-- **The picture near `1 + foot`**, in turns: `Fnr.Spot` with the word `Wc`, on the other side of the root. -/
structure SpotP (p : ConeProfile) (w : ℝ) (d : ConeCollision) (g : HField) (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region)
    (Q v₀ v₁ σ₀ σ₁ : ℝ) : Prop where
  ext : Extended φ half (φ '' half)
  inj : InjOn φ (closure half)
  sub : φ '' half ⊆ half
  foot : φ (realPt Q) = realPt (1 + d.foot)
  line : ∃ ε > 0, ∀ y ∈ Icc (Q - ε) (Q + ε), φ (realPt y) ∈ realPt '' Ioo 0 1
  extr : ExtremeP (cp p.K g) Q v₀ v₁
  mem : 0 ≤ σ₀ ∧ σ₀ < σ₁ ∧ σ₁ ≤ 1
  path : ((cp p.K g).part 0 v₁).map φ = d.future.part σ₀ σ₁
  alone : ∃ N ∈ 𝓝 (realPt (1 + d.foot)), ∀ σ ∈ Icc (0 : ℝ) 1, d.future.run σ ∈ N → σ ∈ Icc σ₀ σ₁
  turn : Lift H (localCoord (φ ∘ exchange)) e
  flat : Tendsto e (𝓝[H] ((-Q⁻¹ : ℝ) : ℂ)) (𝓝 (-(2 * π)))
  opn : IsOpen O
  win : onSphere V = O ∩ half
  here : realPt (-Q⁻¹) ∈ O
  field : restrictField V (centeredOut (dual p.K) g) = restrictField V (rootField p w d.field (localCoord (φ ∘ exchange)) e)

/-- `t` is the first time at which the lifted path is on the line at or beyond the level `s > 0`. -/
def LanP (r : Radial) (s : ℝ) (t : ℝ≥0) : Prop :=
  (∃ y : ℝ, s ≤ y ∧ cv r t = y) ∧ ∀ t' < t, ∀ y : ℝ, cv r t' = y → y < s

/-- **The two sides of the tip at a landing.** The mark is at the tip; right of it is the free line, at least up to `l`. -/
structure FlankAt (r : Radial) (t : ℝ≥0) (l : ℝ) : Prop where
  gap : r.oneGap t = 0
  inj : InjOn (Et r t) {z | ∃ ζ : ℂ, z = pt ζ ∧ 0 ≤ ζ.im}
  line : ∃ ν : ℝ → ℝ, StrictMonoOn ν (Ico 0 l) ∧ ∀ θ ∈ Ico 0 l, Et r t (realPt θ) = realPt (ν θ) ∧ ν θ ∈ Ioo (0 : ℝ) 1

/-- What is used of the path: `1 + q` is visited once, and up to this visit the landings have a free line of one length. -/
def Flanks (r : Radial) (q : ℝ) : Prop := (∃! t : ℝ≥0, cv r t = ((1 + q : ℝ) : ℂ)) ∧
  ∃ l > 0, ∀ s ∈ Ioc (0 : ℝ) (1 + q), ∀ t, LanP r s t → FlankAt r t l

/-- **The landings on the side of the mark** (path only). -/
def FlankP : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d →
  Flanks (fut p x).1 d.foot

/-- **The start of a pair as a sample of `Wc`**, in the chart `m`: `Fnr.Start` with the two sides of the root exchanged. -/
structure StartAt (p : ConeProfile) (δ ρ : ℝ) (u : DiskPair) (g : HField) (m : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (κ : ℝ) : Prop where
  ext : Extended m half (m '' half)
  inj : InjOn m (closure half)
  sub : m '' half ⊆ half
  small : m '' closure half ⊆ pt '' Metric.ball 0 δ
  zero : m (pt 0) = pt 0
  pos : 0 < κ
  real : ∃ μ : ℝ → ℝ, StrictMonoOn μ (Icc (-κ) κ) ∧ ∀ y ∈ Icc (-κ) κ, m (realPt y) = realPt (μ y)
  near : ∀ z ∈ closure half, ∀ c : ℂ, ‖c‖ < ρ → m z = pt c → ∃ ζ : ℂ, z = pt ζ ∧ ‖ζ‖ < κ
  onto : ∀ c : ℂ, 0 ≤ c.im → ‖c‖ < ρ → pt c ∈ m '' closure half
  upper : (cp p.K g).trace ⊆ closure half
  new : ∀ ε > 0, ∃ v ∈ Ioo (0 : ℝ) ε, ∃ y > 0, (cp p.K g).run v = realPt y
  path : ∀ t : ℝ≥0, 0 < t → (∀ s ≤ t, ‖cv u.1 s‖ < ρ) → ∃ α : ℝ≥0 → ℝ, ContinuousOn α (Icc 0 t) ∧ StrictMonoOn α (Icc 0 t) ∧ α 0 = 0 ∧ α t < 1 ∧
    ∀ s ∈ Icc 0 t, m ((cp p.K g).run (α s)) = pt (cv u.1 s)
  turn : Lift H (localCoord (m ∘ exchange)) e
  flat : ∀ y ∈ Ioo 0 κ, Tendsto e (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 (-(2 * π)))
  opn : IsOpen O
  win : onSphere V = O ∩ half
  here : ∀ y ∈ Ioo 0 κ, realPt (-y⁻¹) ∈ O
  field : restrictField V (centeredOut (dual p.K) g) = restrictField V (rootField p (u.1.W 0) u.2 (localCoord (m ∘ exchange)) e)

/-- There is such a chart, with a sample in `𝒢`. -/
def StartsAt (p : ConeProfile) (𝒢 : Set HField) (δ ρ : ℝ) (u : DiskPair) : Prop :=
  ∃ g ∈ 𝒢, ∃ m e V O κ, StartAt p δ ρ u g m e V O κ

/-- **The start of a pair with its mark at the driver** (law). -/
def StartP : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Wc p.K).field p.K, g ∈ 𝒢) → ∀ δ > 0, ∃ ρ > 0, ∃ 𝒜 : Set DiskPair,
  MeasurableSet 𝒜 ∧ (∀ w, ∀ᵐ u ∂one p w, u ∈ 𝒜) ∧ ∀ u ∈ 𝒜, StartsAt p 𝒢 δ ρ u

/-- **The strong Markov property at the landings with the mark at the tip** (law). -/
def MarkovP : Prop := ∀ p, Fit p → ∀ 𝒜 : Set DiskPair, MeasurableSet 𝒜 → (∀ w, ∀ᵐ u ∂one p w, u ∈ 𝒜) →
  ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ s : ℚ, 0 < (s : ℝ) → ∀ t, LanP (fut p x).1 s t →
    (fut p x).1.oneGap t = 0 → Sees (· ∈ 𝒜) (aft p (fut p x) t)

/-- **From the starts at the landings to the picture** (not random). -/
def GlueP : Prop := ∀ p, Fit p → ∀ (𝒢 : Set HField) (x : DiskPair), N72_3Fin.Good p x.1 → ∀ d : ConeCollision, Fut p (fut p x) d →
  Flanks (fut p x).1 d.foot →
  (∀ n : ℕ, ∃ ρ > 0, ∀ s : ℚ, (s : ℝ) ∈ Ioc 0 (1 + d.foot) → ∀ t, LanP (fut p x).1 s t → StartsAt p 𝒢 (1 / ((n : ℝ) + 1)) ρ (aft p (fut p x) t)) →
  ∀ N ∈ 𝓝 (realPt (1 + d.foot)), ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ),
    SpotP p ((fut p x).1.W 0) d g φ e V O Q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N

/-! ### One turn down -/

/-- The left wall, up to the line, is the right wall one turn up. -/
def Copied (d : ConeCollision) : Prop := ∃ t ∈ Ioo (0 : ℝ) 1, (d.walls .left).part 0 t = (d.walls .right).map (translate 1)

/-- **At the critical weight the left wall is the right wall one turn up**, up to the copy of the foot. -/
def WallCopy : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d → Copied d

/-- **From the picture near the copy of the foot to the right bank at the foot** (not random). -/
def CarryP : Prop := ∀ p (S : WalkTests) (x : DiskPair) (d : ConeCollision), Fit p → p.c = crit p.K → N72_3Fin.Good p x.1 → shape p x (banks p x) → Cur p S x d → Copied d →
  ∃ N ∈ 𝓝 (realPt (1 + d.foot)), ∀ (g : HField) (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ), (cp p.K g).trace ⊆ closure half →
    SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁ → φ '' closure half ⊆ N → (∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Visit p S x .right (banks p x .right) t

end Fkr
end IGBlueprint.Lib.N72_7Fin
