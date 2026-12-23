import IGBlueprint.Lib.N72_7FinDefs
import IGBlueprint.Lib.N72_5FinChd

/-!
# Node 72.7, the foot: the parts

Near the foot there is no mark and no point of the circle. So the path from an inner tip shortly before its visit to the foot is, near the foot, a path of the BARE word,
and only countably many walks are tested. In the frame of this path (root `0`, target infinity) the foot is a point `q < 0`, the first contact of the right side from the tip.

The walk to the root of the path does not follow the bank through the foot: its reading there is `k - 4 > -2`, so it bounces. The walk must have its target `m` on the lap,
beyond the foot. There its reading is `-2`: at the foot it stops, and then it runs along the lap to its target.

* `TurnStep` (`k < 4`, no path, no cone): the change of the target of a program, up to the foot, and the run along the line.
* `SideStep` (`K > 4`, bare word, no cone; from 42.2): the right side at a tip after the visit is the end of a tested program, and reaches the line first at the foot.
* `NearStep` (random, cone): the local picture at the foot.
* `CarryStep` (not random): from the walk and the picture to `Visit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full SecantLift passageField Chd bs lc fr)
open IGBlueprint.Lib.N47_2Fin (slitField)

/-! ### The walk with the target on the lap -/

/-- The program `u`, then the angle `θ` for ever. -/
def up (u : BoundaryPlan) (θ : ℝ) (s : Side) : BoundaryPlan := u ++ [foreverTurn θ s]

/-- The curve of a program. -/
def cu (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) : Curve := (Outward.result k b u h).state.past

/-- **The walk which turns at `q`.** `P` ends at `realPt q`. In the coordinate which has its infinity at `realPt m` (`targetMap m`) the program `u'`, then `θ`, in the field `G`
follows the end of `P` to `q`, and then runs along the line from `q` to `m`. -/
def Turned (k θ : ℝ) (s : Side) (m : ℝ) (b' : Steps) (u' : BoundaryPlan) (G : HField) (P : Curve) (q : ℝ) : Prop :=
  let R := cu k b' (up u' θ s) G
  halfChord R ∧ R.Simple ∧ ∃ κ₀ κ₁ κ : ℝ, 0 ≤ κ₀ ∧ κ₀ ≤ κ₁ ∧ κ₁ < κ ∧ κ < 1 ∧ R.part 0 κ₀ = cu k b' u' G ∧
    (∃ c ∈ Ico (0 : ℝ) 1, (R.part κ₁ κ).map (targetMap m) = P.part c 1) ∧ (R.part κ 1).map (targetMap m) = linePiece q m

/-- The program `u`, then `θ`, reaches the line beyond `m` first at `q`, after the end of `u`. -/
def Arrives (k : ℝ) (b : Steps) (u : BoundaryPlan) (θ : ℝ) (s : Side) (h : HField) (m c q : ℝ) : Prop :=
  let L := cu k b (up u θ s) h
  (Outward.result k b u h).state.done = false ∧ m < q ∧ L.run c = realPt q ∧
    (∃ c₀ ∈ Ico (0 : ℝ) c, L.part 0 c₀ = cu k b u h) ∧ c < 1 ∧
      ∀ t ∈ Ico (0 : ℝ) c, L.run t ≠ pole ∧ ∀ y : ℝ, L.run t = realPt y → y < m

/-- **The change of the target.** On the line from `m` to infinity the reading is `k - 4`; seen from the target `m` the sum there is `-2`. The tests of a plan use the own clock
of each stage, which changes with the target: so the plan changes too, in a countable set. -/
def TurnStep : Prop := ∀ (k : ℝ) (b : Steps) (u : BoundaryPlan) (θ : ℝ) (s : Side) (m : ℝ), flowing k → b.valid → (up u θ s).valid → b.permits k (up u θ s) →
  (∀ i ∈ u, i.θ < θ + π) → 0 < m → (∀ y : ℝ, m ≤ y → y ∉ b.changes ∧ b.reading k θ .right y = k - 4) →
  ∃ (b' : Steps) (𝒰 : Set BoundaryPlan), b'.valid ∧ 𝒰.Countable ∧ (∀ u' ∈ 𝒰, (up u' θ s).valid ∧ b'.permits k (up u' θ s)) ∧
    ∀ S : WalkTests, Full k S → ∀ᵐ h ∂b.law, ∀ c q : ℝ, Arrives k b u θ s h m c q →
      ∃ u' ∈ 𝒰, targetField k m h ∈ S b' (up u' θ s) ∧ Turned k θ s m b' u' (targetField k m h) ((cu k b (up u θ s) h).part 0 c) q

/-! ### The bare path -/

/-- The path of the bare word. -/
def bp (K : ℝ) (g : HField) : Curve := graphPath K .bare g

/-- `q < 0` is the last new point of the left line up to the time `v₁`; it is visited at the time `v₀`, and not again. -/
structure Extreme (X : Curve) (q v₀ v₁ : ℝ) : Prop where
  neg : q < 0
  mem : 0 < v₀ ∧ v₀ < v₁ ∧ v₁ < 1
  hit : X.run v₀ = realPt q
  last : ∀ t ∈ Icc (0 : ℝ) v₁, ∀ y : ℝ, X.run t = realPt y → q ≤ y
  once : ∀ t ∈ Ioc v₀ v₁, X.run t ≠ realPt q
  fin : ∀ t ∈ Icc (0 : ℝ) v₁, X.run t ≠ pole

/-- `A` ends at `q` and is on the edge of the domain of `X` up to `v₁` which has the line just before `q` on its boundary. -/
def Outer (X : Curve) (q v₁ : ℝ) (A : Curve) : Prop :=
  A.Simple ∧ A.finish = realPt q ∧ A.trace \ {realPt q} ⊆ half ∧
    ∃ D : Region, IsComp (half \ (X.part 0 v₁).trace) D ∧ (∃ ε > 0, realPt '' Ioo (q - ε) q ⊆ closure D) ∧ A.trace ⊆ frontier D

/-- The end of the program of `d` for the right side is the end of `A`, and it reaches the line first at `q`. -/
def Follows (K : ℝ) (g : HField) (d : Candidate) (q : ℝ) (A : Curve) : Prop :=
  ∃ c m₀ q' : ℝ, 0 < m₀ ∧ 0 < m₀ + d.x ∧ m₀ < q' ∧ fr d.x (realPt q') = realPt q ∧
    (∀ m : ℝ, m₀ ≤ m → m < q' → Arrives (dual K) (bs d K .bare) d.plan (Side.right).θ .right (slitField d K g) m c q') ∧
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ico (0 : ℝ) 1, (((lc d K .bare g .right).part 0 c).part r' 1).map (fr d.x) = A.part r 1

/-- **The right side of the bare path at its last new point of the line**, from countably many programs. -/
def SideStep : Prop := ∀ K : ℝ, 4 < K → ∃ B : Set Candidate, B.Countable ∧ (∀ d ∈ B, d.e = pole ∧ d.valid K .bare) ∧
  ∀ᵐ g ∂(Word.bare).field K, ∀ q v₀ v₁ : ℝ, Extreme (bp K g) q v₀ v₁ → ∀ A, Outer (bp K g) q v₁ A → ∃ d ∈ B, Follows K g d q A

/-- **All that is used of the walks**: one tested walk which follows the end of `A` to `q` and then turns to the line before `q`. -/
def Walked (K : ℝ) (S : WalkTests) (g : HField) (q : ℝ) (A : Curve) : Prop :=
  ∃ (x m q' : ℝ) (b' : Steps) (u' : BoundaryPlan) (P : Curve), 0 < m ∧ 0 < m + x ∧ m < q' ∧ fr x (realPt q') = realPt q ∧ b'.valid ∧
    (up u' (Side.right).θ .right).valid ∧ b'.permits (dual K) (up u' (Side.right).θ .right) ∧
    targetField (dual K) m (moveField hWin x 0 (centeredOut (dual K) g)) ∈ S b' (up u' (Side.right).θ .right) ∧
    Turned (dual K) (Side.right).θ .right m b' u' (targetField (dual K) m (moveField hWin x 0 (centeredOut (dual K) g))) P q' ∧
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ico (0 : ℝ) 1, (P.part r' 1).map (fr x) = A.part r 1

/-! ### The picture at the foot -/

/-- The chart of the picture in the outward coordinate (root at infinity), on the cover. -/
def oc (d : ConeCollision) (φ : SphereMap) : SphereMap := d.embed ∘ φ ∘ exchange

/-- **The picture at the foot.** `φ` takes the frame of the bare path to the root frame of the collision cover. In the outward coordinate the foot is `-q⁻¹`.
`wind`: `A` is the turn of the secants under the chart, with the diagonal `a`; along the lap the secants of the bank have the turn `A - π`. So `a` has no extra full turn. -/
structure Near (p : ConeProfile) (x : DiskPair) (d : ConeCollision) (g : HField) (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region)
    (q v₀ v₁ σ₀ σ₁ : ℝ) : Prop where
  ext : Extended φ half (φ '' half)
  inj : InjOn φ (closure half)
  sub : φ '' half ⊆ half
  cone : InjOn IGBlueprint.ConeCollision.raw (φ '' half)
  free : ∀ z ∈ closure half, d.embed (φ z) ∉ range realPt
  foot : φ (realPt q) = realPt d.foot
  line : ∃ ε > 0, ∀ y ∈ Icc (q - ε) (q + ε), φ (realPt y) ∈ realPt '' Ioo (-1) 0
  extr : Extreme (bp p.K g) q v₀ v₁
  mem : 0 ≤ σ₀ ∧ σ₀ < σ₁ ∧ σ₁ ≤ 1
  path : ((bp p.K g).part 0 v₁).map φ = d.future.part σ₀ σ₁
  alone : ∃ N ∈ 𝓝 (realPt d.foot), ∀ σ ∈ Icc (0 : ℝ) 1, d.future.run σ ∈ N → σ ∈ Icc σ₀ σ₁
  arg : Lift H (localCoord (oc d φ)) a
  opn : IsOpen O
  win : onSphere V = O ∩ half
  here : realPt (-q⁻¹) ∈ O
  field : restrictField V (centeredOut (dual p.K) g) = restrictField V (passageField p x (oc d φ) a)
  wind : ∃ α, SecantLift (banks p x .right) α ∧ ∃ ρ > 0, ∃ A : ℂ × ℂ → ℝ, (∀ z ∈ H, A (z, z) = a z) ∧
    (let B := {z : ℂ | 0 ≤ z.im ∧ ‖z - (-q⁻¹ : ℝ)‖ < ρ}
     let Δ := {z : ℂ × ℂ | z.1 ∈ B ∧ z.2 ∈ B ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)}
     ContinuousOn A Δ ∧ ∀ z ∈ Δ, z.1 ≠ z.2 → ArgOf (A z) ((localCoord (oc d φ) z.2 - localCoord (oc d φ) z.1) / (z.2 - z.1))) ∧
    ∀ y₁ y₂ : ℝ, y₂ < y₁ → y₁ ≤ -q⁻¹ → -q⁻¹ - ρ < y₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t₁ = oc d φ (realPt y₁) →
      (banks p x .right).run t₂ = oc d φ (realPt y₂) → α t₁ t₂ = A (y₁, y₂) - π

/-- **The picture at the foot exists**, with a field in any given full set of the bare law. -/
def NearStep : Prop := ∀ p, Fit p → ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), Near p x d g φ a V O q v₀ v₁ σ₀ σ₁

/-- **From the walk of the bare path to the bank** (not random). -/
def CarryStep : Prop := ∀ p (S : WalkTests) (x : DiskPair) (d : ConeCollision), Fit p → N72_3Fin.Good p x.1 → shape p x (banks p x) → Cur p S x d →
  ∀ (g : HField) (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), Near p x d g φ a V O q v₀ v₁ σ₀ σ₁ →
    (∀ A, Outer (bp p.K g) q v₁ A → Walked p.K S g q A) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Visit p S x .right (banks p x .right) t

end IGBlueprint.Lib.N72_7Fin.Fot
