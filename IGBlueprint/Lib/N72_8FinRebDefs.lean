import IGBlueprint.Lib.N72_8FinRealDefs
import IGBlueprint.Lib.N72_8FinRayDefs

/-!
# Node 72.8: the real landings by a walk which is turned at a cut of the old lap (texts of the parts; review FBR8, second round)

No step is made at the landing. The route is the one of the source text (proof of `prop:lowparentwitness`, IG.tex 28214-28300):
* in the collision disk the bank joins, before the landing, the line of its own angle which starts at a cut `z` of the old lap (node 5.2); this line is a held stage
  whose root is the cut (`CutStage`, `LandJoin`);
* in a chart which has both sides of the lap, the walk of the lap is stopped at the cut and turned to the angle of the bank. Given the lap beyond the cut, the turned
  walk is the path of the field on the right of the lap, for the whole path and through all its contacts with the lap, also those on the line (node 5.3, sealed).
  The two charts of the right side of the lap at the cut differ by a real conformal germ, so the stage and the turned walk agree (`Rigid`). This is `TurnSeen`.
* `CutTime`: the cut is a stopping rule of the walk of the lap in the coordinates of its own chart (two closed rational balls), so that the turned walks are countably many
  plans for each plan of the lap, and their tests can be put into the tests of the lap.
* `landUp_of`: the two give that the bank is seen at each real landing off the copy of the lap. `landSeen_of`: with `CopyReal` and `CurDown`, for all full tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Goi (plane)

/-- **`τ` is a time of a cut of `B`**: near `τ` the curve `B` (an old right side) follows a clear walk of the tests `T`, and the point at `τ` is the first point of the walk in a
closed rational ball of the half-plane of the walk, after its first point in another one. -/
def CutTime (p : ConeProfile) (T : WalkTests) (x : DiskPair) (B : Curve) (τ : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) τ, ∃ r ∈ Ioo τ 1, ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan) (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    (∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (N72_5Fin.passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = Side.right.θ+π-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        N72_5Fin.Calibrated f a B R (Ioo l r) (Ioo q w) ∧
        ∃ v ∈ Ioo q w, f (R.run v) = B.run τ ∧ ∃ (m₀ e₀ ρ₀ m e ρ : ℚ) (o₀ : ℝ),
          IsLeast {o : ℝ | value (R.run o) ∈ closedBall ((m₀ : ℂ) + (e₀ : ℂ) * Complex.I) ρ₀} o₀ ∧
          IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ closedBall ((m : ℂ) + (e : ℂ) * Complex.I) ρ} v

/-- **The stage `Y` starts at a cut of the old right side and runs along `X` through its time `t`.** The half disc of `R` has its centre at the root of the stage. Its base runs
along the old right side, with the clock `ν`; the root goes to a point over the open disc, at a time of a cut of the old side (`CutTime`).
The word of the stage reads `q` on the base ahead of the root and `-2 - q` behind it. Only the open half disc goes into the window `W`; the base may meet the circle, and at
the time `t` the path is on the base ahead of the root. -/
structure CutStage (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) (R : Receiver) (q : ℝ)
    (W : Window) (l r : ℝ) (σ ν : ℝ → ℝ) : Prop where
  ctr : R.center = 0
  rad : 0 < R.radius
  low : -2 < q
  fwd : OpenReading Y.w R.s (R.base ∩ R.s.ray) q
  back : OpenReading Y.w R.s.opp (R.base ∩ R.s.opp.ray) (-2 - q)
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  up : points W ⊆ H
  proj : InjOn (localCoord coneProjection) (points W)
  into : MapsTo R.F (onSphere R.cap) (onSphere W)
  fld : restrictField R.cap Y.h = coordField R.cap (localCoord R.F) R.arg (chi (dual p.K)) (shift (plane p x W) (s.θ * chi (dual p.K)))
  time : 0 < l ∧ l < t ∧ t < r ∧ r < 1
  clk : ContinuousOn σ (Icc l r)
  mono : StrictMonoOn σ (Icc l r)
  maps : MapsTo σ (Icc l r) (Ioo 0 1)
  at_ : ∃ y ∈ R.base ∩ R.s.ray, Y.X.path.run (σ t) = realPt y
  run : ∀ v ∈ Icc l r, Y.X.path.run (σ v) ∈ R.rim ∧ R.F (Y.X.path.run (σ v)) = X.run v
  oldc : ContinuousOn ν R.base
  oldm : ∀ a ∈ R.base, ∀ b ∈ R.base, R.s.sign * a < R.s.sign * b → ν a < ν b
  oldi : MapsTo ν R.base (Ioo 0 1)
  old : ∀ v ∈ R.base, coneProjection (R.F (realPt v)) = coneProjection ((d.old .right).run (ν v))
  root : R.F (realPt 0) ∈ half
  cut : CutTime p S x (d.old .right) (ν 0)

def CutAt (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) : Prop :=
  ∃ R q W l r σ ν, CutStage p S x d s X t Y R q W l r σ ν

/-- **R1. Before each real landing the bank joins a held stage which starts at a cut of the old lap, and runs with it through the landing** (in the collision disk; off the
copy of the lap). -/
def LandJoin : Prop := ∀ p, Fit p → ∃ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P ∧
  ∀ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ n g, (x, g) ∈ G n ∧ CutAt p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g)

/-- **R2. A bank which runs with such a stage through a real landing is seen there**: the walk of the old lap, turned at the cut, is the stage. The tests of the walks of
the old sides are below `S₀`, which may depend on the tests `S'` of the walk that is asked for. -/
def TurnSeen : Prop := ∀ p, Fit p → ∀ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P →
  ∀ S' : WalkTests, Full (dual p.K) S' → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∃ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) ∧
    ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
      ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∀ n g, (x, g) ∈ G n →
        CutAt p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g) → Seen p S' x s (banks p x s) t

/-- The bank is seen at each real landing before the seam, off the copy of the lap; the tests of the old sides are below `S₀`. -/
def LandRealUp : Prop := ∀ p, Fit p → ∀ S' : WalkTests, Full (dual p.K) S' → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧
  ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → Seen p S' x s (banks p x s) t

theorem landUp_of (h1 : LandJoin) (h2 : TurnSeen) : LandRealUp := by
  intro p hp S' hS'
  obtain ⟨w, P, hF, hJ⟩ := h1 p hp
  obtain ⟨S₀, hS₀, G, hG, hT⟩ := h2 p hp w P hF S' hS'
  refine ⟨S₀, hS₀, fun S hS hle => ?_⟩
  filter_upwards [hJ G hG S hS, hT S hS hle] with x ha hb hf hs d hd s t ht hr
  obtain ⟨n, g, hg, hΨ⟩ := ha hf hs d hd s t ht hr
  exact hb hf hs d hd s t ht hr n g hg hΨ

/-- **R3. The current disk for sharper tests** (from `old_all`: the old sides of a record follow the walks of every full family of tests). -/
def CurDown : Prop := ∀ p, Fit p → ∀ S S₁ : WalkTests, Full (dual p.K) S → Full (dual p.K) S₁ → (∀ b u, S₁ b u ⊆ S b u) →
  ∀ᵐ x ∂markedLaw p, ∀ d : IGBlueprint.ConeCollision, Cur p S x d → Cur p S₁ x d

/-- The real landings before the seam, for all full tests (the text of `LandReal` with `Seen`). -/
def LandRealSeen : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y z : ℝ, (banks p x s).run t = d.embed (realPt y) →
    (banks p x s).run t = realPt z → Seen p S x s (banks p x s) t

theorem landSeen_of (h : LandRealUp) (h3 : CopyReal) (h4 : CurDown) : LandRealSeen := by
  intro p hp S hS
  obtain ⟨S₀, hS₀, hU⟩ := h p hp S hS
  have hS₁ : Full (dual p.K) fun b u => S b u ∩ S₀ b u := full_inter hS hS₀
  filter_upwards [hU _ hS₁ (fun b u => inter_subset_right), h3 p hp S hS, h4 p hp S _ hS hS₁ (fun b u => inter_subset_left)]
    with x k1 k3 k4 hf hs d hd s c hc ec t ht y z ey ez
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2⟩
  by_cases hcp : p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)
  · obtain ⟨-, rfl, -⟩ := id hcp
    exact k3 hf hs d hd t ht1 ⟨c, hc, ec, ht, y, z, ey, ez, iff_of_true trivial hcp⟩
  · exact k1 hf hs d (k4 d hd) s t ht1 ⟨c, hc, ec, ht, y, z, ey, ez, iff_of_false not_false hcp⟩

theorem landSeen_of_parts (h1 : LandJoin) (h2 : TurnSeen) (h3 : CopyReal) (h4 : CurDown) : LandRealSeen :=
  landSeen_of (landUp_of h1 h2) h3 h4

end IGBlueprint.Lib.N72_8Fin
