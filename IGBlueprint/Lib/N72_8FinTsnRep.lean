import IGBlueprint.Lib.N72_8FinRebDefs

/-!
# Node 72.8, `TurnSeen`: the proposed repair of `CutStage` (U8TS)

The route of FBR8 (round 2) needs three facts on the cut stage which the text of `CutStage` does not give. They are added here, in new texts; nothing of
`N72_8FinRebDefs` is changed.
* `stay`: the path of the stage stays in a smaller half disc of the receiver from its root up to the time `σ r`. `Rigid` of 62.8 compares two paths only up to the
  first exit from a ball in which the fields agree, and the field of the stage is the field of the banks only on the cap. Without `stay` the path may leave the
  cap before `σ l` and come back, and then it says nothing on the line from the cut.
* `CutTimeR … A`: the piece of the walk of the old side covers the times `A` of the old side (in `CutStageR`: all times of the base), and it is ONE strand of the
  walk from the cut to its end (`Outward.step` number `m` draws it). The turned walk is compared with the stage in the chart of the lap's walk, so the window of
  that walk must contain the lap through the landing; and node 5.3 takes a path of ONE word, while a turn of an outward walk may restart its strand at a real point.
* `landUpR_of`: the repaired parts give `LandRealUp` as before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- `CutTime`, and in addition: the piece covers the times `A` of `B`, and from the cut to its end it is drawn by ONE step of the outward walk. -/
def CutTimeR (p : ConeProfile) (T : WalkTests) (x : DiskPair) (B : Curve) (τ : ℝ) (A : Set ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) τ, ∃ r ∈ Ioo τ 1, A ⊆ Ioo l r ∧ ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan) (O : Region) (V : Window) (G : HField),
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
        ∃ v ∈ Ioo q w, f (R.run v) = B.run τ ∧ (∃ (m₀ e₀ ρ₀ m e ρ : ℚ) (o₀ : ℝ),
          IsLeast {o : ℝ | value (R.run o) ∈ closedBall ((m₀ : ℂ) + (e₀ : ℂ) * Complex.I) ρ₀} o₀ ∧
          IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ closedBall ((m : ℂ) + (e : ℂ) * Complex.I) ρ} v) ∧
        ∃ j : ℕ, ∃ s₀ ∈ Icc (0 : ℝ) v, ∃ s₁ ∈ Icc w 1,
          (Outward.atStage (dual p.K) b u G j).state.past = R.part 0 s₀ ∧ (Outward.atStage (dual p.K) b u G (j + 1)).state.past = R.part 0 s₁

theorem CutTimeR.cutTime {p : ConeProfile} {T : WalkTests} {x : DiskPair} {B : Curve} {τ : ℝ} {A : Set ℝ} (h : CutTimeR p T x B τ A) : CutTime p T x B τ := by
  obtain ⟨l, hl, r, hr, -, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, hθ, c, hc, q, hq, w, hw,
    k1, k2, k3, k4, v, hv, k5, k6, -⟩ := h
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, hθ, c, hc, q, hq, w, hw,
    k1, k2, k3, k4, v, hv, k5, k6⟩

/-- **`CutStage` with the repair**: the path stays in a smaller half disc up to `σ r`, and the walk of the cut covers the base and is one strand there. -/
structure CutStageR (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) (R : Receiver) (q : ℝ)
    (W : Window) (l r : ℝ) (σ ν : ℝ → ℝ) : Prop extends CutStage p S x d s X t Y R q W l r σ ν where
  stay : ∃ ρ ∈ Ioo 0 R.radius, ∀ o ∈ Icc 0 (σ r), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ Y.X.path.run o = pt z
  cutR : CutTimeR p S x (d.old .right) (ν 0) (ν '' R.base)

def CutAtR (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) : Prop :=
  ∃ R q W l r σ ν, CutStageR p S x d s X t Y R q W l r σ ν

theorem CutAtR.cutAt {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {X : Curve} {t : ℝ} {Y : HeldStage}
    (h : CutAtR p S x d s X t Y) : CutAt p S x d s X t Y := by
  obtain ⟨R, q, W, l, r, σ, ν, h⟩ := h
  exact ⟨R, q, W, l, r, σ, ν, h.toCutStage⟩

/-- `LandJoin` with the repaired stage. -/
def LandJoinR : Prop := ∀ p, Fit p → ∃ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P ∧
  ∀ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ n g, (x, g) ∈ G n ∧ CutAtR p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g)

/-- `TurnSeen` with the repaired stage. -/
def TurnSeenR : Prop := ∀ p, Fit p → ∀ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P →
  ∀ S' : WalkTests, Full (dual p.K) S' → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∃ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) ∧
    ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
      ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∀ n g, (x, g) ∈ G n →
        CutAtR p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g) → Seen p S' x s (banks p x s) t

theorem turnSeenR_of (h : TurnSeen) : TurnSeenR := by
  intro p hp w P hF S' hS'
  obtain ⟨S₀, hS₀, G, hG, hT⟩ := h p hp w P hF S' hS'
  refine ⟨S₀, hS₀, G, hG, fun S hS hle => ?_⟩
  filter_upwards [hT S hS hle] with x hx hf hs d hd s t ht hr n g hg hc
  exact hx hf hs d hd s t ht hr n g hg hc.cutAt

theorem landJoin_of (h : LandJoinR) : LandJoin := by
  intro p hp
  obtain ⟨w, P, hF, hJ⟩ := h p hp
  refine ⟨w, P, hF, fun G hG S hS => ?_⟩
  filter_upwards [hJ G hG S hS] with x hx hf hs d hd s t ht hr
  obtain ⟨n, g, hg, hc⟩ := hx hf hs d hd s t ht hr
  exact ⟨n, g, hg, hc.cutAt⟩

/-- **The repaired parts give `LandRealUp`**, as `landUp_of`. -/
theorem landUpR_of (h1 : LandJoinR) (h2 : TurnSeenR) : LandRealUp := by
  intro p hp S' hS'
  obtain ⟨w, P, hF, hJ⟩ := h1 p hp
  obtain ⟨S₀, hS₀, G, hG, hT⟩ := h2 p hp w P hF S' hS'
  refine ⟨S₀, hS₀, fun S hS hle => ?_⟩
  filter_upwards [hJ G hG S hS, hT S hS hle] with x ha hb hf hs d hd s t ht hr
  obtain ⟨n, g, hg, hΨ⟩ := ha hf hs d hd s t ht hr
  exact hb hf hs d hd s t ht hr n g hg hΨ

theorem landSeenR_of_parts (h1 : LandJoinR) (h2 : TurnSeenR) (h3 : CopyReal) (h4 : CurDown) : LandRealSeen :=
  landSeen_of (landUpR_of h1 h2) h3 h4

end IGBlueprint.Lib.N72_8Fin
