import IGBlueprint.Lib.N72_8FinTsnRep

/-!
# Node 72.8, `TurnSeenR`: second repair of the cut stage (U8TS, round 3)

Found while typing the parts of `TurnSeenR`. The stage is compared with the turned walk through
`Rigid` (62.8) in the pocket chart of 5.3, on a half disc of radius in `(ρ, R.radius)` (`stay`). Three facts are missing in `CutStageR`:
* `sl` (side): `R.s = .left`. With `oldm` this puts the cap on the RIGHT of the old side (lap time grows to the left along the base), where 5.3 has its pockets.
  `recv` (U8GM, `N72_8FinLstGeo`) has `s = .left`.
* `inside` (the cap in the chart of the cut): each point of the cap is seen in `O ∩ half`, off the whole walk of the cut. Without it the field of the stage is not
  tied to the field `G` of the walk (`G = passageField` only on `V`), and parts of the walk (earlier turns, the part after `w`) may lie in the cap, so the cap is not
  in one pocket. For `recv` the cap is in the future domain (`d.embed`), which the old walk does not meet; `O` contains a neighbourhood of the piece, so a small radius
  (cut close to the landing) gives it.
* `s₀ ≤ q` (the whole piece is one strand, not only the part from the cut): the base behind the root is read on the slit near `0`; a restart there is a site of the
  slit data at a random point, which no fixed partner data can copy. U8LJ (`OneS`): "the whole piece is one strand".
New texts only; nothing of others is changed. `landSeenT_of_parts`: the parts with these texts give `LandRealSeen` as before.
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

/-- `CutTimeR` with the cap `K` seen in the chart off the walk, and the whole piece one strand (`s₀ ≤ q`). -/
def CutTimeT (p : ConeProfile) (T : WalkTests) (x : DiskPair) (B : Curve) (τ : ℝ) (A : Set ℝ) (K : Region) : Prop :=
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
      (∀ z ∈ K, ∃ y ∈ O ∩ half, y ∉ R.trace ∧ coneProjection (f y) = coneProjection z) ∧
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        N72_5Fin.Calibrated f a B R (Ioo l r) (Ioo q w) ∧
        ∃ v ∈ Ioo q w, f (R.run v) = B.run τ ∧ (∃ (m₀ e₀ ρ₀ m e ρ : ℚ) (o₀ : ℝ),
          IsLeast {o : ℝ | value (R.run o) ∈ closedBall ((m₀ : ℂ) + (e₀ : ℂ) * Complex.I) ρ₀} o₀ ∧
          IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ closedBall ((m : ℂ) + (e : ℂ) * Complex.I) ρ} v) ∧
        ∃ j : ℕ, ∃ s₀ ∈ Icc (0 : ℝ) q, ∃ s₁ ∈ Icc w 1,
          (Outward.atStage (dual p.K) b u G j).state.past = R.part 0 s₀ ∧ (Outward.atStage (dual p.K) b u G (j + 1)).state.past = R.part 0 s₁

theorem CutTimeT.cutTimeR {p : ConeProfile} {T : WalkTests} {x : DiskPair} {B : Curve} {τ : ℝ} {A : Set ℝ} {K : Region} (h : CutTimeT p T x B τ A K) :
    CutTimeR p T x B τ A := by
  obtain ⟨l, hl, r, hr, hA, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, hθ, -, c, hc, q, hq, w, hw,
    k1, k2, k3, k4, v, hv, k5, k6, j, s₀, hs₀, s₁, hs₁, k7⟩ := h
  exact ⟨l, hl, r, hr, hA, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, hθ, c, hc, q, hq, w, hw,
    k1, k2, k3, k4, v, hv, k5, k6, j, s₀, ⟨hs₀.1, hs₀.2.trans hv.1.le⟩, s₁, hs₁, k7⟩

/-- **`CutStageR` with the second repair**: the cap is on the right of the old side (`sl`), it is seen in the chart of the cut off its walk, and the whole piece is one
strand (`cutT`). -/
structure CutStageT (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) (R : Receiver) (q : ℝ)
    (W : Window) (l r : ℝ) (σ ν : ℝ → ℝ) : Prop extends CutStageR p S x d s X t Y R q W l r σ ν where
  sl : R.s = .left
  cutT : CutTimeT p S x (d.old .right) (ν 0) (ν '' R.base) (R.F '' onSphere R.cap)

def CutAtT (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) : Prop :=
  ∃ R q W l r σ ν, CutStageT p S x d s X t Y R q W l r σ ν

theorem CutAtT.cutAtR {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {X : Curve} {t : ℝ} {Y : HeldStage}
    (h : CutAtT p S x d s X t Y) : CutAtR p S x d s X t Y := by
  obtain ⟨R, q, W, l, r, σ, ν, h⟩ := h
  exact ⟨R, q, W, l, r, σ, ν, h.toCutStageR⟩

def LandJoinT : Prop := ∀ p, Fit p → ∃ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P ∧
  ∀ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ n g, (x, g) ∈ G n ∧ CutAtT p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g)

def TurnSeenT : Prop := ∀ p, Fit p → ∀ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P →
  ∀ S' : WalkTests, Full (dual p.K) S' → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∃ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) ∧
    ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
      ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∀ n g, (x, g) ∈ G n →
        CutAtT p S x d s (banks p x s) t (heldS (dual p.K) (w n, 0) g) → Seen p S' x s (banks p x s) t

theorem turnSeenT_of (h : TurnSeenR) : TurnSeenT := by
  intro p hp w P hF S' hS'
  obtain ⟨S₀, hS₀, G, hG, hT⟩ := h p hp w P hF S' hS'
  refine ⟨S₀, hS₀, G, hG, fun S hS hle => ?_⟩
  filter_upwards [hT S hS hle] with x hx hf hs d hd s t ht hr n g hg hc
  exact hx hf hs d hd s t ht hr n g hg hc.cutAtR

theorem landJoinR_of (h : LandJoinT) : LandJoinR := by
  intro p hp
  obtain ⟨w, P, hF, hJ⟩ := h p hp
  refine ⟨w, P, hF, fun G hG S hS => ?_⟩
  filter_upwards [hJ G hG S hS] with x hx hf hs d hd s t ht hr
  obtain ⟨n, g, hg, hc⟩ := hx hf hs d hd s t ht hr
  exact ⟨n, g, hg, hc.cutAtR⟩

theorem landUpT_of (h1 : LandJoinT) (h2 : TurnSeenT) : LandRealUp := by
  intro p hp S' hS'
  obtain ⟨w, P, hF, hJ⟩ := h1 p hp
  obtain ⟨S₀, hS₀, G, hG, hT⟩ := h2 p hp w P hF S' hS'
  refine ⟨S₀, hS₀, fun S hS hle => ?_⟩
  filter_upwards [hJ G hG S hS, hT S hS hle] with x ha hb hf hs d hd s t ht hr
  obtain ⟨n, g, hg, hΨ⟩ := ha hf hs d hd s t ht hr
  exact hb hf hs d hd s t ht hr n g hg hΨ

theorem landSeenT_of_parts (h1 : LandJoinT) (h2 : TurnSeenT) (h3 : CopyReal) (h4 : CurDown) : LandRealSeen :=
  landSeen_of (landUpT_of h1 h2) h3 h4

end IGBlueprint.Lib.N72_8Fin
