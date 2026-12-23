import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N69_3FinJhl

/-!
# Node 72.8, `StartStage`: the parts

`WalkFam`: a countable family of held stages whose paths are the walks of 72.7 through the start of the lap. `RimStep`: near the start of the lap the diameter of the half disc of `Near`
is the old right side, on both sides. These texts use neither `N72_7FinAbsDefs` nor `N72_7FinOldA`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T markedLaw markedWord banks shape)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full passageField mE)
open IGBlueprint.Lib.N72_7Fin (Near Lands Cur cap)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- `N72_8Fin.Fam` for one word. -/
structure Fams (p : ConeProfile) (w : Word) (P : ℕ → Measure (DiskPair × HField)) : Prop where
  fin : ∀ n, IsFiniteMeasure (P n)
  law : ∀ n, (P n).map Prod.fst ≪ markedLaw p
  held : ∀ n, heldLaw (dual p.K) (P n) fun y => heldS (dual p.K) (w, 0) y.2

/-- **The path `X` runs along the left bank through the start of the lap**, in the chart `f`; `h` is the field of the stage. -/
structure Thr (p : ConeProfile) (x : DiskPair) (t : ℝ) (f : SphereMap) (a : ℂ → ℝ) (h : HField) (X : Curve) : Prop where
  lift : Lift H (localCoord f) a
  fld : restrictField cap h = shift (restrictField cap (passageField p x f a)) (Side.left.θ * chi (dual p.K))
  simple : X.Simple
  half : halfChord X
  run : ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ∃ q w : ℝ, 0 ≤ q ∧ q < w ∧ w ≤ 1 ∧ (X.part q w).trace ⊆ pt '' Metric.ball 0 (1 / 4) ∧
    (X.part q w).map f = (banks p x .left).part l r

/-- **The walks through the start of the lap as held stages**, for cuts as late as one likes. -/
def WalkFam : Prop := ∀ p, Fit p → crit p.K < p.c → ∃ (W : Word) (q : ℝ) (P : ℕ → Measure (DiskPair × HField)), -2 < q ∧ (∀ r, 0 ≤ r → W.cum .left r = q) ∧ Fams p W P ∧
  ∀ Γ : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ Γ n) → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
    x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∀ v₀ < T p x.1, ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (a : ℂ → ℝ), v₀ < v ∧ (v : ℝ≥0) < T p x.1 ∧ Near p x v y ρ f ∧ Lands p x v y ρ f d.lap.start ∧
        ∃ n g, (x, g) ∈ Γ n ∧ Thr p x t f a g (heldS (dual p.K) (W, 0) g).X.path

/-- **The diameter is the old right side** near the point `s` of the diameter which goes to the start of the lap. The clock `ν` runs against the diameter; for `u > s` it is on the lap, before
its end, and for `u < s` on the remainder of the old side. -/
def RimStep : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
  ∀ d : IGBlueprint.ConeCollision, Cur p S x d → ∃ v₀ < T p x.1, ∀ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap), v₀ < v → (v : ℝ≥0) < T p x.1 → Near p x v y ρ f →
    ∀ s ∈ Ioo (-(1 / 2) : ℝ) 0, f (realPt s) = d.lap.start → (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s))) →
      ∃ δ > 0, ∃ ν : ℝ → ℝ, ContinuousOn ν (Ioo (s - δ) (s + δ)) ∧ StrictAntiOn ν (Ioo (s - δ) (s + δ)) ∧ MapsTo ν (Ioo (s - δ) (s + δ)) (Ioo 0 1) ∧
        (d.old .right).run (ν s) = d.lap.finish ∧ ∀ u ∈ Ioo (s - δ) (s + δ), coneProjection (f (realPt u)) = coneProjection ((d.old .right).run (ν u))

end IGBlueprint.Lib.N72_8Fin.Sst
