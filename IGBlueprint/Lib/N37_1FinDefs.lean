import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N32_2Closed
import IGBlueprint.Lib.N30_1FinRuleSwap

/-!
# Node 37.1: the separate steps

The source is the ray `γ` from `0` in the domain `U`. Up to a live time it is a ray `y` of a good plane conic field (node 29.12).
In a disc away from `0` the field of the domain is an ordinary plane field `g`. The walls are the rays of `g` of two opposite
angles `φ₁`, `φ₂` from finitely many dyadic points (the marks of the contour of node 32.2). The two angles are generic
(`Generic`), so that the source never has a common arc with a wall.

Each step is a `def … : Prop` and stands alone.
* `CellStep`: finitely many marks of the contour separate any two points of a disc which are not close.
* `SwapStep`: if the wall crosses the source, the source crosses the wall.
* `LineStep`: a path which crosses no lift of a wall in an interval of time stays on one side of it, and is off it at most times.
* `PassStep`: hence a passage of diameter at least `δ` crosses one of finitely many walls.
* `CountStep`: the source crosses the part of a wall in a compact set a bounded number of times, also at returns of the wall. The
  bound does not depend on the plane field `H` which carries the source.
* `GoodStep`: the fields are good almost surely.
* `ReturnStep`: infinitely many returns to a disc give any number of disjoint passages.
* `EscapeStep`: escape from a neighborhood of every point except `0` gives escape from every compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N32_1Fin (World pth Lf Rt rays)
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N29_12Fin (con Pln Gd Fits Lab Near Smp)
open IGBlueprint.Lib.N25_6Fin (posAt)

/-- The paths have no common arc, in either direction, at their common points in `N`. -/
def NoArc (x y : ℝ → ℂ) (N : Set ℂ) : Prop :=
  ∀ s t, x s = y t → x s ∈ N → ¬ Co x y s t ∧ ¬ Co x (neg y) s (-t)

/-- The angle `φ` is not the angle of the source on any sheet. -/
def Generic (p : Seed) (φ : ℝ) : Prop := ∀ m n : ℤ, φ * p.σ ≠ m * p.r + n * period p.q

section Det

/-- **Finitely many marks separate the points of a disc which are not close.** -/
def CellStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → ∀ c T, Full e e' S c T → ∀ (o : ℂ) (ρ δ : ℝ), 0 < δ →
  ∃ Z ⊆ dyadicSeeds ⊤, Z.Finite ∧ ∀ p ∈ ball o ρ, ∀ q ∈ ball o ρ, δ ≤ dist p q → ∃ v ∈ Z, ∀ d, Alt (e v) (e' v) d →
    (p ∈ closure (Lf e e' d v) ∧ q ∈ closure (Rt e e' d v)) ∨ (p ∈ closure (Rt e e' d v) ∧ q ∈ closure (Lf e e' d v))

/-- **Crossing is symmetric** in an open set without common arcs. -/
def SwapStep : Prop := ∀ (x y : ℝ → ℂ) (N : Set ℂ), Continuous x → Continuous y → (∀ t, LocArc x t) → (∀ t, LocArc y t) →
  IsOpen N → NoArc x y N → ∀ s t, x s ∈ N → XP y x t s → XP x y s t

/-- **One side of each lift.** `b` is a logarithm of the path `y` about `v`. -/
def LineStep : Prop := ∀ (e : PlaneRay) (v : ℂ) (y b : ℝ → ℂ) (N : Set ℂ), Nice e → Continuous b → prj v b = y →
  (∀ t, LocArc y t) → IsOpen N → NoArc y (pos e v) N → ∀ u w, u < w → y '' Icc u w ⊆ N →
  (∀ t ∈ Icc u w, ∀ s, ¬ XP y (pos e v) t s) → ∀ i,
    interior ({t | b t ∈ range (line e i)} ∩ Icc u w) = ∅ ∧
    ((∀ t ∈ Icc u w, b t ∉ upSet (line e i)) ∨ ∀ t ∈ Icc u w, b t ∉ downSet (line e i))

/-- **A passage crosses one of finitely many walls.** -/
def PassStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → ∀ c T, Full e e' S c T → ∀ (o : ℂ) (ρ δ : ℝ), 0 < δ →
  ∃ Z ⊆ dyadicSeeds ⊤, Z.Finite ∧ ∀ y : ℝ → ℂ, Continuous y → (∀ t, LocArc y t) → (∀ v ∈ Z, ∀ t, y t ≠ v) →
    (∀ v ∈ Z, NoArc y (pth e v) (ball o ρ) ∧ NoArc y (pth e' v) (ball o ρ)) →
    ∀ a b, a < b → y '' Icc a b ⊆ ball o ρ → δ ≤ dist (y a) (y b) →
      ∃ v ∈ Z, ∃ t ∈ Icc a b, ∃ s, XP y (pth e v) t s ∨ XP y (pth e' v) t s

/-- **Returns give passages.** `T n` are the exits from the levels. -/
def ReturnStep : Prop := ∀ (y : ℝ → ℂ) (T : ℕ → ℝ) (o : ℂ) (r : ℝ), 0 < r → Monotone T →
  ContinuousOn y {t | ∃ n, t ≤ T n} → (∀ᶠ n in atTop, y (T n) ∉ closedBall o (2 * r)) →
  (∀ i, ∃ t, (∃ n, t ≤ T n) ∧ T i < t ∧ y t ∈ ball o r) →
  ∃ a b : ℕ → ℝ, ∀ i, a i < b i ∧ b i < a (i + 1) ∧ (∃ n, b i ≤ T n) ∧ y '' Icc (a i) (b i) ⊆ closedBall o (2 * r) ∧
    r ≤ dist (y (a i)) (y (b i))

/-- **Local escape gives escape**, also from a compact set which contains the source. -/
def EscapeStep : Prop := ∀ (y : ℝ → ℂ) (T : ℕ → ℝ) (A : Set ℂ), IsOpen A → (0 : ℂ) ∈ A → Monotone T →
  ContinuousOn y {t | ∃ n, t ≤ T n} → (∀ K ⊆ A, IsCompact K → ∀ᶠ n in atTop, y (T n) ∉ K) →
  (∀ o ∈ A, o ≠ 0 → ∃ r > 0, ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → y t ∉ ball o r) →
  ∀ K ⊆ A, IsCompact K → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → y t ∉ K

end Det

section Fields

/-- **The source and one wall.** `h` is the field of the domain, `g` the plane field which it is in the disc `L`, `H` a plane
conic field which carries the source. The angles `φ + i * period / σ` are those of the wall on the other sheets. -/
def CountStep : Prop := ∀ (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ)
  (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), p.good → Generic p φ →
  ∀ (U : Window) (h : Fld U) (L : Lab) (g : PlaneField), L.ok U → Gd hk hG F φ 0 g → Fits p.q p h L g →
  ∀ v ∈ dyadicSeeds ⊤, ∀ K ⊆ points L.win, IsCompact K → ∃ M : ℕ, ∀ (H : PlaneField) (N : Window),
    (∀ i : ℤ, Pln hk hG F (φ + i * period p.q / p.σ) 0 Φ S 0 H) → L.win ≤ N → N ≤ U → fieldCongr p.r (restrictField N h) (restrictField N H) →
    NoArc (pos (con Φ 0 H) 0) (ln F φ v g) (points L.win) ∧
    {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) (ln F φ v g) q.1 q.2 ∧ ln F φ v g q.2 ∈ K}.encard ≤ (M : ℕ∞)

/-- A good plane conic field for both angles on all sheets; the source misses the marks. -/
structure Src {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ₁ φ₂ : ℝ)
    (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray) (H : PlaneField) : Prop where
  fst : ∀ i : ℤ, Pln hk hG F (φ₁ + i * period p.q / p.σ) 0 Φ S 0 H
  snd : ∀ i : ℤ, Pln hk hG F (φ₂ + i * period p.q / p.σ) 0 Φ S 0 H
  off : ∀ v ∈ dyadicSeeds ⊤, ∀ t, pos (con Φ 0 H) 0 t ≠ v

/-- A good ordinary plane field with its contour. -/
structure Wal {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ₁ φ₂ : ℝ)
    (g : PlaneField) : Prop where
  fst : Gd hk hG F φ₁ 0 g
  snd : Gd hk hG F φ₂ 0 g
  world : World k (rays F φ₁ g) (rays F φ₂ g) (dyadicSeeds ⊤)
  full : ∃ c T, Full (rays F φ₁ g) (rays F φ₂ g) (dyadicSeeds ⊤) c T

/-- **Almost sure goodness.** -/
def GoodStep : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → ∀ hk : flowing p.q, properData U m →
  ∃ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ₁ φ₂ : ℝ) (Φ : WPField p.r → PlaneRay)
    (S : ℝ → PlaneField → Ray), Generic p φ₁ ∧ Generic p φ₂ ∧ ∀ᵐ x ∂maximal p U m,
      Near p Φ 0 (Src hk hG F φ₁ φ₂ Φ S) x.2 x.1 ∧ N25_1Fin.Rg p (around U 0) x.1 ∧ Fine (around U 0) x.1 ∧
      ∀ L : Lab, L.ok U → ∃ g, Wal hk hG F φ₁ φ₂ g ∧ Fits p.q p x.2 L g

end Fields

end IGBlueprint.Lib.N37_1Fin
