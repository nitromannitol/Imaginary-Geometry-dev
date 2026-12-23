import IGBlueprint.Lib.N14_1FinTrcFwdCen
import IGBlueprint.Lib.N11_1Wid

/-!
# The gate lemma: two chords whose regions agree beyond a cut

`h` is a chart of the common part of the two regions beyond a cut `β = h [-1, 1]`; the chords start in this part, at `h ∞`. The
parts behind the cut are arbitrary. A gate of a fixed size is found next to the cut on the common side, so the laws of the paths up to
the first visit of a closed set are comparable, as long as the paths stay away from the cut.

"Away" and "wide" are measured by two test functions with bounded energy, `u` and `v`:
* `u` is `1` on the cut and `0` on the paths (and on banks which lead from the marks to the start of the chords);
* `v` separates the two banks next to the cut: it is `0` on one bank and `1` on the other one, as far as the bank is not already
  joined to the start of the chords by a set on which `u` is `0`.

Both functions may be fixed before the curves, for instance as cutoffs of the level or of the distance from a fixed compact
set. So the constant depends on the energies, the bounds of `v` and of the words, only. The banks may be any curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

/-- `h` is a chart of a part of the region of `d` beyond the cut `h [-1, 1]`, with the start of the chord at `∞`. The map `e` is
the embedding in the coordinates of the half planes. -/
structure Beyond (d : ChordData) (h e : SphereMap) : Prop where
  good : d.good
  legal : d.w.legal
  sem : Sem e
  inj : InjOn e (closure half)
  eq : ∀ p ∈ closure half, d.f (e p) = h p
  top : e pole = pt 0
  cut : ∀ x : ℝ, |x| < 1 → e (realPt x) ∈ half
  bank : ∀ x : ℝ, 1 ≤ |x| → e (realPt x) ∉ half

/-- The point `z` is joined to the start of the chords by a set on which `u` is `0`. -/
def Joined (u : ℂ → ℝ) (h : SphereMap) (z : Sph) : Prop :=
  ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pole ∈ K ∧ z ∈ K ∧ ∀ p ∈ K, ext u (h p) = 0

/-- Two chords with a common part beyond a cut. `N`, `B` bound the words, `E` the energies, `B₁` the gradient of `v` and `ρ` its
support. The sign `σ` says on which bank `v` is `0`. -/
structure Cut (N : ℕ) (B E B₁ ρ : ℝ) (d d' : ChordData) (h e e' : SphereMap) (u v : ℂ → ℝ) (σ : ℝ) : Prop where
  fst : Beyond d h e
  snd : Beyond d' h e'
  bdd : d.bounded N B
  bdd' : d'.bounded N B
  tu : Tfn u E
  one : ∀ x : ℝ, |x| ≤ 1 → ext u (h (realPt x)) = 1
  tv : Tfn v E
  grad : ∀ z, ‖fderiv ℝ v z‖ ≤ B₁
  supp : ∀ z ∈ tsupport v, ‖z‖ ≤ ρ
  sgn : σ = 1 ∨ σ = -1
  low : ∀ x : ℝ, 1 < x → ext v (h (realPt (σ * x))) = 0 ∨ Joined u h (realPt (σ * x))
  high : ∀ x : ℝ, 1 < x → ext v (h (realPt (-(σ * x)))) = 1 ∨ Joined u h (realPt (-(σ * x)))
  mark : ∀ x : ℝ, 1 ≤ |x| → (e (realPt x) = pole ∨ ∃ m ∈ d.w.marks, e (realPt x) = realPt m) → Joined u h (realPt x)
  mark' : ∀ x : ℝ, 1 ≤ |x| → (e' (realPt x) = pole ∨ ∃ m ∈ d'.w.marks, e' (realPt x) = realPt m) → Joined u h (realPt x)
  read : ∀ x : ℝ, 1 ≤ |x| → d.sameReading d' (e (realPt x)) (e' (realPt x))
  goal : (∃ z ∈ closure half, e z = pole ∧ e' z = pole) ∨ (pole ∉ e '' closure half ∧ pole ∉ e' '' closure half)

/-- **The gate lemma.** The laws of the paths up to the first visit of `V`, on the paths which stay away from the cut, are
comparable, with a constant which depends on the bounds only. -/
def CutL (k : ℝ) : Prop := ∀ (N : ℕ) (B E B₁ ρ : ℝ), 0 < B → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
  ∀ d d' h e e' u v σ, Cut N B E B₁ ρ d d' h e e' u v σ → ∀ V : Set Sph, IsClosed V → h pole ∉ V →
    ∀ A : Set Curve, MeasurableSet A → (∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0) →
      d.law k {c | c.through V ∈ A} ≤ M * d'.law k {c | c.through V ∈ A}

end IGBlueprint.Lib.N14_1FinTrcFwd
