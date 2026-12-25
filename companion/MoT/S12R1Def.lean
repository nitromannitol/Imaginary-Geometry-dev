import QuantumZipper.Proofs.Complex.JSShadowRemovable

/-!
# Arcs with summable shadows (words for 12-R1, text Lemma 12.1)

A compact real interval `[a, b]` is cut into `2 ^ n` equal pieces. Over each piece stands its
centre point (at the height of the length of the piece). `IsShadowChart a b N F`: the map `F` is
conformal on the part of a neighbourhood `N` of `[a, b]` which lies in the upper half-plane,
continuous up to `[a, b]`, and the images of the segments from centre points to the centre points of
the parents have square sums which decay geometrically. `IsShadowArc A`: `A = F([a, b])` for such a
chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace MoT.S12R1

/-- The interval `[a, b]` as a subset of the plane. -/
def base (a b : ℝ) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc a b

/-- The centre point of the piece number `j` (from `0`) of the `2 ^ n` equal pieces of `[a, b]`:
over the midpoint of the piece, at the height of its length. Text: `mid(I) + i |I|`. -/
def cen (a b : ℝ) (n j : ℕ) : ℂ :=
  ((a + (j + 1 / 2) * ((b - a) / 2 ^ n) : ℝ) : ℂ) + (((b - a) / 2 ^ n : ℝ) : ℂ) * I

/-- The segment from the centre point of the piece `(n, j)` to that of its parent
`(n - 1, j / 2)`. -/
def seg (a b : ℝ) (n j : ℕ) : Set ℂ := segment ℝ (cen a b n j) (cen a b (n - 1) (j / 2))

/-- `F` is a chart with summable shadows over `[a, b]`, on the neighbourhood `N`.
Only the levels from some level on count, so no box over the whole interval has to lie in `N`. -/
structure IsShadowChart (a b : ℝ) (N : Set ℂ) (F : ℂ → ℂ) : Prop where
  lt : a < b
  isOpen : IsOpen N
  base_subset : base a b ⊆ N
  cont : ContinuousOn F (N ∩ {z | 0 < z.im} ∪ base a b)
  holo : DifferentiableOn ℂ F (N ∩ {z | 0 < z.im})
  inj : InjOn F (N ∩ {z | 0 < z.im})
  mapsTo : MapsTo F (N ∩ {z | 0 < z.im}) (F '' base a b)ᶜ
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∑ j ∈ Finset.range (2 ^ n), Metric.diam (F '' seg a b n j) ^ 2 ≤ C * (2 : ℝ) ^ (-(δ * n))

/-- An arc with summable shadows: the image of `[a, b]` under a chart as above. -/
def IsShadowArc (A : Set ℂ) : Prop :=
  ∃ (a b : ℝ) (N : Set ℂ) (F : ℂ → ℂ), IsShadowChart a b N F ∧ A = F '' base a b

end MoT.S12R1
