import IGBlueprint.Lib.N27_1_WallOrder
import IGBlueprint.Lib.N27_1_WallMatched
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def wallCollar (V : Window) (k : ℝ) (e : Side) (y : ℝ) (f : ℂ → ℂ) (a m : ℂ → ℝ)
    (t : ℝ) : Prop :=
  (∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) ∧ wallLimit k e y f a m t

/-- IG 27.1 card 212: one observation carries the chart fit and the word matching. -/
theorem MatchedObs {V obs : Window} {f : ℂ → ℂ} {a m : ℂ → ℝ} {e : Side} {y k : ℝ} (hy : y ∈ e.ray) (hv : Greenian V)
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hf : MapsTo f IGBlueprint.H (points V)) (ha : Lift IGBlueprint.H f a)
    (hm : Harmonic (points V) m) (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |m (f z) - chi k * a z| ≤ M)
    (ho : IsRegion (points obs)) (hc : IsCompact (closure (points obs)))
    (hs : points obs ⊆ IGBlueprint.H)
    (h0 : (0 : ℝ) ∈ interior (Corridor.mk hWin obs 0 y f a).contacts)
    (h1 : y ∈ interior (Corridor.mk hWin obs 0 y f a).contacts)
    (hl : ∀ u ∈ (Corridor.mk hWin obs 0 y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u-r) (u+r), wallCollar V k e y f a m t) :
    let C := Corridor.mk hWin obs 0 y f a
    (∀ u ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (u-r) (u+r),
      ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) ∧
    C.fits V ∧ C.matched k (wallWord k e y) m ∧ (wallWord k e y).ordered := by
  intro C
  have hy0 : (0:ℝ) ≠ y := (wallPoint_ne hy).symm
  have hlim : ∀ u ∈ (Corridor.mk hWin obs 0 y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u-r) (u+r), ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q) :=
    fun u hu => let ⟨r, hr, h⟩ := hl u hu
      ⟨r, hr, fun t ht => (h t ht).1⟩
  have hfit : (Corridor.mk hWin obs 0 y f a).fits V :=
    fits_of_halfPlane hv hd hi hf ha ho hc hs hy0 h0 h1 hlim
  refine ⟨hlim, hfit, WallMatched hfit hm hb (fun u hu => ?_), (WallOrder hy).1⟩
  obtain ⟨r, hr, h⟩ := hl u hu
  exact ⟨r, hr, fun t ht => (h t ht).2⟩

end IGBlueprint.Lib.N27_1
