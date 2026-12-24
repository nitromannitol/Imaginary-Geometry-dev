import IGBlueprint.Lib.PrintedP10bJordan
import IGBlueprint.Lib.P10bChartLaw

/-! # Theorems 4.1 and 4.6 of Imaginary Geometry IV in other domains

The change of chart for the line from the singular point, and the two sides in a Jordan domain. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- Change of chart for the line from the singular point: the line of the new field in the new domain
is the image of the line in the disk, up to the first exit from every compact window. -/
theorem p10b_ray_chart (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (hℓ : ChartTurn (InteriorChart.mk dWin V f g a) ℓ) (θ : ℝ) :
    let c := InteriorChart.mk dWin V f g a
    let q := p.sourceSeed
    let m := chartMean c q p.sourceMean ℓ
    HasLawOn (gffLaw dWin p.sourceMean) (chartField c q ℓ) (gffLaw V m) ∧
    ∃ G : Fld V → Ray, RaySample (.proper V m) q (gffLaw V m) 0 θ id G ∧
      ∀ B, exitWindow B dWin → ∀ᵐ h ∂gffLaw dWin p.sourceMean,
        (Ray.stop V (c.image B) (G (chartField c q ℓ h))).exitPath (c.image B) =
          ((Ray.stop dWin B (p.sourceRay θ h)).exitPath B).map (atInfinity f) :=
  p10b_ray_chart_of P10bChart.chartExitLaw p hp hr V f g a ℓ hc hℓ θ

/-- The two sides in a Jordan domain `D = V + z`, seen from `z` and targeted at `y`, the image of the
opening. The chart `f` is for the domain translated to `0`, and `F` is its extension to the closed disk.
Each side is the image `Y` of the side `Z` of the disk. Up to the first exit from every compact window it
is the line of the field of the domain. All of it runs from `z` to `y` in the closure of `D`. Its points are
the images of the points of `Z`, and such an image lies on the boundary of `D` exactly when the point of `Z`
projects to the circle. At every inner time `Y` follows a walk of its angle: a piece of `Y` around that time
is the image of a walking piece of `Z`. A curve is read at constant clock speed, so `Y` and `Z` do not share
their times. Simple is said of the side `Z` in the cover, not of `Y`. -/
theorem p10b_jordan (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (hℓ : ChartTurn (InteriorChart.mk dWin V f g a) ℓ)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) (s : Side) :
    let c := InteriorChart.mk dWin V f g a
    let q := p.sourceSeed
    let m := chartMean c q p.sourceMean ℓ
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    let D : Region := translate z '' onSphere V
    let y : Sph := translate z (F (pt 1))
    (∃ G : Fld V → Ray, RaySample (.proper V m) q (gffLaw V m) 0 (s.θ+π) id G ∧
      ∀ B, exitWindow B dWin → ∀ᵐ x ∂p.markedLaw,
        ∃ t ∈ Ioo (0 : ℝ) 1, ((p.banks x s).map Φ).part 0 t =
          ((Ray.stop V (c.image B) (G (chartField c q ℓ (-x.2)))).exitPath (c.image B)).map
            (translate z)) ∧
    ∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw,
      let Z := p.banks x s
      let Y := Z.map Φ
      p.Graph T x s Z ∧ Y.start = pt z ∧ Y.finish = y ∧
      (∀ t ∈ unitInterval, Y.run t ∈ closure D) ∧ Y.trace = Φ '' Z.trace ∧
      (∀ t ∈ unitInterval,
        Φ (Z.run t) ∈ frontier D ↔ coneProjection (Z.run t) ∉ disc) ∧
      ∀ t' ∈ Ioo (0 : ℝ) 1, ∃ l' ∈ Ioo (0 : ℝ) t', ∃ r' ∈ Ioo t' 1, ∃ l r : ℝ,
        p.Passes T x (s.θ+π) Z l r ∧ Y.part l' r' = (Z.part l r).map Φ :=
  p10b_jordan_of P10bChart.chartExitLaw p hp hr V f g a ℓ hc hℓ F hF hFi hFf z s

end IGBlueprint.PrintedIV
