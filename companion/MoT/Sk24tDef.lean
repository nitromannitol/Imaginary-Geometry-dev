import IGBlueprint.S32Contour
import MoT.Anc4Def
import MoT.ForBase

/-!
# Words for the second half of Section 24: a bead with a tag on its right bank, and what is observed of it

The strip of the text is read in `ℍ` by `z = e^ω`: opening mark `0`, closing mark `∞`, lower edge = positive ray = right bank. A *tagged bead* is a
pair `(h, t)`, `h` a field in `(ℍ; 0, ∞)`, `t > 0` a point of the right bank; its law is `Sk24.tagBead γ`, and `y > R` is `Sk24.longBead γ R`. By a dilation the tag is put at `e^v` (`atTag`). In 24.6 only `v = 1`
is used (, part 2: the text's auxiliary random `v ∈ [1,2]` is not needed), so all charts are functions of the tagged bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk24t

open MoT.Anc MoT.For

/-! ## Drifts -/

/-- `c = (k-2)/γ`, the drift magnitude of the beads of the thin wedge of weight `w = 2 - k/2` (the forest range `2 < k < 4`). -/
abbrev cDr (γ : ℝ) : ℝ := -wedgeDrift γ (2 - γ ^ 2 / 2)

/-- `d = Q - γ`, the drift magnitude of the ordinary disk. -/
abbrev dDr (γ : ℝ) : ℝ := wedgeDrift γ 2

/-- `λ_* = p - 1 = 4/k - 1 = 2d/γ`. -/
abbrev lamS (γ : ℝ) : ℝ := 2 * wedgeDrift γ 2 / γ

/-! ## The field with a point (24.4) -/

/-- The free field on `ℍ` pinned on the unit semicircle: the strip field `G` of the text, with average zero on the vertical through `0`. -/
def freeH : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

/-- The mean of `eq:pointstrip` in `ℍ`: `-a|log|z|| + b K(z, e^v)` and the coordinate change `-Q log|z|`; `b K(z, e^v) = -γ log|z - e^v| + γ log⁺|z| + γ v⁺`. -/
def tagMean (γ a v : ℝ) (z : ℂ) : ℝ :=
  -(a * |Real.log ‖z‖|) - Q γ * Real.log ‖z‖ - γ * Real.log ‖z - (Real.exp v : ℝ)‖ + γ * max (Real.log ‖z‖) 0 + γ * max v 0

/-- `G - a|Re ·| + b K(·, v) + u`, read in `ℍ`; the tag is at `e^v`. -/
def tagFld (γ a v : ℝ) (G : HField) (u : ℝ) : HField := shift (G + regular hWin (tagMean γ a v)) u

/-- The tagged bead `(h, t)` in the chart in which the tag is at `e^v`. -/
def atTag (γ v : ℝ) (q : HField × ℝ) : HField := chg γ hWin (mulChart ((q.2 * Real.exp (-v) : ℝ) : ℂ)) q.1

/-- A function of (field, marked point of the real line) which does not depend on the chart `(ℍ; 0, ∞)`. -/
def ChartFree (γ : ℝ) (F : HField × ℝ → ℝ≥0∞) : Prop :=
  ∀ (h : HField) (t s : ℝ), 0 < s → F (chg γ hWin (mulChart (s : ℂ)) h, t / s) = F (h, t)

/-! ## The sampling form (24.6, first step) -/

/-- `x₀`: the length of the left bank, which is opposite to the tag, for `u = 0`. -/
def x0 (γ : ℝ) (G : HField) : ℝ≥0∞ := bankTotal γ (tagFld γ (cDr γ) 1 G 0) .left

/-- `y₀`: the length of the bank of the tag for `u = 0`. -/
def y0 (γ : ℝ) (G : HField) : ℝ≥0∞ := bankTotal γ (tagFld γ (cDr γ) 1 G 0) .right

/-- The law of `(G, W)`, not normalized: `G` biased by `x₀^{-λ_*}`, and `W` independent with density `w^{λ_*-1} e^{-w}`. -/
def tagMod (γ : ℝ) : Measure (HField × ℝ) :=
  (freeH.withDensity fun G => x0 γ G ^ (-lamS γ)).prod
    ((volume.restrict (Ioi (0 : ℝ))).withDensity fun w => ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)))

/-- The field of the sampling form, tag at `e`: `u = b⁻¹ log (W/x₀)`. -/
def modFld (γ : ℝ) (p : HField × ℝ) : HField := tagFld γ (cDr γ) 1 p.1 (2 / γ * Real.log (p.2 / (x0 γ p.1).toReal))

/-- The part of the right bank near the tag: the image of `{|z| < 1}`, `z = ζ - e`. -/
def nearTag : Set ℝ := Ioo (Real.exp 1 - 1) (Real.exp 1 + 1)

/-! ## The field near the tag -/

/-- The unit half-disk. -/
abbrev halfUnit : Window := ballWin hWin 1

/-- The field near the tag, in the coordinate `z = ζ - e`, `|z| < 1`. -/
def nearFld (γ : ℝ) (k : HField) : Fld halfUnit := restrictField halfUnit (chg γ hWin (affChart 1 (Real.exp 1)) k)

/-- The path with maximum `m > 0`, read from the maximum by two independent `R^{2,d}` (`hat`): `τ ↦ m + hat (L - τ)`, where `L` is the last zero of
`m + hat`. It starts at `0`, and has its maximum `m` at the time `L`. -/
def pathMax (d m : ℝ) (b : TwoSided) (τ : ℝ≥0) : ℝ := m + hat 2 d b (lastTime (fun x => m + hat 2 d b x) 0 - τ)

/-- The same as an element of the space of paths. -/
def pathMaxC (d : ℝ) (q : ℝ × TwoSided) : HalfPath := Lev.toC (pathMax d q.1 q.2)

/-- `d e^{-dm} dm` on `m > 0`: the law of the maximum of `√2 B_τ - d τ`. -/
def expLaw (d : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun m => ENNReal.ofReal (d * Real.exp (-(d * m)))

/-! ## The tagged bead given the maximum near the tag (24.N14, N15) -/

/-- The time `L` of the maximum: the last zero of `M + hat`. In the coordinate `e^L (ζ - e)` the maximum is on the unit semicircle. -/
def maxTime (d : ℝ) (b : TwoSided) (M : ℝ) : ℝ := lastTime (fun x => M + hat 2 d b x) 0

/-- The field `k` (tag at `e`) in the coordinate `e^L (ζ - e)`, in the half-disk of radius `e^L`, the image of `{|ζ - e| < 1}`. -/
def zoomFld (γ L : ℝ) (k : HField) : Fld (ballWin hWin (Real.exp L)) :=
  restrictField (ballWin hWin (Real.exp L)) (chg γ hWin (affChart (Real.exp (-L)) (Real.exp 1)) k)

/-- **The sampling form with an independent maximum.** `Q` is a probability on `Ω`, `M` is independent of it with density `d e^{-dM}`, and `T (ω, M)` is the
sample `(G, W)` of `tagMod`, normalized. `D ω` is `D + u` of the text. Near the tag the field is, in the coordinate `e^L (ζ - e)`, a disk field with maximum
`D + M` plus a small function, in two ways: with the sample `S (ω, M)`, which is independent of `D`, and a function `δ ω` which tends to `0` at the tag
(for the limit on bands); and with the sample `S' (ω, M)`, which has its law under the unbiased `Q₀`, and the function `ε(z) = -b log|1 + z/e|` (for the
tails, up to `|z| = 1`). The bias `J` has all moments. Off the half-disk area and length do not depend on `M`. -/
structure AtMax (γ : ℝ) (H : HField → ℝ) {Ω : Type} [MeasurableSpace Ω] (Q₀ Q : Measure Ω) (J : Ω → ℝ≥0∞) (T : Ω × ℝ → HField × ℝ) (D : Ω → ℝ)
    (S S' : Ω × ℝ → TwoSided × HField) (δ : Ω → ℂ → ℝ) (farA farL : Ω → ℝ≥0∞) : Prop where
  prob₀ : IsProbabilityMeasure Q₀
  prob : IsProbabilityMeasure Q
  mH : Measurable H
  mT : Measurable T
  mD : Measurable D
  mS : Measurable S
  mS' : Measurable S'
  mJ : Measurable J
  bias : Q = Q₀.withDensity J
  bias_mom : ∀ p : ℝ, 1 ≤ p → ∫⁻ ω, J ω ^ p ∂Q₀ < ⊤
  law : (Q.prod (expLaw (dDr γ))).map T = normalize (tagMod γ)
  expo : ∀ s : ℝ, 0 ≤ s → ∫⁻ ω, ENNReal.ofReal (Real.exp (s * D ω)) ∂Q < ⊤
  fresh : ∀ᵐ M ∂expLaw (dDr γ), HasLawOn Q (fun ω => (D ω, S (ω, M))) ((Q.map D).prod (fieldSample hWin latH))
  stat : ∀ᵐ M ∂expLaw (dDr γ), HasLawOn Q₀ (fun ω => S' (ω, M)) (fieldSample hWin latH)
  same : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), (S' p).1 = (S p).1
  time : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), 0 < maxTime (dDr γ) (S p).1 p.2 ∧ H (modFld γ (T p)) = maxTime (dDr γ) (S p).1 p.2
  near : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), let L := maxTime (dDr γ) (S p).1 p.2
    zoomFld γ L (modFld γ (T p)) = restrictField (ballWin hWin (Real.exp L)) (beadOf γ (dDr γ) 2 (S p, D p.1 + p.2)) +
      regular (ballWin hWin (Real.exp L)) fun z => δ p.1 ((Real.exp (-L) : ℂ) * z)
  near' : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), let L := maxTime (dDr γ) (S p).1 p.2
    zoomFld γ L (modFld γ (T p)) = restrictField (ballWin hWin (Real.exp L)) (beadOf γ (dDr γ) 2 (S' p, D p.1 + p.2)) +
      regular (ballWin hWin (Real.exp L)) fun z => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖)
  small : ∀ᵐ ω ∂Q, ContinuousOn (δ ω) {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < 1} ∧ Tendsto (δ ω) (𝓝[{z | 0 ≤ z.im ∧ z ≠ 0}] 0) (𝓝 0)
  far : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), qArea γ (modFld γ (T p)) {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} = farA p.1 ∧
    qLen γ (modFld γ (T p)) nearTagᶜ = farL p.1 ∧ farA p.1 < ⊤ ∧ farL p.1 < ⊤

/-! ## What is observed (24.6) -/

/-- The space of the observations: the integrals of countably many continuous functions on the closed half-plane with `∞` against the area and the
length, one number (the length of the bank of the tag), one point (the opening mark). It is a Polish space; convergence in law in it, for every
sequence of functions, is weak convergence in law of the two finite random measures together with the number and the point. -/
abbrev Obs : Type := (ℕ → ℝ) × (ℕ → ℝ) × ℝ × Sph

/-- The tagged bead `k` (tag at `e`), in the chart `z ↦ e^H (z - e)`, with areas divided by `R²` and lengths by `R`. -/
def tagObs (γ : ℝ) (φ : ℕ → C(Sph, ℝ)) (H : HField → ℝ) (R : ℝ) (k : HField) : Obs :=
  (fun i => (R ^ 2)⁻¹ * ∫ z, φ i (pt (Real.exp (H k) * (z - Real.exp 1))) ∂qArea γ k,
    fun i => R⁻¹ * ∫ x, φ i (realPt (Real.exp (H k) * (x - Real.exp 1))) ∂qLen γ k,
    R⁻¹ * (bankTotal γ k .right).toReal, realPt (-(Real.exp (H k) * Real.exp 1)))

/-- The same of a disk with the tag at `0` and the root at `∞`: both old ends are at `∞`, the number is the perimeter. -/
def diskObs (γ : ℝ) (φ : ℕ → C(Sph, ℝ)) (h : HField) : Obs :=
  (fun i => ∫ z, φ i (pt z) ∂qArea γ h, fun i => ∫ x, φ i (realPt x) ∂qLen γ h, perimeter γ h, pole)

end MoT.Sk24t
