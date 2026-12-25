import MoT.S03F5D
import MoT.S03F5F
import MoT.S03F1B

/-!
# 3.F5. The mixed field on the half-strip (text §3.2, after `eq:ou`)

"In particular a mixed GFF on the right half-strip with zero Dirichlet value at zero has a variance-two
Brownian part from zero and the modes in `eq:ou` started at zero. This follows by subtracting
`e^{-nx} Y_n(0)` for `x > 0`."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5
open Anc6 S03F1

/-- The field built from the paths, with a Borel left inverse. -/
theorem exists_inverse : ∃ (T : Set (HalfPath × (ℕ → HalfPath))) (S : HalfPath × (ℕ → HalfPath) → Fld rightStrip)
    (Ψ : Fld rightStrip → HalfPath × (ℕ → HalfPath)), (∀ᵐ x ∂mixPaths, x ∈ T) ∧ Measurable S ∧ Measurable Ψ ∧
    (∀ x ∈ T, HalfSeries x.1 x.2 (S x)) ∧ (∀ x ∈ T, Ψ (S x) = x) ∧ mixPaths.map S = mixField ∧
    MeasurableSet T ∧ IsGaussField rightStrip mixKer mixField := by
  obtain ⟨T, S, mT, hT, mS, hS⟩ := exists_build
  have hG := gauss_of_series mS.aemeasurable (hT.mono hS)
  have : StandardBorelSpace (Fld rightStrip) := LQGMetric.standardBorelSpace_distOn _
  have hinj : InjOn S T := fun x hx y hy hxy => by
    have h2 := hS y hy
    rw [← hxy] at h2
    obtain ⟨e1, e2⟩ := (hS x hx).uniq h2
    exact Prod.ext e1 e2
  obtain ⟨Ψ, mΨ, hΨ⟩ := InteractingSLE.Exist.exists_measurable_leftInverse_of_injOn mS mT hinj
  exact ⟨T, S, Ψ, hT, mS, mΨ, hS, hΨ, hG.map_eq, mT, isGaussField_of_exists hG⟩

/-- The law of the mixed field exists: `mixField` is the centered Gaussian field with covariance `mixKer`. -/
theorem isGaussField_mixField : IsGaussField rightStrip mixKer mixField :=
  let ⟨_, _, _, h⟩ := exists_inverse; h.2.2.2.2.2.2.2

/-- The kernel is the sum over the modes. -/
theorem mixKer_hasSum {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzw : z.re ≠ w.re) :
    HasSum (fun n : ℕ => 2 / ((n : ℝ) + 1) * (Real.exp (-(((n : ℝ) + 1) * |z.re - w.re|)) -
        Real.exp (-(((n : ℝ) + 1) * (z.re + w.re)))) *
          Real.cos (((n : ℝ) + 1) * z.im) * Real.cos (((n : ℝ) + 1) * w.im))
      (mixKer z w - 2 * min z.re w.re) := kernel_series hz hw hzw

/-- The mode started at zero: centered Gaussian with covariance `(2/n) (e^{-n|s-t|} - e^{-n(s+t)})`. -/
theorem mixMode_spec {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (mixMode n) ∧
    IsGaussianProcess (fun (t : ℝ≥0) (X : HalfPath) => X t) (mixMode n) ∧
    (∀ t, ∫ X, X t ∂mixMode n = 0) ∧
    ∀ s t : ℝ≥0, cov[fun X => X s, fun X => X t; mixMode n] =
      2 / n * (Real.exp (-(n * |(s : ℝ) - t|)) - Real.exp (-(n * ((s : ℝ) + t)))) := mode_spec hn

/-- **3.F5.** The mixed field on `x > 0` is `b(x) + ∑_{n ≥ 1} a_n(x) cos (n y)`. The paths are one Borel
function `Ψ` of the field; `b` is Brownian of variance rate two from zero, `a_n` has the law of
`Y_n(x) - e^{-n x} Y_n(0)`, and all are independent. -/
theorem mix_modes : ∃ Ψ : Fld rightStrip → HalfPath × (ℕ → HalfPath), Measurable Ψ ∧
    mixField.map Ψ = mixPaths ∧ ∀ᵐ G ∂mixField, HalfSeries (Ψ G).1 (Ψ G).2 G := by
  obtain ⟨T, S, Ψ, hT, mS, mΨ, hS, hΨ, hl, mT, -⟩ := exists_inverse
  have : StandardBorelSpace (Fld rightStrip) := LQGMetric.standardBorelSpace_distOn _
  refine ⟨Ψ, mΨ, ?_, ?_⟩
  · rw [← hl, Measure.map_map mΨ mS]
    exact (Measure.map_congr (hT.mono fun x hx => hΨ x hx)).trans Measure.map_id
  · have mg : MeasurableSet {G : Fld rightStrip | Ψ G ∈ T ∧ S (Ψ G) = G} :=
      (mΨ mT).inter (measurableSet_eq_fun (mS.comp mΨ) measurable_id)
    have h1 : ∀ᵐ G ∂mixField, G ∈ {G : Fld rightStrip | Ψ G ∈ T ∧ S (Ψ G) = G} := by
      rw [← hl]
      refine (ae_map_iff mS.aemeasurable mg).2 (hT.mono fun x hx => ?_)
      show Ψ (S x) ∈ T ∧ S (Ψ (S x)) = S x
      rw [hΨ x hx]; exact ⟨hx, rfl⟩
    filter_upwards [h1] with G hG
    have := hS _ hG.1
    rwa [hG.2] at this

/-- Conversely, a field which is the series of such paths is the mixed field. So the stationary lateral
field plus Brownian motion, minus `∑ e^{-n x} Y_n(0) cos (n y)`, is the mixed field. -/
theorem law_of_series {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → HalfPath × (ℕ → HalfPath)}
    {G : Ω → Fld rightStrip} (hX : HasLawOn P X mixPaths)
    (hG : ∀ᵐ ω ∂P, HalfSeries (X ω).1 (X ω).2 (G ω)) : HasLawOn P G mixField := by
  obtain ⟨T, S, Ψ, hT, mS, mΨ, hS, hΨ, hl, mT, -⟩ := exists_inverse
  have h1 : ∀ᵐ ω ∂P, X ω ∈ T := by
    rw [← hX.2] at hT
    exact ae_of_ae_map hX.1 hT
  have h2 : G =ᵐ[P] S ∘ X := by
    filter_upwards [h1, hG] with ω h3 h4
    refine DFunLike.ext _ _ fun φ => ?_
    have := (h4.sum φ).unique ((hS _ h3).sum φ)
    exact sub_left_injective this
  refine ⟨(mS.comp_aemeasurable hX.1).congr h2.symm, ?_⟩
  rw [Measure.map_congr h2, ← AEMeasurable.map_map_of_aemeasurable mS.aemeasurable hX.1, hX.2, hl]

/-- The radial path is read from the field by the tests of `Anc6.IsMode`. -/
theorem HalfSeries.read_rad {b : HalfPath} {a : ℕ → HalfPath} {G : Fld rightStrip} (h : HalfSeries b a G)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) :
    Tendsto (fun l => G (asTest rightStrip (modeTest 0 l ψ))) atTop
      (𝓝 (∫ x, b x.toNNReal * ψ x)) := by
  simpa using h.read ⟨hψ, hc, hs⟩ 0

/-- The modes are read from the field by the tests of `Anc6.IsMode`. -/
theorem HalfSeries.read_mode {b : HalfPath} {a : ℕ → HalfPath} {G : Fld rightStrip} (h : HalfSeries b a G)
    (n : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) :
    Tendsto (fun l => G (asTest rightStrip (modeTest (n + 1) l ψ))) atTop
      (𝓝 (∫ x, a n x.toNNReal * ψ x)) := by
  simpa using h.read ⟨hψ, hc, hs⟩ (n + 1)

/-- The paths of a field are unique. -/
theorem HalfSeries.unique {b b' : HalfPath} {a a' : ℕ → HalfPath} {G : Fld rightStrip}
    (h : HalfSeries b a G) (h' : HalfSeries b' a' G) : b = b' ∧ a = a' := h.uniq h'

/-- **The modes beyond a cut.** If `H` on the strip has the properties of Lemma 6.1 and the part
`fresh d H` beyond the cut `x = 0` is a series, then its paths are the increments of the modes of `H`:
`a_0(t) - a_0(0) - d t` and `a_n(t) - e^{-n t} a_n(0)`. -/
theorem fresh_modes {H : Fld quantumStrip} (hH : GoodModes H) {d : ℝ} {b : HalfPath} {a : ℕ → HalfPath}
    (h : HalfSeries b a (fresh d H)) (t : ℝ≥0) :
    mode 0 H t - mode 0 H 0 - d * t = b t ∧
    ∀ n : ℕ, mode (n + 1) H t - Real.exp (-((n + 1 : ℕ) : ℝ) * t) * mode (n + 1) H 0 = a n t := beyond hH h t

/-- **The modes beyond a cut, with their laws**: one Borel function `Ψ` of the mixed field, such that for
every random field `H` with modes whose part beyond the cut is a mixed field, `Ψ (fresh d H)` gives the
increments of the modes of `H`, and these have the law `mixPaths`: Brownian of rate two, independent of the
independent modes started at zero. -/
theorem fresh_paths : ∃ Ψ : Fld rightStrip → HalfPath × (ℕ → HalfPath), Measurable Ψ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Fld quantumStrip} {d : ℝ},
      (∀ᵐ ω ∂P, GoodModes (H ω)) → HasLawOn P (fun ω => fresh d (H ω)) mixField →
      HasLawOn P (fun ω => Ψ (fresh d (H ω))) mixPaths ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        mode 0 (H ω) t - mode 0 (H ω) 0 - d * t = (Ψ (fresh d (H ω))).1 t ∧
        ∀ n : ℕ, mode (n + 1) (H ω) t - Real.exp (-((n + 1 : ℕ) : ℝ) * t) * mode (n + 1) (H ω) 0 =
          (Ψ (fresh d (H ω))).2 n t := by
  obtain ⟨Ψ, mΨ, hl, hs⟩ := mix_modes
  refine ⟨Ψ, mΨ, fun hH hF => ⟨⟨mΨ.comp_aemeasurable hF.1, ?_⟩, ?_⟩⟩
  · rw [← hl, ← hF.2]
    exact (AEMeasurable.map_map_of_aemeasurable mΨ.aemeasurable hF.1).symm
  · rw [← hF.2] at hs
    filter_upwards [hH, ae_of_ae_map hF.1 hs] with ω h1 h2 t
    exact fresh_modes h1 h2 t

end MoT.S03F5
