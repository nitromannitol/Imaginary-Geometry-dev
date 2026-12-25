import MoT.S03F1J

/-!
# F1.

The free field on `ℂ`, `ℍ`, `𝔻` (kernels `kerC`, `kerH`, `kerD`), its behaviour under the reflection and
under Möbius maps, and the pins.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Free on `ℂ` is the whole-plane field of `LQGMetric`. -/
theorem free_plane_iff {h : Ω → PlaneField} (hm : Measurable h) :
    IsFree ⊤ kerC P h ↔ LQGMetric.IsWholePlaneGFF h P :=
  free_plane_iff_aux hm

/-- The free field exists on each of the three models. -/
theorem exists_free {U : Window} {K : ℂ → ℂ → ℝ} (hM : Model U K) :
    ∃ P : Measure (Fld U), IsFree U K P id :=
  exists_free_aux hM

/-- **F1 (a).** If `G` is free on `ℂ`, then `(G + G ∘ conj)/√2`, restricted to `ℍ`, is free on `ℍ`. -/
theorem free_even {G : Ω → PlaneField} (hG : IsFree ⊤ kerC P G) :
    IsFree hWin kerH P fun ω => evenFld hWin (G ω) :=
  free_even_aux hG

/-- **F1 (b), plane.** For a Möbius map `f` without pole on `V`, which maps `V` into `U`: if `h` is free
on `U ⊆ ℂ` with the kernel of the plane, so is `h ∘ f` on `V`. This contains `z ↦ a z + b` on `V = ℂ`
and `z ↦ 1/z` on `V = ℂ ∖ {0}`. -/
theorem free_moebius {U V : Window} {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hV : ∀ z ∈ points V, c * z + d ≠ 0)
    (hm : MapsTo (fun z => (a * z + b) / (c * z + d)) (points V) (points U))
    {h : Ω → Fld U} (hh : IsFree U kerC P h) :
    IsFree V kerC P fun ω => comp V (fun z => (a * z + b) / (c * z + d)) (h ω) :=
  free_moebius_aux hdet hV hm hh

/-- **F1 (b), disk.** For the Möbius map `ψ z = c (z - a)/(z - ā)` of `ℍ` onto `𝔻` (`|c| = 1`, `a ∈ ℍ`:
these are all) and `h` free on `𝔻`, `h ∘ ψ` is free on `ℍ`. -/
theorem free_disk_half {a c : ℂ} (hc : ‖c‖ = 1) (ha : 0 < a.im)
    {h : Ω → Fld dWin} (hh : IsFree dWin kerD P h) :
    IsFree hWin kerH P fun ω => comp hWin (fun z => c * ((z - a) / (z - star a))) (h ω) :=
  free_disk_half_aux hc ha hh

/-- The inverse direction: `z ↦ (a - ā z)/(1 - z)` maps `𝔻` onto `ℍ`, `0` to `a`. -/
theorem free_half_disk {a : ℂ} (ha : 0 < a.im) {h : Ω → HField} (hh : IsFree hWin kerH P h) :
    IsFree dWin kerD P fun ω => comp dWin (fun z => (a - star a * z) / (1 - z)) (h ω) :=
  free_half_disk_aux ha hh

/-- The Möbius maps of `ℍ` onto itself. -/
theorem free_half_half {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    {h : Ω → HField} (hh : IsFree hWin kerH P h) :
    IsFree hWin kerH P fun ω =>
      comp hWin (fun z => ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) (h ω) :=
  free_half_half_aux hdet hh

/-- **F1 (c), a general pin** on `ℂ` or `ℍ`. The average `X = (h, σ)` exists as the `L²` limit of
smooth averages (there are smooth averages which tend to `σ`, and for each such sequence the limit is
`X`), and `h - (h, σ)` is Gaussian with covariance `K_σ` on all tests. -/
theorem free_pin {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ)
    {h : Ω → Fld U} (hh : IsFree U K P h) :
    (∃ ρ : ℕ → Test U, Averages K σ ρ) ∧
    ∃ X : Ω → ℝ, IsMean K P h σ X ∧ IsGauss U (pinKer K σ) P fun ω => shift (h ω) (-X ω) :=
  free_pin_aux hM hσ hh

/-- The unit circle law is a pin of `ℂ`, with `K_σ = K + log⁺|z| + log⁺|w|`. -/
theorem circ_pin : IsPin ⊤ circ ∧
    ∀ z w, pinKer kerC circ z w = kerC z w + (Real.posLog ‖z‖ + Real.posLog ‖w‖) :=
  ⟨circ_isPin, pinKer_circ⟩

/-- The unit semicircle law is a pin of `ℍ`, with `K_σ = K + 2 (log⁺|z| + log⁺|w|)`. -/
theorem semi_pin : IsPin hWin semi ∧
    ∀ z w, pinKer kerH semi z w = kerH z w + 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) :=
  ⟨semi_isPin, pinKer_semi⟩

/-- **F1 (c), smooth pins**, on each of the three models: `ρ` a test of mass one (the text: "a smooth
probability density with compact support in `U`"). -/
theorem free_pin_smooth {U : Window} {K : ℂ → ℂ → ℝ} (hM : Model U K) (ρ : Test U)
    (hρ : ∫ z, ρ z = 1) {h : Ω → Fld U} (hh : IsFree U K P h) :
    IsGauss U (pinT K ρ) P fun ω => shift (h ω) (-(h ω ρ)) :=
  free_pin_smooth_aux hM.ker ρ hρ hh

/-- The average over the unit circle is that of `LQGMetric`. -/
theorem mean_circ {h : Ω → PlaneField} (hm : Measurable h) (hh : IsFree ⊤ kerC P h) :
    IsMean kerC P h circ fun ω => LQGMetric.circleAvg (h ω) 1 0 :=
  mean_circ_aux hm hh

/-- The normalized field of `LQGMetric` is the Gaussian field with the kernel pinned at the unit
circle. -/
theorem gauss_circ_iff {h : Ω → PlaneField} (hm : Measurable h) :
    IsGauss ⊤ (pinKer kerC circ) P h ↔ LQGMetric.IsNormalizedWPGFF h P :=
  gauss_circ_iff_aux hm

/-- The laws of the pinned fields exist, so `gaussField` is the pinned field. -/
theorem isGaussField_pin {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {σ : Measure ℂ}
    (hσ : IsPin U σ) : IsGaussField U (pinKer K σ) (gaussField U (pinKer K σ)) :=
  isGaussField_pin_aux hM hσ

end MoT.S03F1
