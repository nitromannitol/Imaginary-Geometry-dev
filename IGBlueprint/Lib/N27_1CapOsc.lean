import IGBlueprint.Lib.N27_1CapTV

/-! Node 27.1 (board draft, igc-c2): **Part B cap input (a), the oscillation half.**

`exists_cut_seq` (CapTV) needs harmonic corrections `gh m` whose oscillation on `ball z (2r)` is
at most some `s m → 0`, with `s m > 0`. Fix an outside configuration. The cap corrections are a
fixed harmonic function `h`, read through shrinking charts `φ m` and shifted by constants `c m`.
Their oscillation is then controlled by the displacement `δ m` of the charts on the ball:

* `exists_lipschitz_of_harmonic`: a harmonic function (Mathlib `HarmonicOnNhd`, so `C²` at each
  point) is Lipschitz on every compact convex subset of its domain. The derivative is continuous
  there, hence bounded, and the mean value inequality applies.
* `exists_osc_seq`: hence `|gh m w - gh m z| ≤ L δ m + 1/(m+1) =: s m`, with `s m > 0` and
  `s m → 0`.
* `exists_cut_seq_of_charts`: `exists_cut_seq` with this `s`.

So Part B input (a) reduces to the chart displacement `δ m → 0` on the unit ball, which is the
cap geometry, together with the harmonic form of the corrections. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapOsc

/-- **Harmonic functions are Lipschitz on compact convex subsets** of their domain. -/
theorem exists_lipschitz_of_harmonic {U : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic U h) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKc : Convex ℝ K) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, |h y - h x| ≤ L * ‖y - x‖ := by
  have hC2 : ∀ x ∈ K, ContDiffAt ℝ 2 h x := fun x hx => (hh x (hKU hx)).1
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ h x‖) K := fun x hx =>
    ((hC2 x hx).continuousAt_fderiv two_ne_zero).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hd : ∀ x ∈ K, DifferentiableAt ℝ h x := fun x hx =>
    (hC2 x hx).differentiableAt two_ne_zero
  have hb : ∀ x ∈ K, ‖fderiv ℝ h x‖ ≤ max C 0 := fun x hx => by
    have h1 := hC x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have h2 := hKc.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy
  rwa [Real.norm_eq_abs] at h2

/-- **Oscillation along shrinking charts.** A fixed harmonic function read through charts `φ m`
into a compact convex set, plus constants, oscillates on `B` by at most `L δ m + 1/(m+1)`. -/
theorem exists_osc_seq {U : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic U h) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKc : Convex ℝ K) {B : Set ℂ} {z : ℂ}
    {φ : ℕ → ℂ → ℂ} {c : ℕ → ℝ} {δ : ℕ → ℝ} (hmap : ∀ m, MapsTo (φ m) B K) (hz : z ∈ B)
    (hδ : ∀ m, ∀ w ∈ B, ‖φ m w - φ m z‖ ≤ δ m) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, (∀ m, 0 < s m) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ m, ∀ w ∈ B, |(h (φ m w) + c m) - (h (φ m z) + c m)| ≤ s m := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_of_harmonic hh hK hKU hKc
  refine ⟨fun m => L * δ m + 1 / ((m : ℝ) + 1), fun m => ?_, ?_, fun m w hw => ?_⟩
  · have hδm : 0 ≤ δ m := (norm_nonneg _).trans (hδ m z hz)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hL0 hδm) (by positivity)
  · have h1 : Tendsto (fun m => L * δ m) atTop (𝓝 (L * 0)) := hδ0.const_mul L
    rw [mul_zero] at h1
    have h2 := h1.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [zero_add] at h2
    exact h2
  · rw [add_sub_add_right_eq_sub]
    have h3 := hL (φ m z) (hmap m hz) (φ m w) (hmap m hw)
    have h4 := mul_le_mul_of_nonneg_left (hδ m w hw) hL0
    have h5 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- **Part B cap input (a) from shrinking charts.** `exists_cut_seq` for corrections of the form
`h ∘ φ m + c m` on `ball z (2r)`, given chart displacements `δ m → 0`. -/
theorem exists_cut_seq_of_charts {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {k : ℕ → Fld W} {gh : ℕ → ℂ → ℝ}
    (hgh : ∀ m, Harmonic (points W) (gh m)) (hrep : ∀ m, Represents (k m) (points W) (gh m))
    {U : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic U h) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKc : Convex ℝ K) {φ : ℕ → ℂ → ℂ} {c : ℕ → ℝ} {δ : ℕ → ℝ}
    (hform : ∀ m, ∀ w ∈ Metric.ball z (2 * r), gh m w = h (φ m w) + c m)
    (hmap : ∀ m, MapsTo (φ m) (Metric.ball z (2 * r)) K)
    (hδ : ∀ m, ∀ w ∈ Metric.ball z (2 * r), ‖φ m w - φ m z‖ ≤ δ m)
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (k m) =
        IGBlueprint.shift
          (InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (IGBlueprint.regular W (f m).1))
          (gh m z)) ∧
      Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  have hz : z ∈ Metric.ball z (2 * r) := Metric.mem_ball_self (by linarith)
  obtain ⟨s, hs0, hs, hosc⟩ := exists_osc_seq hh hK hKU hKc (c := c) hmap hz hδ hδ0
  refine exists_cut_seq hr hzW hgh hrep hs0 hs fun m w hw => ?_
  rw [hform m w hw, hform m z hz]
  exact hosc m w hw

/-- **The constant part of the correction tends to `0`** when the chart centres converge inside the
harmonic domain and the constants are normalized there. This is the `gh m z → 0` input of the
constant shift (`exists_const_shift`, `CapEnergy.tendsto_energy_combined`). -/
theorem tendsto_center {U : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic U h) {a : ℂ} (ha : a ∈ U)
    {ζ : ℕ → ℂ} (hζ : Tendsto ζ atTop (𝓝 a)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (-h a))) :
    Tendsto (fun m => h (ζ m) + c m) atTop (𝓝 0) := by
  have hcont : ContinuousAt h a := (hh a ha).1.continuousAt
  have h1 := (hcont.tendsto.comp hζ).add hc
  rw [add_neg_cancel] at h1
  exact h1

/-- **Affine cap charts have vanishing displacement**: for `φ m w = ζ m + y m (w - z)` on
`ball z (2r)`, `‖φ m w - φ m z‖ ≤ 2r ‖y m‖`, and this tends to `0` with the scales `y m`. -/
theorem affine_displacement {r : ℝ} {z : ℂ} {ζ y : ℕ → ℂ} (m : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball z (2 * r)) :
    ‖(ζ m + y m * (w - z)) - (ζ m + y m * (z - z))‖ ≤ ‖y m‖ * (2 * r) := by
  rw [sub_self, mul_zero, add_zero, add_sub_cancel_left, norm_mul]
  have h : ‖w - z‖ < 2 * r := by rw [← dist_eq_norm]; exact hw
  exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)

theorem tendsto_affine_displacement {r : ℝ} {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun m => ‖y m‖ * (2 * r)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => ‖y m‖) atTop (𝓝 0) := by
    have := hy.norm
    rwa [norm_zero] at this
  have h2 := h.mul_const (2 * r)
  rwa [zero_mul] at h2

/-- **Part B cap input (a) for affine cap charts** with scales `y m → 0`. -/
theorem exists_cut_seq_of_affine {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {k : ℕ → Fld W} {gh : ℕ → ℂ → ℝ}
    (hgh : ∀ m, Harmonic (points W) (gh m)) (hrep : ∀ m, Represents (k m) (points W) (gh m))
    {U : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic U h) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKc : Convex ℝ K) {ζ y : ℕ → ℂ} {c : ℕ → ℝ}
    (hform : ∀ m, ∀ w ∈ Metric.ball z (2 * r), gh m w = h (ζ m + y m * (w - z)) + c m)
    (hmap : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (Metric.ball z (2 * r)) K)
    (hy : Tendsto y atTop (𝓝 0)) :
    ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (k m) =
        IGBlueprint.shift
          (InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (IGBlueprint.regular W (f m).1))
          (gh m z)) ∧
      Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) :=
  exists_cut_seq_of_charts hr hzW hgh hrep hh hK hKU hKc
    (φ := fun m w => ζ m + y m * (w - z)) (c := c) (δ := fun m => ‖y m‖ * (2 * r)) hform hmap
    (fun m _ hw => affine_displacement m hw) (tendsto_affine_displacement hy)

end CapOsc

end IGBlueprint.Lib.N27_1
