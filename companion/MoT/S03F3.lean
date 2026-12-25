import MoT.S03F3L
import MoT.S03F3N

/-!
# F3.

Everything is stated in the chart `ℍ` (or `ℂ`), read by `x = log |z|`, `y = arg z`; `expChart_radial` and
`expChart_half`, `expChart_plane` carry it to the strip and the cylinder by `H = h ∘ exp`.

Changed against the first version of this file: `expChart_radial` has the hypothesis that `X(log |z|)` is
locally integrable on `U`. Without it `radFld U X` has no meaning when `0 ∈ U` (a path may grow too fast at
`-∞`). `radFld_loc` shows that it always holds on `ℍ`, and almost surely for Brownian motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-- The lateral field of the half-plane exists (text §3.2). -/
theorem exists_latH : ∃ P, IsGaussField hWin latH P := latH_exists

/-- The lateral field of the plane exists. -/
theorem exists_latC : ∃ P, IsGaussField ⊤ latC P := latC_exists

/-! ## The processes -/

/-- `radLaw v` is two-sided Brownian motion of variance rate `v`: zero at zero, centered Gaussian with
covariance `(v/2)(|s| + |t| - |s-t|)`. -/
theorem radLaw_spec {v : ℝ} (hv : 0 ≤ v) : IsProbabilityMeasure (radLaw v) ∧
    (∀ᵐ X ∂radLaw v, X 0 = 0) ∧ IsGaussianProcess (fun (t : ℝ) (X : C(ℝ, ℝ)) => X t) (radLaw v) ∧
    (∀ t, ∫ X, X t ∂radLaw v = 0) ∧
    ∀ s t, cov[fun X => X s, fun X => X t; radLaw v] = v / 2 * (|s| + |t| - |s - t|) :=
  have H := gpath_rad hv
  ⟨H.prob, radLaw_zero v, H.gauss, H.mean, H.cov⟩

/-- `modeLaw v n` is the stationary Ornstein-Uhlenbeck process: centered Gaussian with covariance
`(v/n) e^{-n|s-t|}`. -/
theorem modeLaw_spec {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (modeLaw v n) ∧
    IsGaussianProcess (fun (t : ℝ) (X : C(ℝ, ℝ)) => X t) (modeLaw v n) ∧
    (∀ t, ∫ X, X t ∂modeLaw v n = 0) ∧
    ∀ s t, cov[fun X => X s, fun X => X t; modeLaw v n] = v / n * Real.exp (-(n * |s - t|)) :=
  have H := gpath_mode hv hn
  ⟨H.prob, H.gauss, H.mean, H.cov⟩

/-- The modes are stationary. -/
theorem modeLaw_stationary {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (modeLaw v n).map (fun X => X.comp ⟨fun x => x + b, by fun_prop⟩) = modeLaw v n :=
  mode_shift hv hn b

/-! ## The radial part -/

/-- **F3, radial part on `ℍ`.** Let `h` be free on `ℍ`, pinned on the unit semicircle. There is one Borel
map `R` with: `X = R(h)` is two-sided Brownian motion of variance rate `2`, zero at `0`; `X(x)` is the average
of `h` over the semicircle of radius `e^x`, for every `x`; `Y = h - X(log |z|)` is the lateral field and is
independent of `X`. -/
theorem radial_half : ∃ R : HField → C(ℝ, ℝ), Measurable R ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField},
      IsGauss hWin (pinKer kerH semi) P h →
      HasLawOn P (fun ω => (R (h ω), h ω - radFld hWin (R (h ω))))
        ((radLaw 2).prod (gaussField hWin latH)) ∧
      ∀ x, IsMean kerH P h (semiAt x) fun ω => R (h ω) x := by
  obtain ⟨R, mR, h⟩ := sys_half.radial rad_half
  refine ⟨R, mR, fun {Ω} _ {P} {f} hf => h ?_⟩
  rwa [show semiAt 0 = semi by unfold semiAt semi; rw [Real.exp_zero]]

/-- **F3, radial part on `ℂ`**, with the pin on the unit circle: variance rate `1`. -/
theorem radial_plane : ∃ R : PlaneField → C(ℝ, ℝ), Measurable R ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField},
      IsGauss ⊤ (pinKer kerC circ) P h →
      HasLawOn P (fun ω => (R (h ω), h ω - radFld ⊤ (R (h ω))))
        ((radLaw 1).prod (gaussField ⊤ latC)) ∧
      ∀ x, IsMean kerC P h (circAt x) fun ω => R (h ω) x := by
  obtain ⟨R, mR, h⟩ := sys_plane.radial rad_plane
  refine ⟨R, mR, fun {Ω} _ {P} {f} hf => h ?_⟩
  rwa [show circAt 0 = circ by unfold circAt circ; rw [Real.exp_zero]]

/-- The sections are pins, so there are smooth averages which tend to them and `IsMean` says something. -/
theorem semiAt_pin (x : ℝ) : IsPin hWin (semiAt x) := semiAt_isPin x
theorem circAt_pin (x : ℝ) : IsPin ⊤ (circAt x) := circAt_isPin x

/-! ## The modes of the lateral part -/

/-- **F3, modes on `ℍ`** (text `eq:ou`). The lateral field is `Y = ∑_{n≥1} Y_n(x) cos (n y)`; the modes
`Y_n` are Borel functions of `Y`, independent, stationary, continuous, of covariance `(2/n) e^{-n|s-t|}`. -/
theorem modes_half : ∃ Ψ : HField → ℕ → C(ℝ, ℝ), Measurable Ψ ∧
    (gaussField hWin latH).map Ψ = Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1)) ∧
    ∀ᵐ Y ∂gaussField hWin latH, CosSeries (Ψ Y) Y := by
  obtain ⟨Ψ, mΨ, hl, h⟩ := sys_half.modes
  refine ⟨Ψ, mΨ, hl, h.mono fun Y hY => ⟨fun φ => (hY.1 φ).congr_fun fun n => ?_, hY.2⟩⟩
  simp only [cf, ang, ite_true, mul_assoc]

/-- **F3, modes on `ℂ`**: cosine and sine modes, all independent, of covariance `(1/n) e^{-n|s-t|}`. -/
theorem modes_plane : ∃ Ψ : PlaneField → ℕ × Bool → C(ℝ, ℝ), Measurable Ψ ∧
    (gaussField ⊤ latC).map Ψ = Measure.infinitePi (fun i : ℕ × Bool => modeLaw 1 (i.1 + 1)) ∧
    ∀ᵐ Y ∂gaussField ⊤ latC, AngSeries (Ψ Y) Y := by
  obtain ⟨Ψ, mΨ, hl, h⟩ := sys_plane.modes
  refine ⟨Ψ, mΨ, hl, h.mono fun Y hY => ⟨fun φ => (hY.1 φ).congr_fun fun n => ?_, hY.2⟩⟩
  simp only [cf, mul_assoc]

/-- After pairing in `y` with a function of class `C²` on `[0, π]` the series converges uniformly in `x`
on bounded sets. -/
theorem CosSeries.unif {a : ℕ → C(ℝ, ℝ)} {Y : HField} (h : CosSeries a Y) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (R : ℝ) : ∃ g : ℝ → ℝ, TendstoUniformlyOn
      (fun (N : ℕ) x => ∑ n ∈ Finset.range N,
        a n x * ∫ y in (0 : ℝ)..π, χ y * Real.cos (((n : ℝ) + 1) * y)) g atTop (Icc (-R) R) := cos_unif h.tame hχ R

/-- The same on the circle, for a periodic function of class `C²`. -/
theorem AngSeries.unif {a : ℕ × Bool → C(ℝ, ℝ)} {Y : PlaneField} (h : AngSeries a Y) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hp : Function.Periodic χ (2 * π)) (R : ℝ) : ∃ g : ℝ → ℝ, TendstoUniformlyOn
      (fun (s : Finset (ℕ × Bool)) x => ∑ i ∈ s, a i x * ∫ y in (-π)..π, χ y * ang i y) g atTop
      (Icc (-R) R) := ang_unif h.tame hχ hp R

/-! ## Symmetries -/

/-- **F3, symmetries on `ℍ`.** Translations of the strip (`z ↦ a z`), exchange of the banks `y ↦ π - y`
(`z ↦ -z̄`), and both ends and banks (`z ↦ -1/z`); the last two give `x ↦ -x`. -/
theorem symm_half :
    (∀ a : ℝ, 0 < a → HasLawOn (gaussField hWin latH) (comp hWin fun z => (a : ℂ) * z)
      (gaussField hWin latH)) ∧
    HasLawOn (gaussField hWin latH) flipFld (gaussField hWin latH) ∧
    HasLawOn (gaussField hWin latH) (comp hWin fun z => -1 / z) (gaussField hWin latH) := symm_half_aux

/-- **F3, symmetries on `ℂ`.** Rotations and dilations, `z ↦ z̄`, and, off the origin, `z ↦ 1/z`. -/
theorem symm_plane :
    (∀ a : ℂ, a ≠ 0 → HasLawOn (gaussField ⊤ latC) (comp ⊤ fun z => a * z) (gaussField ⊤ latC)) ∧
    HasLawOn (gaussField ⊤ latC) (conjFld ⊤) (gaussField ⊤ latC) ∧
    HasLawOn (gaussField ⊤ latC) (fun Y => comp deletedPlane (fun z => 1 / z) (restrictField deletedPlane Y))
      ((gaussField ⊤ latC).map (restrictField deletedPlane)) := symm_plane_aux

/-! ## The strip and the cylinder -/

/-- The field `X(log |z|)` has a meaning: always on `ℍ`, almost surely for Brownian motion on `ℂ`. -/
theorem radFld_loc : (∀ X : C(ℝ, ℝ), LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin)) ∧
    ∀ {v : ℝ}, 0 ≤ v → ∀ᵐ X ∂radLaw v, LocallyIntegrable fun z : ℂ => X (Real.log ‖z‖) := by
  refine ⟨loc_half, fun hv => ?_⟩
  obtain ⟨r, -, hr⟩ := exists_rad hv ⊤
  exact hr.mono fun X hX => loc_of_ball hX.1

/-- On a window `V` of the strip or of the cylinder (`exp` injective on `V`), `X(log |z|)` becomes `X(x)`. -/
theorem expChart_radial {V U : Window} (hV : Conf Complex.exp V U) (X : C(ℝ, ℝ))
    (hX : LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points U)) (Y : Fld U) (φ : Test V) :
    comp V Complex.exp (radFld U X + Y) φ = (∫ z, X z.re * φ z) + comp V Complex.exp Y φ := chart_radial hV X hX Y φ

/-- The strip is a chart of `ℍ`; there the lateral field is `∑ a_n(x) cos (n y)`. -/
theorem expChart_half {V : Window} (hV : points V ⊆ {z | 0 < z.im ∧ z.im < π}) :
    Conf Complex.exp V hWin ∧ ∀ {a : ℕ → C(ℝ, ℝ)} {Y : HField}, CosSeries a Y → ∀ φ : Test V,
      HasSum (fun n : ℕ => ∫ z, a n z.re * Real.cos (((n : ℝ) + 1) * z.im) * φ z)
        (comp V Complex.exp Y φ) := ⟨conf_strip hV, fun h φ => chart_half hV h φ⟩

/-- The cylinder, read on windows on which `exp` is injective. -/
theorem expChart_plane {V : Window} (hV : InjOn Complex.exp (points V)) :
    Conf Complex.exp V ⊤ ∧ ∀ {a : ℕ × Bool → C(ℝ, ℝ)} {Y : PlaneField}, AngSeries a Y → ∀ φ : Test V,
      HasSum (fun i : ℕ × Bool => ∫ z, a i z.re * ang i z.im * φ z) (comp V Complex.exp Y φ) := ⟨conf_cyl hV, fun h φ => chart_plane hV h φ⟩

end MoT.S03F3
