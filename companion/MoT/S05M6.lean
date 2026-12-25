import MoT.S05M6F

/-!
# Piece 5.M6: joint measurability of the pullback, random charts and windows, freezing

Text `paper/parts/07-charts.tex`, lines 17 to 30: "Pullbacks from a fixed domain to another are jointly
continuous for converging univalent maps ... The same argument on varying domains works for compact tests."

**Measurability** of `(h, f) ↦ h ∘ f + Q log |f'|` (`MoT.chg`). A family of charts is `F : Ω → ℂ → ℂ`; it is
measurable if each value `F ω z` is. `Ω` is any measurable space: times, cuts and drivers are among the
parameters.
* `measurable_chg_family`: fixed windows, jointly in the field and the parameter of the chart.
* `measurable_chg_patch`: random windows; a field on a random window is a `Patch`.
* `knownBy_chg`, `knownBy_chg_patch`: the same if the chart is conformal only almost surely, for the
  σ-algebra of any observation `𝒟`. `aemeasurable_chg` is the case of all of the σ-algebra.

**Freezing** for the words `FreeGivenOn`, `FreeGiven`.
* `freeze`: a random test which is known from `𝒟` may be put into the conditional characteristic function.
* `freeze_chg`: so may a random chart on a random window with a random test. `freeGivenOn_chg`: if the chart
  carries the kernel into `K'` up to functions of one variable, the new field is again `FreeGivenOn`.
* `freeze_ae`: fix the geometry by disintegration. If for almost every `ω` a Borel event of `(ω, y)` holds
  for almost every free field `y` with the mean `M ω`, then it holds for `(ω, h ω)` almost surely.

`hM`: the mean is locally integrable. The word `FreeGivenOn` does not say it (its `∫ M φ` is zero if `M φ` is
not integrable). `locInt_mean`: it holds for the means `eq:kernelmean`;
`locInt_pull` (part F): it passes to the mean of the field in a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

open MoT.S03F1 MoT.Anc6

variable {Ω : Type}

theorem knownBy_self {α : Type} [MeasurableSpace α] [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → α} :
    KnownBy mΩ P f ↔ AEMeasurable f P :=
  knownBy_self'

/-! ## Joint measurability -/

/-- **5.M6, fixed windows.** `(h, ω) ↦ h ∘ F_ω + Q log |F_ω'|` is measurable. -/
theorem measurable_chg_family [MeasurableSpace Ω] (γ : ℝ) {U V : Window} {F : Ω → ℂ → ℂ}
    (hc : ∀ ω, Conf (F ω) V U) (hF : ∀ z ∈ points V, Measurable fun ω => F ω z) :
    Measurable fun q : Fld U × Ω => chg γ V (F q.2) q.1 :=
  meas_family γ hc hF

/-- **5.M6, random windows.** The field `p ω` lives on the random window `(p ω).dom`, the chart `F ω` maps the
random window `V ω` into it. -/
theorem measurable_chg_patch [MeasurableSpace Ω] (γ : ℝ) {p : Ω → Patch} {V : Ω → Window} {F : Ω → ℂ → ℂ}
    (hp : Measurable p) (hV : Measurable V) (hc : ∀ ω, Conf (F ω) (V ω) (p ω).dom)
    (hF : ∀ z, Measurable fun ω => (points (V ω)).indicator (F ω) z) :
    Measurable fun ω => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch) :=
  meas_patch γ hp hV hc hF

/-- **5.M6, random charts.** What is known of the field and of the chart is known of the pullback. -/
theorem knownBy_chg (γ : ℝ) {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window}
    {h : Ω → Fld U} {F : Ω → ℂ → ℂ} (hh : KnownBy 𝒟 P h) (hc : ∀ᵐ ω ∂P, Conf (F ω) V U)
    (hF : ∀ z ∈ points V, KnownBy 𝒟 P fun ω => F ω z) :
    KnownBy 𝒟 P fun ω => chg γ V (F ω) (h ω) :=
  known_family γ hh hc hF

/-- **5.M6, random charts and windows.** -/
theorem knownBy_chg_patch (γ : ℝ) {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Patch}
    {V : Ω → Window} {F : Ω → ℂ → ℂ} (hp : KnownBy 𝒟 P p) (hV : KnownBy 𝒟 P V)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) (V ω) (p ω).dom)
    (hF : ∀ z, KnownBy 𝒟 P fun ω => (points (V ω)).indicator (F ω) z) :
    KnownBy 𝒟 P fun ω => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch) :=
  known_patch γ hp hV hc hF

theorem aemeasurable_chg (γ : ℝ) [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {h : Ω → Fld U}
    {F : Ω → ℂ → ℂ} (hh : AEMeasurable h P) (hc : ∀ᵐ ω ∂P, Conf (F ω) V U)
    (hF : ∀ z ∈ points V, AEMeasurable (fun ω => F ω z) P) :
    AEMeasurable (fun ω => chg γ V (F ω) (h ω)) P :=
  known_family (𝒟 := mΩ) γ (knownBy_self.2 hh) hc fun z hz => knownBy_self.2 (hF z hz)

/-! ## Freezing -/

section Freeze

variable {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {U : Window}
  {K : ℂ → ℂ → ℝ} {M : Ω → ℂ → ℝ} {h : Ω → Fld U}

/-- **Freezing a test.** `T ω` is a random test, known from `𝒟`, of mass zero. -/
theorem freeze (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {T : Ω → Test U}
    (hT : ∀ z, KnownBy 𝒟 P fun ω => T ω z) (h0 : ∀ᵐ ω ∂P, ω ∈ E → ∫ z, T ω z = 0) :
    ∀ᵐ ω ∂P, ω ∈ E → (P[E.indicator fun ω => cis (h ω (T ω)) | 𝒟]) ω =
      charGaussian (∫ z, M ω z * T ω z) (pair K (T ω) (T ω)) :=
  frz_test hh hK hM hT h0

/-- **Freezing the geometry.** Almost every conditional law of `h` given `𝒟` is the law of the free field plus
the mean `M ω`; a property of `(ω, y)` which holds for almost every such `y` holds for `(ω, h ω)`. -/
theorem freeze_ae (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {B : Set (Ω × Fld U)}
    (hB : MeasurableSet[𝒟.prod inferInstance] B)
    (hae : ∀ᵐ ω ∂P, ω ∈ E → ∀ ν : Measure (Fld U), IsFree U K ν (fun y => y - regular U (M ω)) →
      ∀ᵐ y ∂ν, (ω, y) ∈ B) :
    ∀ᵐ ω ∂P, ω ∈ E → (ω, h ω) ∈ B :=
  frz_ae hh hK hM hB hae

/-- **Freezing a chart**: a random chart `F ω` on a random window `V ω` and a random test `T ω` with support in
`V ω`, all known from `𝒟`. The mean is `M ∘ F + Q log |F'|`, the kernel is `K(F z, F w)`. -/
theorem freeze_chg (γ : ℝ) (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {V : Ω → Window} {F : Ω → ℂ → ℂ}
    (hV : KnownBy 𝒟 P V) (hF : ∀ z, KnownBy 𝒟 P fun ω => (points (V ω)).indicator (F ω) z)
    (hc : ∀ᵐ ω ∂P, ω ∈ E → Conf (F ω) (V ω) U) {T : Ω → PlaneTest}
    (hT : ∀ z, KnownBy 𝒟 P fun ω => T ω z)
    (hTV : ∀ᵐ ω ∂P, ω ∈ E → tsupport (T ω) ⊆ points (V ω)) (h0 : ∀ᵐ ω ∂P, ω ∈ E → ∫ z, T ω z = 0) :
    ∀ᵐ ω ∂P, ω ∈ E →
      (P[E.indicator fun ω => cis (chg γ (V ω) (F ω) (h ω) (asTest (V ω) (T ω))) | 𝒟]) ω =
        charGaussian (∫ z, (M ω (F ω z) + corr γ (F ω) z) * T ω z)
          (pair (fun z w => K (F ω z) (F ω w)) (T ω) (T ω)) :=
  frz_chart γ hh hK hM hV hF hc hT hTV h0

/-- **The field in a random chart is again free given `𝒟`**, if the chart carries the kernel `K` into `K'` up
to functions of one variable. -/
theorem freeGivenOn_chg (γ : ℝ) (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {V : Window} {K' : ℂ → ℂ → ℝ}
    (hK' : Ker V K') {F : Ω → ℂ → ℂ} (hF : ∀ z ∈ points V, KnownBy 𝒟 P fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, ω ∈ E → Conf (F ω) V U)
    (hk : ∀ᵐ ω ∂P, ω ∈ E → ∃ a : ℂ → ℝ, ContinuousOn a (points V) ∧
      ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (F ω z) (F ω w) = K' z w + a z + a w) :
    FreeGivenOn 𝒟 P E V K' (fun ω z => M ω (F ω z) + corr γ (F ω) z)
      (fun ω => chg γ V (F ω) (h ω)) :=
  frz_free γ hh hK hM hK' hF hc hk

end Freeze

/-- The means `eq:kernelmean` are locally integrable, for all positions of the marks. -/
theorem locInt_mean (D : Anc6.Frame) (γ r : ℝ) (u v : ℂ) :
    LocallyIntegrableOn (D.mean γ r u v) (points D.win) :=
  locInt_mean' D γ r u v

end MoT.S05M6
