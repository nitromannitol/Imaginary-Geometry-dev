import MoT.S06O4O

/-!
# 6.O4.

Given the geometry `𝒟` and the field on the open exterior of the right half-strip, the field on the right
half-strip is, in strip coordinates, the harmonic continuation `a_0(0) + d x + P_0(x,y)` from the cut plus an
independent mixed field `G⁺`. Words: `Anc6Def`, `Anc_6_2` (`FreeGivenOn`, `FreeEnd`, `seen`, `seenMod`, `fresh`,
`mixField`), `S05M6Def` (`KnownBy`).

Differences from the plan:
* the row of the table wants random charts and windows given `𝒟`, on an event `E ∈ 𝒟`; so it is stated here. The
  plan's fixed chart is `𝒟 = ⊥`, `E = univ`;
* the mean is `Anc6.Frame.mean`, the only one in the text (`eq:kernelmean`), for `ℍ` and for `𝔻`, for every real `w`;
* the pin is the hypothesis `hpin` of `anc_6_2`, only on `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 S05M6

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}

/-- **6.O4, on an event `E ∈ 𝒟`.** The chart `F ω` is known from `𝒟` on `E` and has there the geometry `FreeEnd`; the
field in the strip has the modes of Lemma 6.1 (6.O2); the additive constant is fixed from the exterior (`hpin`).
Then (1) the coefficients `a_n(0)` at the cut are known from the observations; (2) `fresh d H`, that is
`H - a_0(0) - d x - P_0` on `x > 0`, is on `E` a mixed field independent of the observations. -/
theorem beyond_cut {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (D : Anc6.Frame) {E : Set Ω} {h : Ω → Fld D.win}
    {F : Ω → ℂ → ℂ} {U V : Ω → ℂ}
    (hh : FreeGivenOn 𝒟 P E D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
    (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P (E.indicator fun ω => F ω z))
    (hE : ∀ᵐ ω ∂P, ω ∈ E → FreeEnd D (F ω) (U ω) (V ω))
    (hH : ∀ᵐ ω ∂P, ω ∈ E → GoodModes (chg γ quantumStrip (F ω) (h ω)))
    (hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) (A ∩ E)) :
    (∀ n, ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧
      ∀ᵐ ω ∂P, ω ∈ E → mode n (chg γ quantumStrip (F ω) (h ω)) 0 = a ω) ∧
    AEMeasurable (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))) (P.restrict E) ∧
    ∀ A, MeasurableSet[seen 𝒟 D F h] A → ∀ B, MeasurableSet B →
      P (A ∩ E ∩ {ω | fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω)) ∈ B}) = P (A ∩ E) * mixField B :=
  on_event hγ.1.ne' hh hF hE hH hpin

/-- **6.O4 without an event**: the clauses (2), (3), (4) of `anc_6_2`. -/
theorem beyond_cut_univ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (D : Anc6.Frame) {h : Ω → Fld D.win}
    {F : Ω → ℂ → ℂ} {U V : Ω → ℂ}
    (hh : FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
    (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z)
    (hE : ∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω))
    (hH : ∀ᵐ ω ∂P, GoodModes (chg γ quantumStrip (F ω) (h ω)))
    (hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) A) :
    (∀ n, ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧
      (fun ω => mode n (chg γ quantumStrip (F ω) (h ω)) 0) =ᵐ[P] a) ∧
    HasLawOn P (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))) mixField ∧
    Indep (seen 𝒟 D F h) (MeasurableSpace.comap
      (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))) inferInstance) P := by
  have hF' : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z := fun z hz => KnownBy.of_measurable (hF z hz)
  obtain ⟨h1, h2⟩ := fresh_law hh hF' hE hH hγ.1.ne' hpin
  have hP := hh.prob
  replace h1 : AEMeasurable (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))) P := h1
  have h3 : P.map (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))) = mixField := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable h1 hB]
    have := h2 univ (@MeasurableSet.univ _ (seen 𝒟 D F h)) B hB
    rw [univ_inter, measure_univ, one_mul] at this
    exact this
  refine ⟨fun n => coef_known hF' hE hH n, ⟨h1, h3⟩, (Indep_iff _ _ _).2 ?_⟩
  rintro A _ hA ⟨B, hB, rfl⟩
  have e := h2 A hA B hB
  rw [← h3, Measure.map_apply_of_aemeasurable h1 hB] at e
  exact e

end MoT.S06O4
