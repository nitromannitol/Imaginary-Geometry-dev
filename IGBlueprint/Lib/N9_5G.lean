import IGBlueprint.Lib.N9_5

/-!
# Node 9.5, (C2): exact Cameron–Martin density for a Green-potential shift

For an admissible window `U`, a locally integrable mean `m`, a test `f` and a field `G` that pairs
as the Green covariance of `f` (`G g = greenCov U f g`, the defining property of
`greenPotential f`):

  `(gffLaw U m).map (· + G) = weight (gffLaw U m) (exp ((h − m) f − greenCov U f f / 2))`.

Route: QuantumZipper's `CameronMartin.map_tiltMeasure_path` for the centred process
`X φ h = (h − m) φ` and the one-point weight `σ = δ_f`. Here `K(·, σ) = greenCov U f ·`
(`hX.covariance_eq`), `K(σ, σ) = greenCov U f f`, and `Xσ = (h − m) f`. The cylinder σ-algebra of
`Fld U` is the pull-back of the product σ-algebra by the pairings, so two laws on `Fld U` with the
same law of pairings are equal (`fld_eq_of_map_ev`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N9_5

open IGBlueprint LQGMetric QuantumZipper.CameronMartin IGBlueprint.Lib.N25_2

variable {W : Window}

/-- Two laws of fields with the same law of pairings are equal. -/
theorem fld_eq_of_map_ev {μ ν : Measure (Fld W)} (h : μ.map ev = ν.map ev) : μ = ν := by
  ext s hs
  rcases hs with ⟨B, hB, rfl⟩
  show μ (ev ⁻¹' B) = ν (ev ⁻¹' B)
  rw [← Measure.map_apply measurable_ev hB, ← Measure.map_apply measurable_ev hB, h]

/-- **(C2) Cameron–Martin for the Green potential**, exact density. -/
theorem cm_green {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (f : Test U) {G : Fld U}
    (hG : ∀ g : Test U, G g = greenCov (points U) f g) :
    (gffLaw U m).map (· + G) = weight (gffLaw U m)
      (fun T => Real.exp ((T - regular U m) f - greenCov (points U) f f / 2)) := by
  have hZ := isZeroBoundaryGFF_gffLaw hU hm
  have hX : IsZBGFFProcess U (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m) := hZ.process
  have hsupp : (Finsupp.single f (1 : ℝ)).support = {f} :=
    Finsupp.support_single_ne_zero _ one_ne_zero
  have hcs : ∀ j, covShift (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m)
      (Finsupp.single f 1) j = greenCov (points U) f j := fun j => by
    simp only [covShift, covK, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact Eq.trans (covariance_comm _ _) (hX.covariance_eq _ _)
  have hcn : covNorm (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m)
      (Finsupp.single f 1) = greenCov (points U) f f := by
    simp only [covNorm, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact hcs f
  have hcomb : ∀ T : Fld U, QuantumZipper.CameronMartin.comb
      (fun φ (T : Fld U) => (T - regular U m) φ) (Finsupp.single f 1) T = (T - regular U m) f :=
    fun T => by
    simp only [QuantumZipper.CameronMartin.comb, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
  have hcm := map_tiltMeasure_path hX.gaussian hX.measurable hX.centered (Finsupp.single f 1)
  have hA : Measurable fun (T : Fld U) (j : Test U) => (T - regular U m) j :=
    measurable_ev.comp (measurable_sub_fld _)
  have hF : Measurable fun (T : Fld U) (j : Test U) => (T - regular U m) j +
      covShift (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m) (Finsupp.single f 1) j :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  have hS : Measurable fun (v : Test U → ℝ) (j : Test U) => v j + regular U m j :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).add_const _
  apply fld_eq_of_map_ev
  have L : ((gffLaw U m).map (· + G)).map ev = (gffLaw U m).map (fun (T : Fld U) (j : Test U) =>
      (T - regular U m) j + covShift (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m)
        (Finsupp.single f 1) j + regular U m j) := by
    rw [Measure.map_map measurable_ev (measurable_add_fld G)]
    congr 1
    funext T j
    show T j + G j = (T j - regular U m j) + covShift (fun φ (T : Fld U) => (T - regular U m) φ)
      (gffLaw U m) (Finsupp.single f 1) j + regular U m j
    rw [hG, hcs]
    ring
  have R : (weight (gffLaw U m)
      (fun T => Real.exp ((T - regular U m) f - greenCov (points U) f f / 2))).map ev =
      ((gffLaw U m).map (fun (T : Fld U) (j : Test U) => (T - regular U m) j +
        covShift (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m)
          (Finsupp.single f 1) j)).map (fun (v : Test U → ℝ) (j : Test U) => v j + regular U m j) := by
    rw [← hcm, Measure.map_map hS hA]
    unfold weight tiltMeasure
    congr 1
    · funext T j
      show T j = (T j - regular U m j) + regular U m j
      ring
    · congr 1
      funext T
      show ENNReal.ofReal (Real.exp ((T - regular U m) f - greenCov (points U) f f / 2)) =
        ((Real.exp (QuantumZipper.CameronMartin.comb (fun φ (T : Fld U) => (T - regular U m) φ)
          (Finsupp.single f 1) T -
          covNorm (fun φ (T : Fld U) => (T - regular U m) φ) (gffLaw U m)
            (Finsupp.single f 1) / 2)).toNNReal : ℝ≥0∞)
      rw [hcomb, hcn]
      rfl
  rw [L, R, Measure.map_map hS hF]
  rfl

/-- (C2) on the strip, for the two vertical means. -/
theorem cm_green_strip (m : ℂ → ℝ) (hm : Continuous m) (f : Test strip) {G : Fld strip}
    (hG : ∀ g : Test strip, G g = greenCov (points strip) f g) :
    (gffLaw strip m).map (· + G) = weight (gffLaw strip m)
      (fun T => Real.exp ((T - regular strip m) f - greenCov (points strip) f f / 2)) :=
  cm_green zbAdmissible_strip (hm.locallyIntegrable.locallyIntegrableOn _) f hG

/-- **(C3) The combination.** Two tilted field laws read along a common path: if on a coupling
the two paths agree and the first density is `r(path)` times the second, the first path law is the
second weighted by `r`. -/
theorem c3 {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} {h₁ h₂ : Ω → X} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {M₁ M₂ : X → Y} (hM₁ : Measurable M₁) (hM₂ : Measurable M₂)
    {d₁ d₂ : X → ℝ} (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) {r : Y → ℝ} (hr : Measurable r)
    (hr0 : ∀ y, 0 ≤ r y)
    (hc : ∀ᵐ ω ∂Q, M₁ (h₁ ω) = M₂ (h₂ ω))
    (hd : ∀ᵐ ω ∂Q, d₁ (h₁ ω) = r (M₂ (h₂ ω)) * d₂ (h₂ ω)) :
    (weight (Q.map h₁) d₁).map M₁ = weight ((weight (Q.map h₂) d₂).map M₂) r := by
  ext E hE
  have m1 : Measurable fun x => ENNReal.ofReal (d₁ x) := ENNReal.measurable_ofReal.comp hd₁
  have m2 : Measurable fun x => ENNReal.ofReal (d₂ x) := ENNReal.measurable_ofReal.comp hd₂
  have mr : Measurable fun y => ENNReal.ofReal (r y) := ENNReal.measurable_ofReal.comp hr
  have g2 : Measurable fun x => E.indicator (fun y => ENNReal.ofReal (r y)) (M₂ x) :=
    (mr.indicator hE).comp hM₂
  have g3 : Measurable fun x => ENNReal.ofReal (d₂ x) *
      E.indicator (fun y => ENNReal.ofReal (r y)) (M₂ x) := m2.mul g2
  rw [Measure.map_apply hM₁ hE, weight, withDensity_apply _ (hM₁ hE),
    ← lintegral_indicator (hM₁ hE), lintegral_map (m1.indicator (hM₁ hE)) hh₁,
    weight, withDensity_apply _ hE, ← lintegral_indicator hE,
    lintegral_map (mr.indicator hE) hM₂, weight,
    lintegral_withDensity_eq_lintegral_mul _ m2 g2]
  simp only [Pi.mul_apply]
  rw [lintegral_map g3 hh₂]
  refine lintegral_congr_ae ?_
  filter_upwards [hc, hd] with ω h1 h2
  by_cases hm : M₂ (h₂ ω) ∈ E
  · have hm1 : h₁ ω ∈ M₁ ⁻¹' E := by
      show M₁ (h₁ ω) ∈ E
      rw [h1]
      exact hm
    rw [indicator_of_mem hm1, indicator_of_mem hm, h2, ENNReal.ofReal_mul (hr0 _), mul_comm]
  · have hm1 : h₁ ω ∉ M₁ ⁻¹' E := by
      show M₁ (h₁ ω) ∉ E
      rw [h1]
      exact hm
    rw [indicator_of_notMem hm1, indicator_of_notMem hm, mul_zero]

end IGBlueprint.Lib.N9_5
