import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Node 7.2: densities on growing observation fields pass to the limit

If on the event `E n` of the field `𝒜 n` the law `μ'` has the density `m n` with respect to `μ`, then on
an event `G` contained in every `E n`, where `m n → ℓ`, the law `μ'` has the density `ℓ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N7_2Fin

variable {X : Type*} [mX : MeasurableSpace X] {μ μ' : Measure X} [IsFiniteMeasure μ]
  [IsFiniteMeasure μ'] {𝒜 : Filtration ℕ mX} {E : ℕ → Set X} {m : ℕ → X → ℝ}

omit [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
/-- Integration against a density known only on a smaller field. -/
theorem lintegral_of_dens {m₀ : MeasurableSpace X} (hle : m₀ ≤ mX) {S : Set X}
    (hS : MeasurableSet[m₀] S) {d : X → ℝ≥0∞} (hdm : Measurable[mX] (S.indicator d))
    (hd : ∀ A, MeasurableSet[m₀] A → μ' (A ∩ S) = ∫⁻ x in A ∩ S, d x ∂μ)
    {f : X → ℝ≥0∞} (hf : Measurable[m₀] f) :
    ∫⁻ x in S, f x ∂μ' = ∫⁻ x in S, f x * d x ∂μ := by
  have hSm := hle _ hS
  have e : ∀ f : X → ℝ≥0∞, ∫⁻ x in S, f x * d x ∂μ = ∫⁻ x in S, f x * S.indicator d x ∂μ :=
    fun f => setLIntegral_congr_fun hSm fun x hx => by simp only [indicator_of_mem hx]
  refine @Measurable.ennreal_induction X m₀
    (fun f => ∫⁻ x in S, f x ∂μ' = ∫⁻ x in S, f x * d x ∂μ) ?_ ?_ ?_ f hf
  · intro c A hA
    have hAm := hle _ hA
    have h1 : ∀ x, A.indicator (fun _ => c) x * d x = c * A.indicator d x := fun x => by
      by_cases hx : x ∈ A <;> simp [hx]
    have h2 : ∫⁻ x in S, c * A.indicator d x ∂μ = c * ∫⁻ x in S, A.indicator d x ∂μ := by
      have h3 : ∀ x ∈ S, A.indicator d x = A.indicator (S.indicator d) x := fun x hx => by
        by_cases hxA : x ∈ A <;> simp [hxA, hx]
      rw [setLIntegral_congr_fun hSm (g := fun x => c * A.indicator (S.indicator d) x)
        fun x hx => by simp only [h3 x hx],
        setLIntegral_congr_fun hSm (f := A.indicator d) (g := A.indicator (S.indicator d)) h3,
        lintegral_const_mul _ (hdm.indicator hAm)]
    simp only [h1]
    rw [h2, setLIntegral_indicator hAm, setLIntegral_indicator hAm, setLIntegral_const, hd A hA]
  · intro f g _ hf hg h1 h2
    have hfm := hf.mono hle le_rfl
    simp only [Pi.add_apply]
    rw [lintegral_add_left hfm, h1, h2, e f, e g, e fun x => f x + g x,
      ← lintegral_add_left (f := fun x => f x * S.indicator d x) (hfm.mul hdm)]
    simp only [add_mul]
  · intro f hf hmono h
    have hfm := fun n => (hf n).mono hle le_rfl
    rw [lintegral_iSup hfm hmono, e fun x => ⨆ n, f n x]
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun n x => f n x * S.indicator d x) (fun n => (hfm n).mul hdm)
      fun i j hij x => mul_le_mul_left (hmono hij x) _]
    exact iSup_congr fun n => (h n).trans (e _)

theorem levy_density (h𝒜 : ⨆ n, 𝒜 n = mX) (hE : ∀ n, MeasurableSet[𝒜 n] (E n))
    (hm : ∀ n, Measurable[𝒜 n] ((E n).indicator (m n))) (hm0 : ∀ n x, 0 ≤ m n x)
    (hd : ∀ n A, MeasurableSet[𝒜 n] A →
      μ' (A ∩ E n) = ∫⁻ x in A ∩ E n, ENNReal.ofReal (m n x) ∂μ)
    {G : Set X} (hG : MeasurableSet G) {l : X → ℝ} (hGE : ∀ x ∈ G, ∀ n, x ∈ E n)
    (hl0 : ∀ x ∈ G, 0 ≤ l x) (hl : ∀ x ∈ G, Tendsto (fun n => m n x) atTop (𝓝 (l x)))
    {A : Set X} (hA : MeasurableSet A) :
    μ' (A ∩ G) = ∫⁻ x in A ∩ G, ENNReal.ofReal (l x) ∂μ := by
  set ν := μ + μ' with hν
  have hμν : μ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  set h : X → ℝ := fun x => (μ.rnDeriv ν x).toReal with hh
  have hhi : Integrable h ν := Measure.integrable_toReal_rnDeriv
  have hhS : ∀ S, MeasurableSet S → ∫ x in S, h x ∂ν = μ.real S := fun S _ =>
    Measure.setIntegral_toReal_rnDeriv hμν S
  have hhm : Measurable h := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hh0 : ∀ x, 0 ≤ h x := fun x => ENNReal.toReal_nonneg
  -- the conditional expectation on `E n`
  have hc : ∀ n, ∀ᵐ x ∂ν, x ∈ E n → (ν[h | 𝒜 n]) x = 1 / (1 + m n x) := by
    intro n
    have hEm := (𝒜.le n) _ (hE n)
    set g : X → ℝ := (E n).indicator fun x => 1 / (1 + m n x) with hg
    have hge : g = (E n).indicator fun x => 1 / (1 + (E n).indicator (m n) x) := by
      funext x
      by_cases hx : x ∈ E n <;> simp [hg, hx]
    have hgm : Measurable[𝒜 n] g := by
      rw [hge]
      exact (measurable_const.div (measurable_const.add (hm n))).indicator (hE n)
    have hg0 : ∀ x, 0 ≤ g x := fun x => indicator_nonneg
      (fun x _ => div_nonneg zero_le_one (add_nonneg zero_le_one (hm0 n x))) x
    have hgb : ∀ x, ‖g x‖ ≤ 1 := fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]
      by_cases hx : x ∈ E n
      · simp only [hg, indicator_of_mem hx]
        rw [div_le_one (by linarith [hm0 n x])]; linarith [hm0 n x]
      · simp only [hg, indicator_of_notMem hx]; exact zero_le_one
    have hgi : Integrable g ν := Integrable.of_bound
      (hgm.mono (𝒜.le n) le_rfl).aestronglyMeasurable 1 (ae_of_all _ hgb)
    have hmm : Measurable ((E n).indicator (m n)) := (hm n).mono (𝒜.le n) le_rfl
    have key : ∀ S, MeasurableSet[𝒜 n] S → ∫ x in S, g x ∂ν = μ.real (S ∩ E n) := fun S hS => by
      have hSm := (𝒜.le n) _ hS
      have hlin : ∫⁻ x in S, ENNReal.ofReal (g x) ∂ν = μ (S ∩ E n) := by
        have e1 : ∀ ξ : Measure X, ∫⁻ x in S, ENNReal.ofReal (g x) ∂ξ =
            ∫⁻ x in S ∩ E n, ENNReal.ofReal (g x) ∂ξ := fun ξ => by
          rw [inter_comm, ← setLIntegral_indicator hEm]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ E n <;> simp [hg, hx]
        have hgE : Measurable fun x => ENNReal.ofReal (g x) :=
          (hgm.mono (𝒜.le n) le_rfl).ennreal_ofReal
        have hSE := hSm.inter hEm
        have hdm : Measurable ((S ∩ E n).indicator fun x => ENNReal.ofReal (m n x)) := by
          have : (S ∩ E n).indicator (fun x => ENNReal.ofReal (m n x)) =
              S.indicator fun x => ENNReal.ofReal ((E n).indicator (m n) x) := by
            funext x
            by_cases hx : x ∈ S <;> by_cases hy : x ∈ E n <;> simp [hx, hy]
          rw [this]; exact hmm.ennreal_ofReal.indicator hSm
        have hμ' := lintegral_of_dens (μ := μ) (μ' := μ') (𝒜.le n) (hS.inter (hE n)) hdm
          (fun A hA => by rw [← inter_assoc]; exact hd n _ (hA.inter hS)) hgm.ennreal_ofReal
        rw [e1, hν, Measure.restrict_add, lintegral_add_measure, hμ', ← lintegral_add_left hgE]
        rw [setLIntegral_congr_fun hSE (g := fun _ => 1), setLIntegral_one]
        intro x hx
        have hp : (0 : ℝ) < 1 + m n x := by linarith [hm0 n x]
        simp only [hg, indicator_of_mem hx.2]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (hm0 n x)), ← ENNReal.ofReal_one]
        congr 1
        field_simp
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgi.aestronglyMeasurable.restrict,
        hlin]; rfl
    have h1 : g =ᵐ[ν] ν[(E n).indicator h | 𝒜 n] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (𝒜.le n) (hhi.indicator hEm)
        (fun S _ _ => hgi.integrableOn) (fun S hS _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable
      rw [key S hS, setIntegral_indicator hEm, hhS _ (((𝒜.le n) _ hS).inter hEm)]
    filter_upwards [h1, condExp_indicator hhi (hE n)] with x hx1 hx2 hx
    rw [hx2, indicator_of_mem hx] at hx1
    rw [← hx1, hg, indicator_of_mem hx]
  -- the limit
  have hlim := tendsto_ae_condExp (μ := ν) (ℱ := 𝒜) h
  have hhl : ∀ᵐ x ∂ν, x ∈ G → h x = 1 / (1 + l x) := by
    filter_upwards [ae_all_iff.2 hc, hlim] with x h1 h2 hx
    rw [h𝒜, condExp_of_stronglyMeasurable le_rfl hhm.stronglyMeasurable hhi] at h2
    have hne : 1 + l x ≠ 0 := by linarith [hl0 x hx]
    exact tendsto_nhds_unique h2 ((Tendsto.div tendsto_const_nhds ((hl x hx).const_add 1) hne).congr
      fun n => (h1 n (hGE x hx n)).symm)
  have hS := hA.inter hG
  set S := A ∩ G with hSd
  have hlh : ∀ᵐ x ∂ν.restrict S, ENNReal.ofReal (h x) * ENNReal.ofReal (l x) =
      ENNReal.ofReal (1 - h x) := by
    filter_upwards [ae_restrict_of_ae hhl, ae_restrict_mem hS] with x h1 h2
    have h3 := h1 h2.2
    have h4 := hl0 x h2.2
    rw [← ENNReal.ofReal_mul (hh0 x), h3]
    congr 1
    field_simp
    ring
  have hμr : μ.restrict S = (ν.restrict S).withDensity fun x => ENNReal.ofReal (h x) := by
    rw [← restrict_withDensity hS]
    congr 1
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
    rw [hh, ENNReal.ofReal_toReal hx.ne]
  have hh1 : ∀ᵐ x ∂ν.restrict S, 0 ≤ 1 - h x := by
    filter_upwards [ae_restrict_of_ae hhl, ae_restrict_mem hS] with x h1 h2
    have h4 := hl0 x h2.2
    rw [h1 h2.2, sub_nonneg, div_le_one (by linarith)]
    linarith
  have hli : Integrable (fun x => 1 - h x) (ν.restrict S) :=
    ((integrable_const 1).sub hhi).integrableOn
  rw [hμr, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      hhm.ennreal_ofReal.aemeasurable (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hlh, ← ofReal_integral_eq_lintegral_ofReal hli hh1,
    integral_sub (integrable_const 1) hhi.integrableOn, hhS S hS]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [hν, measureReal_add_apply, add_sub_cancel_left, ofReal_measureReal]

end IGBlueprint.Lib.N7_2Fin
