import IGBlueprint.Lib.N4_1NoiseCoordinates
import IGBlueprint.Lib.N4_1ShareSubsequence
import IGBlueprint.Lib.N2_2Law
import LQGMetric.Field.StandardBorelRange
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compare the full conditional fields after adjoining the common sealed
Gaussian coordinates. The shared deterministic shift is the entire reference
conditional mean; only its difference from the other mean needs a local
active-component representation. The argument uses the actual countable
Green realization and the common reading subsequence. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
namespace IGBlueprint.Lib.N4_1
open LQGMetric

/-- A finite linear combination of the common distribution coordinates. -/
def observationTest (U : Window) (J : Finset CoordJ) (u : CoordJ → ℝ) : Test U :=
  ∑ j ∈ J, u j • comb U j

private def wave (J : Finset CoordJ) (u : CoordJ → ℝ) (x : CoordJ → ℝ) :=
  cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ))

private theorem wave_add (J : Finset CoordJ) (u : CoordJ → ℝ) (x y : CoordJ → ℝ) :
    wave J u (x+y) = wave J u x * wave J u y := by
  simp only [wave,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem wave_continuous (J : Finset CoordJ) (u : CoordJ → ℝ) : Continuous (wave J u) := by
  unfold wave
  fun_prop

/-- Finite observation coordinates give exactly the character of the
corresponding distribution test. -/
theorem observation_testWave {U : Window} (T : Fld U) (J : Finset CoordJ) (u : CoordJ → ℝ) :
    cexp (I * ((∑ j ∈ J, u j * pairJ U T j : ℝ) : ℂ)) = cis (T (observationTest U J u)) := by
  unfold observationTest pairJ cis
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rw [mul_comm]

/-- The shared sealed law is the actual Green noise plus the reference
ambient conditional mean, with all finite test characters. -/
theorem exists_shifted_sealed_noise {U : Window} (M : Fld U)
    {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (ψ : CoordJ → HTest) :
    ∃ P : Measure (CoordJ → ℝ), IsProbabilityMeasure P ∧
      ∀ J u, ∫ x, cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ)) ∂P =
        charGaussian (M (observationTest U J u))
          (greenCov D (∑ j ∈ J, u j • ψ j : HTest) (∑ j ∈ J, u j • ψ j : HTest)) := by
  obtain ⟨ν,hν,hchar⟩ := exists_ambient_coordinate_noise hD hDH ψ
  letI := hν
  let f (x : CoordJ → ℝ) := x + pairJ U M
  have hf : Measurable f := measurable_id.add_const _
  refine ⟨ν.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_⟩
  intro J u
  change (∫ x, wave J u x ∂ν.map f) = _
  rw [integral_map hf.aemeasurable (wave_continuous J u).measurable.aestronglyMeasurable]
  simp only [f,wave_add,integral_mul_const]
  change (∫ x, cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ)) ∂ν) *
    cexp (I * ((∑ j ∈ J, u j * pairJ U M j : ℝ) : ℂ)) = _
  rw [hchar,observation_testWave]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_limit {V : Window} {α : Measure (Fld V)} [IsProbabilityMeasure α]
    {f : ℕ → Fld V → CoordJ → ℝ} {g : Fld V → CoordJ → ℝ}
    (hf : ∀ n, Measurable (f n)) (hlim : ∀ᵐ x ∂α,Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Tendsto (fun n => ∫ x, wave J u (f n x) ∂α) atTop (𝓝 (∫ x, wave J u (g x) ∂α)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((wave_continuous J u).measurable.comp (hf n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
  · unfold wave
    rw [Complex.norm_exp_I_mul_ofReal]
  · exact hlim.mono fun x hx => ((wave_continuous J u).tendsto _).comp hx

/-- Absolute continuity of the actual conditional laws from the limiting
active Green characters and the common sealed Green form. Here the active
law comparison is on one buffered unzipped observation, even though the
ambient tests may meet the lost set. -/
theorem ac_of_conditional_green_split {U V : Window}
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld V)} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hαβ : α ≪ β) (M N : Fld U) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (ψ : CoordJ → HTest) (Cα Cβ : Finset CoordJ → (CoordJ → ℝ) → ℝ)
    (hμ : ∀ J u, ∫ T, cis (T (observationTest U J u)) ∂μ =
      charGaussian (N (observationTest U J u))
        (Cα J u + greenCov D (∑ j ∈ J, u j • ψ j : HTest) (∑ j ∈ J, u j • ψ j : HTest)))
    (hν : ∀ J u, ∫ T, cis (T (observationTest U J u)) ∂ν =
      charGaussian (M (observationTest U J u))
        (Cβ J u + greenCov D (∑ j ∈ J, u j • ψ j : HTest) (∑ j ∈ J, u j • ψ j : HTest)))
    {f : ℕ → Fld V → CoordJ → ℝ} (hf : ∀ n, Measurable (f n))
    (hi : ∀ n j, Integrable (fun x => f n x j) β)
    (hc : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ x, ‖f n x j - f k x j‖ ∂β) ≤ ε)
    (hactiveα : ∀ J u, Tendsto (fun n => ∫ x, cexp (I * ((∑ j ∈ J, u j * f n x j : ℝ) : ℂ)) ∂α) atTop
      (𝓝 (charGaussian (N (observationTest U J u) - M (observationTest U J u)) (Cα J u))))
    (hactiveβ : ∀ J u, Tendsto (fun n => ∫ x, cexp (I * ((∑ j ∈ J, u j * f n x j : ℝ) : ℂ)) ∂β) atTop
      (𝓝 (charGaussian 0 (Cβ J u)))) : μ ≪ ν := by
  obtain ⟨m,hm,ha⟩ := common_reading_subsequence (f := f) hi hc
  have hβ : ∀ᵐ x ∂β, ∃ g : CoordJ → ℝ,Tendsto (fun n => f (m n) x) atTop (𝓝 g) := by
    filter_upwards [ha] with x hx
    choose g hg using hx
    exact ⟨g,tendsto_pi_nhds.mpr hg⟩
  obtain ⟨g,hg,hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hf (m n)).aemeasurable) hβ
  have hA J u : (∫ x, wave J u (g x) ∂α) =
      charGaussian (N (observationTest U J u) - M (observationTest U J u)) (Cα J u) :=
    tendsto_nhds_unique (wave_limit (fun n => hf (m n)) (hαβ.ae_le hlim) J u) ((hactiveα J u).comp hm)
  have hB J u : (∫ x, wave J u (g x) ∂β) = charGaussian 0 (Cβ J u) :=
    tendsto_nhds_unique (wave_limit (fun n => hf (m n)) hlim J u) ((hactiveβ J u).comp hm)
  obtain ⟨P,hP,hsealed⟩ := exists_shifted_sealed_noise M hD hDH ψ
  letI := hP
  let R (p : Fld V × (CoordJ → ℝ)) := g p.1 + p.2
  have hR : Measurable R := (hg.comp measurable_fst).add measurable_snd
  have hEqμ : μ.map (pairJ U) = (α.prod P).map R := by
    apply N2_2Law.map_eq_of_cf (measurable_pairJ U) hR
    intro J u
    change (∫ T, wave J u (pairJ U T) ∂μ) = ∫ p, wave J u (R p) ∂α.prod P
    simp only [R,wave_add]
    rw [integral_prod_mul (fun x : Fld V => wave J u (g x)) (wave J u)]
    rw [show (fun T : Fld U => wave J u (pairJ U T)) = fun T => cis (T (observationTest U J u)) from
      funext fun T => observation_testWave T J u,hμ,hA]
    change _ = _ * (∫ y, cexp (I * ((∑ j ∈ J, u j * y j : ℝ) : ℂ)) ∂P)
    rw [hsealed]
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEqν : ν.map (pairJ U) = (β.prod P).map R := by
    apply N2_2Law.map_eq_of_cf (measurable_pairJ U) hR
    intro J u
    change (∫ T, wave J u (pairJ U T) ∂ν) = ∫ p, wave J u (R p) ∂β.prod P
    simp only [R,wave_add]
    rw [integral_prod_mul (fun x : Fld V => wave J u (g x)) (wave J u)]
    rw [show (fun T : Fld U => wave J u (pairJ U T)) = fun T => cis (T (observationTest U J u)) from
      funext fun T => observation_testWave T J u,hν,hB]
    change _ = _ * (∫ y, cexp (I * ((∑ j ∈ J, u j * y j : ℝ) : ℂ)) ∂P)
    rw [hsealed]
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hAC : μ.map (pairJ U) ≪ ν.map (pairJ U) := by
    rw [hEqμ,hEqν]
    exact (hαβ.prod (Measure.AbsolutelyContinuous.refl P)).map hR
  intro E hE
  have he := measurableEmbedding_pairJ U
  have hpre : pairJ U ⁻¹' (pairJ U '' E) = E := Set.preimage_image_eq _ he.injective
  have hz : ν.map (pairJ U) (pairJ U '' E) = 0 := by rw [he.map_apply,hpre,hE]
  have hzero := hAC hz
  rwa [he.map_apply,hpre] at hzero

end IGBlueprint.Lib.N4_1
