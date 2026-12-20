import IGBlueprint.Lib.N4_1AmbientFubini
import IGBlueprint.Lib.N2_2Act

/-! The actual block-average integral admits a joint spatial version.
This is the precise approximation used in `FieldMartAt`, including a
random stopping time and a final partially stopped cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 (mΩ.prod mZ)}
  {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

/-- Construct the joint spatial stochastic integral from the exact
block-average stopped sums and identify almost all pointwise versions. -/
theorem exists_ambient_block_integral (hX : IsSqMart F P X (clockA τ))
    (hτ : Measurable τ)
    (hXp : IsSqMart G (P.prod Q) (fun t p => X t p.1) (clockA (τ ∘ Prod.fst)))
    {g : Ω × Z → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand G g K) (hgs : ∀ z, IsIntegrand F (fun ω => g (ω,z)) K) :
    ∃ J : Ω × Z → ℝ, Measurable J ∧ MemLp J 2 (P.prod Q) ∧
      (∀ᵐ z ∂Q, TendstoInMeasure P (predSum X (fun ω => g (ω,z))) atTop (fun ω => J (ω,z))) ∧
      TendstoInMeasure P (fun n ω => ∫ z, predSum X (fun ω => g (ω,z)) n ω ∂Q)
        atTop (fun ω => ∫ z, J (ω,z) ∂Q) := by
  let R (n : ℕ) := predSum (fun t (p : Ω × Z) => X t p.1) g n
  obtain ⟨I,hI,hIL,hlim⟩ := hXp.exists_limit_predSum (hτ.comp measurable_fst) hg
  let J := hI.aestronglyMeasurable.mk I
  have hJm : Measurable J := hI.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hIJ : I =ᵐ[P.prod Q] J := hI.aestronglyMeasurable.ae_eq_mk
  have hJ : MemLp J 2 (P.prod Q) := hI.ae_eq hIJ
  have hR (n : ℕ) : MemLp (R n) 2 (P.prod Q) :=
    hXp.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)
  have hJL : Tendsto (fun n => eLpNorm (R n-J) 2 (P.prod Q)) atTop (𝓝 0) := by
    refine hIL.congr fun n => eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hIJ)
  have hJlim := hlim.congr_right hIJ
  refine ⟨J,hJm,hJ,?_,?_⟩
  · obtain ⟨s,hs,hpoint⟩ := hJlim.exists_seq_tendsto_ae
    have hp := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := Q) (ν := P)).quasiMeasurePreserving.ae hpoint)
    filter_upwards [hp] with z hz
    obtain ⟨L,hL,-,hLim⟩ := hX.exists_limit_predSum hτ (hgs z)
    have hseq : TendstoInMeasure P (fun n => predSum X (fun ω => g (ω,z)) (s n))
        atTop (fun ω => J (ω,z)) := by
      apply tendstoInMeasure_of_tendsto_ae
        (fun n => (hX.memLp_elemSum ((hgs z).adapted (s n)) ((hgs z).abs_coef_le (s n))).aestronglyMeasurable)
      exact hz
    exact hLim.congr_right (tendstoInMeasure_ae_unique (hLim.comp hs.tendsto_atTop) hseq)
  · have hintR (n : ℕ) : Integrable (R n) (P.prod Q) := (hR n).integrable one_le_two
    have hintJ := hJ.integrable one_le_two
    have h1 : Tendsto (fun n => eLpNorm (R n-J) 1 (P.prod Q)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJL (fun _ => bot_le)
        (fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hR n).sub hJ).aestronglyMeasurable)
    have h2 : Tendsto (fun n => ∫ p, ‖R n p-J p‖ ∂P.prod Q) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simp only [Function.comp_def,ENNReal.toReal_zero] at h
      refine h.congr fun n => ?_
      rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
        ((hintR n).sub hintJ),ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      rfl
    change TendstoInMeasure P (fun n ω => ∫ z,R n (ω,z) ∂Q) atTop (fun ω => ∫ z,J (ω,z) ∂Q)
    exact ambient_fubini_product_L1 hintR hintJ h2

end IGBlueprint.Lib.N4_1
