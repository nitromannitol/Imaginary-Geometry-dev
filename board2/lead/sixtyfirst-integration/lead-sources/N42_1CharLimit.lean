import IGBlueprint.Lib.N20_1T
import IGBlueprint.Fields
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional Gaussian characters extend from compactly supported
component cutoffs by L¹ approximation of the actual field pairing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CharLimit

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An L¹ approximation of an integrable random variable gives convergence
in measure of its conditional expectations. -/
theorem condExp_tendstoInMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : MeasurableSpace Ω} {X : Ω → E} {Xn : ℕ → Ω → E}
    (hX : Integrable X P) (hXn : ∀ n, Integrable (Xn n) P)
    (hlim : Tendsto (fun n => ∫ ω, ‖Xn n ω-X ω‖ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => P[Xn n|G]) atTop P[X|G] := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun _ => integrable_condExp.1) integrable_condExp.1
  have hbound (n : ℕ) : eLpNorm (P[Xn n|G]-P[X|G]) 1 P ≤
      ENNReal.ofReal (∫ ω, ‖Xn n ω-X ω‖ ∂P) := by
    rw [eLpNorm_congr_ae (condExp_sub (hXn n) hX G).symm,
      eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm integrable_condExp]
    exact ENNReal.ofReal_le_ofReal (integral_norm_condExp_le (Xn n-X))
  have hlim' := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => bot_le) hbound

/-- The canonical conditional mean and variance of the limiting scalar
are obtained by L¹ approximation and almost sure convergence of the
conditional variances. -/
theorem condExp_char_limit {G : MeasurableSpace Ω} {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ}
    (hX : Integrable X P) (hXn : ∀ n, Integrable (Xn n) P)
    (hlim : Tendsto (fun n => ∫ ω, ‖Xn n ω-X ω‖ ∂P) atTop (𝓝 0))
    {V : Ω → ℝ} {Vn : ℕ → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => Vn n ω) atTop (𝓝 (V ω)))
    (hchar : ∀ n, P[fun ω => cis (Xn n ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[Xn n|G] ω) (Vn n ω)) :
    letI := mΩ
    P[fun ω => cis (X ω)|G] =ᵐ[P] fun ω => charGaussian (P[X|G] ω) (V ω) := by
  letI := mΩ
  have hm := condExp_tendstoInMeasure (mΩ := mΩ) (P := P) (G := G) (X := X) (Xn := Xn) hX hXn hlim
  have hcont : Continuous cis := by unfold cis; fun_prop
  have hci (Y : Ω → ℝ) (hY : Integrable Y P) : Integrable (fun ω => cis (Y ω)) P :=
    (integrable_const (1:ℝ)).mono' (hcont.comp_aestronglyMeasurable hY.1)
      (Eventually.of_forall fun ω => (norm_cis (Y ω)).le)
  have hlimC : Tendsto (fun n => ∫ ω, ‖cis (Xn n ω)-cis (X ω)‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hlim
    apply integral_mono ((hci _ (hXn n)).sub (hci _ hX)).norm ((hXn n).sub hX).norm
    intro ω
    exact N20_1T.norm_cis_sub_le _ _
  have hc := condExp_tendstoInMeasure (mΩ := mΩ) (P := P) (G := G) (X := fun ω => cis (X ω))
    (Xn := fun n ω => cis (Xn n ω)) (hci _ hX) (fun n => hci _ (hXn n)) hlimC
  obtain ⟨r,hr,hrm⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨s,hs,hsc⟩ := (hc.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hrm,hsc,hV,ae_all_iff.2 hchar] with ω htm htc htv he
  have hmean := htm.comp hs.tendsto_atTop
  have hvar := htv.comp (hr.tendsto_atTop.comp hs.tendsto_atTop)
  have hfun : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  have hχ := (hfun.tendsto (P[X|G] ω,V ω)).comp (hmean.prodMk_nhds hvar)
  refine tendsto_nhds_unique htc ?_
  exact hχ.congr fun n => (he (r (s n))).symm

end IGBlueprint.Lib.N42_1CharLimit

#print axioms IGBlueprint.Lib.N42_1CharLimit.condExp_tendstoInMeasure
#print axioms IGBlueprint.Lib.N42_1CharLimit.condExp_char_limit
