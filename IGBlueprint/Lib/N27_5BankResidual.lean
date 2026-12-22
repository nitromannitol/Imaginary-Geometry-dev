import IGBlueprint.Lib.N25_5BankRandomMoment
import IGBlueprint.Lib.N25_5BankWeak
import InteractingSLE.Spec.Sec5.Aux61FibKTilt

/-! The residual of a conditional Gaussian field read through a bank chart
vanishes at the flat side, on any recorded event on which the chart is defined. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric

open scoped N25Bank

namespace IGBlueprint.Lib.N27_5

/-- A conditional Gaussian description survives conditioning on a recorded event. -/
theorem greenGiven_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {U : Window}
    {Y M : Ω → Fld U} {A : Ω → Set ℂ}
    (h : letI := mΩ; GreenGiven P G Y M A) (hY : AEMeasurable Y P)
    {E : Set Ω} (hE : MeasurableSet[G] E) (h0 : P E ≠ 0) :
    letI := mΩ; GreenGiven (P[|E]) G Y M A := by
  letI := mΩ
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure h0
  have hac : P[|E] ≪ P := cond_absolutelyContinuous
  refine ⟨h.1.mono_ac hac, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, hCB⟩ := h.2.1 B hB
    exact ⟨C, hC, hac.ae_le hCB⟩
  have hint : Integrable (fun ω => cis (Y ω φ)) P := by
    have hm : AEStronglyMeasurable (fun ω => cis (Y ω φ)) P := by
      have h1 : AEMeasurable (fun ω => Y ω φ) P :=
        (measurable_distOn_apply φ).comp_aemeasurable hY
      exact ((by unfold cis; fun_prop : Measurable cis).comp_aemeasurable h1).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (Eventually.of_forall fun ω => ?_)
    rw [cis, Complex.norm_exp_ofReal_mul_I]
  exact (InteractingSLE.Sec5.Aux61FibK.condExp_cond_ae_eq hG hE hint).trans (hac.ae_le (h.2.2 φ))

/-- The pulled residual of a bank chart has no trace on the flat side. -/
theorem ae_bankTest_pull {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {V : Window}
    {A : Ω → Window} {Y : Ω → Fld V} {f : Ω → ℂ → ℂ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) (points ∘ A))
    (hAV : ∀ x, A x ≤ V) (hf : Measurable[G] f) {E : Set Ω} (hE : MeasurableSet[G] E)
    (hs : ∀ᵐ x ∂P, x ∈ E → BankChartHyp[points (A x), (1 : ℝ), f x])
    {ψ : ℝ → ℝ} (hψs : smoothReal ψ) (hψc : HasCompactSupport ψ)
    (hψ : tsupport ψ ⊆ Ioo (-1) 1) :
    ∀ᵐ x ∂P, x ∈ E →
      Tendsto (fun n => pullAdd (hCap 1) (f x) 0 (Y x) (bankTest (hCap 1) ψ n)) atTop (𝓝 0) := by
  letI := mΩ
  by_cases h0 : P E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxE using absurd hxE hx
  set μ := P[|E] with hμ
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure h0
  have hac : μ ≪ P := cond_absolutelyContinuous
  have hY : AEMeasurable Y P := N25_5BankResidual.residual_aemeasurable h
  have h' : GreenGiven μ G Y (fun _ => 0) (points ∘ A) := greenGiven_cond hG h hY hE h0
  have hrec : Recorded μ G f :=
    ⟨(hf.mono hG le_rfl).aemeasurable, fun B hB => ⟨f ⁻¹' B, hf hB, Eventually.of_forall
      fun _ => Iff.rfl⟩⟩
  have hs' : ∀ᵐ x ∂μ, A x ≤ A x ∧ A x ≤ V ∧ BankChartHyp[points (A x), (1 : ℝ), f x] := by
    filter_upwards [hac.ae_le hs, ae_cond_mem (hG _ hE)] with x hx hxE
    exact ⟨le_rfl, hAV x, hx hxE⟩
  obtain ⟨R, hR, hReq, hM⟩ :=
    N25_5BankRandomMoment.exists_pulled_residual hG h' hrec hs'
  have hMom : N25_5BankMoments.CollarMoment μ R (2 * Real.pi) := hM
  have hT := N25_5BankWeak.ae_bankTest_of_compact one_pos (by positivity) hR hMom ψ
  have hboth : ∀ᵐ x ∂μ,
      Tendsto (fun n => pullAdd (hCap 1) (f x) 0 (Y x) (bankTest (hCap 1) ψ n)) atTop (𝓝 0) := by
    filter_upwards [hT, hReq] with x hx hxe
    have h1 := hx hψs hψc hψ
    rw [hxe] at h1
    exact h1
  have hc : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P E)
  change ∀ᵐ x ∂((P E)⁻¹ • P.restrict E), _ at hboth
  rw [Measure.ae_ennreal_smul_measure_iff hc] at hboth
  exact (ae_restrict_iff' (hG _ hE)).1 hboth

end IGBlueprint.Lib.N27_5
