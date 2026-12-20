import IGBlueprint.Lib.N4_1AmbientTestedExhaustion
import IGBlueprint.Lib.N4_1AmbientTestedDiscrepancyRead
import IGBlueprint.Lib.N4_1AmbientTestedDriftRead
import IGBlueprint.Lib.N4_1AmbientDriftPointRead

/-! Assemble the point discrepancy limits and the actual tested
transport into the closed-cap tested conditional mean identity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {W V D C M : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {s : ℝ≥0 → Ω → ℝ≥0} {J : Set ℂ} {ψ : ℂ → ℂ}

set_option maxHeartbeats 1200000 in
theorem ambient_field_mean_assemble
    (hX : IsSqMart F P (stoppedProcess M (stopE σ)) (clockA (stopE σ))) (hσ : Measurable σ)
    (hWc : ∀ ω, Continuous (W · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hgm : Measurable (fun p : Ω × (ℂ × ℝ) => ambientDiscrepancy W V D s σ J ψ p.1 p.2.1 p.2.2))
    (hgs : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × ℂ)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => ambientDiscrepancy W V D s σ J ψ p.2.1 p.2.2 (min p.1 (t:ℝ))))
    {T : ℝ≥0} (hT : ∀ ω, σ ω≤T)
    (hbound : ∀ ω, ∃ L : ℝ, ∀ z u, |ambientDiscrepancy W V D s σ J ψ ω z u|≤L)
    {Q : Measure ℂ} [IsProbabilityMeasure Q] (hQH : ∀ᵐ z ∂Q,z∈H) (hheight : Integrable Complex.im Q)
    {b : ℂ → ℝ} (hb : Measurable b) {L : ℝ} (hL : 0≤L) (hbL : ∀ z, |b z|≤L) (hbJ : ∀ z∉J,b z=0)
    (ξ ξ' : HTest) (hread : ∀ f, against f ξ=∫ z,b z*f z ∂Q)
    (hpush : ∀ f, against f ξ'=against (f ∘ ψ) ξ)
    (hCc : ∀ ω, Continuous (C · ω)) {Kc : ℝ} (hKc : 0≤Kc) (hCK : ∀ ω t, |C t ω|≤Kc)
    {m : ℂ → ℝ} {d : Ω × ℂ → ℝ} (hm : Integrable (fun z => m z*b z) Q) (hmm : Measurable m)
    (hdm : Measurable d) (hVm : Measurable (ambientPointDrift W C σ)) (hJm : MeasurableSet J)
    {I₀ : Ω → ℝ} (hI : TendstoInMeasure P (predSum (stoppedProcess M (stopE σ))
      (fun ω u => ambientTestedPoisson W σ ξ ω u-
        ambientTestedPoisson V (fun ω => s (σ ω) ω) ξ' ω (ambientRealClock (s · ω) u)*D u.toNNReal ω)) atTop I₀) :
    let g := fun p : Ω × ℂ => ambientDiscrepancy W V D s σ J ψ p.1 p.2
    (∀ n : ℕ, ∀ᵐ z ∂Q, TendstoInMeasure (P.restrict (ambientCoeffEvent Q g n))
      (predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip n (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-m z+J.indicator (fun z => ambientPointDrift W C σ (ω,z)) z)) →
    (fun ω => against m ξ+I₀ ω-(∫ u in below (stopE σ) ω∩Ioi 0,
      ambientTestedPoisson W σ ξ ω u*C u.toNNReal ω)) =ᵐ[P]
      fun ω => against (fun z => d (ω,z)) ξ := by
  intro g hpoint
  let drift (p : Ω × ℂ) := J.indicator (fun z => ambientPointDrift W C σ (p.1,z)) p.2
  have hdm' : Measurable drift := hVm.indicator (hJm.preimage measurable_snd)
  have hVi (ω : Ω) : Integrable (fun z => drift (ω,z)*b z) Q := by
    have hM := hdm'.comp (measurable_const.prodMk measurable_id : Measurable (fun z : ℂ => (ω,z)))
    refine ((hheight.const_mul (Kc*L))).mono' (hM.mul hb).aestronglyMeasurable ?_
    filter_upwards [hQH] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hzJ : z∈J
    · rw [show drift (ω,z)=ambientPointDrift W C σ (ω,z) from indicator_of_mem hzJ _]
      have h := mul_le_mul (ambient_point_drift_bound (σ:=σ) ω (hWc ω) hKc (hCc ω) (hCK ω) hz)
        (hbL z) (abs_nonneg _) (mul_nonneg hKc (show 0≤z.im from (show 0<z.im from hz).le))
      exact h.trans_eq (by ring)
    · rw [show drift (ω,z)=0 from indicator_of_notMem hzJ _,abs_zero,zero_mul]
      exact mul_nonneg (mul_nonneg hKc hL) (show 0≤z.im from (show 0<z.im from hz).le)
  have hJ : TendstoInMeasure P (predSum (stoppedProcess M (stopE σ)) (fun ω u => ∫ z,g (ω,z) u*b z ∂Q)) atTop I₀ := by
    refine hI.congr_left (fun n => ae_of_all _ fun ω => ?_)
    obtain ⟨K,hK⟩ := hbound ω
    have hK0 : 0≤K := (abs_nonneg _).trans (hK 0 0)
    have he := ambient_tested_discrepancy_read ω (hWc ω) (hs ω) hQH hheight hb hL hbL hbJ ξ ξ' hread hpush
      (fun u => hgm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))) hK0 hK
    exact (ambient_predSum_congr_ae_time ω he n).symm
  have hEq := ambient_tested_exhaustion hX hσ hgm hgs
    (fun p u hu => ambient_discrepancy_cut hT hs p.1 p.2 u hu) hbound hL hb hbL hm hmm hdm' hdm
    (ae_of_all _ hVi) hJ hpoint
  filter_upwards [hEq] with ω hω
  change (∫ z,m z*b z ∂Q)+I₀ ω-(∫ z,drift (ω,z)*b z ∂Q)=∫ z,d (ω,z)*b z ∂Q at hω
  have hDrift : (∫ z,drift (ω,z)*b z ∂Q)=∫ z,ambientPointDrift W C σ (ω,z)*b z ∂Q := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change drift (ω,z)*b z=ambientPointDrift W C σ (ω,z)*b z
      by_cases hzJ : z∈J
      · rw [show drift (ω,z)=ambientPointDrift W C σ (ω,z) from indicator_of_mem hzJ _]
      · rw [hbJ z hzJ,mul_zero,mul_zero]
  rw [hDrift] at hω
  have hd := ambient_actual_tested_drift_read (W:=W) (C:=C) (σ:=σ) ω (hWc ω) hQH hheight (hCc ω) hKc (hCK ω) hb hL hbL ξ hread
  change against m ξ+I₀ ω-_=against (fun z => d (ω,z)) ξ
  rw [hread m,hread (fun z => d (ω,z))]
  unfold stopE
  rw [hd]
  unfold ambientPointDrift at hω
  simpa only [mul_comm (b _) _] using hω

end IGBlueprint.Lib.N4_1
