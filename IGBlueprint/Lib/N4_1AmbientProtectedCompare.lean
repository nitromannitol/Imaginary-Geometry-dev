import IGBlueprint.Lib.N4_1AmbientCorrectedPredSum
import IGBlueprint.Lib.N4_1AmbientBrownianStop
import IGBlueprint.Lib.N4_1AmbientClockPairing

/-! Compare the two protected point means using the genuine tilted old
innovation, the transported image integral and the finite drift read. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {β M C Y : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0}

set_option maxHeartbeats 500000 in
theorem ambient_protected_compare
    (hQP : Q ≪ P) (hβ : IsFilteredBrownianReal F β P) (hM : IsFilteredBrownianReal F M Q)
    (hβc : ∀ ω, Continuous (β · ω)) (hMc : ∀ ω, Continuous (M · ω))
    (hρ : IsStoppingTime F (fun ω => (ρ ω:ℝ≥0∞)))
    (hMβ : ∀ ω t, t≤ρ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCc : ∀ ω, Continuous (C · ω)) {Kc : ℝ} (hKc : 0≤Kc)
    (hCK : ∀ ω t, t≤ρ ω → |C t ω|≤Kc)
    {p q b : Ω → ℝ → ℝ} {Kp Kq : ℝ}
    (hp : IsIntegrand F p Kp) (hq : IsIntegrand F q Kq)
    {m₁ m₂ : ℝ} {mOld mNew J : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (fun ω => (ρ ω:ℝ≥0∞))) p) atTop
      (fun ω => m₁-mOld ω))
    (hNew : TendstoInMeasure Q (predSum Y b) atTop (fun ω => m₂-mNew ω))
    (hClock : TendstoInMeasure Q (predSum (stoppedProcess M (fun ω => (ρ ω:ℝ≥0∞))) q) atTop J)
    (hImage : TendstoInMeasure Q (predSum Y b) atTop J) :
    TendstoInMeasure Q (predSum (stoppedProcess M (fun ω => (ρ ω:ℝ≥0∞))) (fun ω u => p ω u-q ω u))
      atTop (fun ω => mNew ω-mOld ω-(m₂-m₁)+
        ∫ u in below (fun ω => (ρ ω:ℝ≥0∞)) ω∩Ioi 0,p ω u*C u.toNNReal ω) := by
  let τ (ω : Ω) : ℝ≥0∞ := ρ ω
  let X := stoppedProcess M τ
  let B := stoppedProcess β τ
  let D := driftT (fun ω u => -C u.toNNReal ω) τ
  let V (ω : Ω) := ∫ u in below τ ω∩Ioi 0,p ω u*(-C u.toNNReal ω)
  have hX := ambient_continuous_brownian_sqMart hM hMc hρ
  have hB := ambient_continuous_brownian_sqMart hβ hβc hρ
  have he (t : ℝ≥0) (ω : Ω) : B t ω=X t ω+D t ω := by
    change β (min t (ρ ω)) ω=M (min t (ρ ω)) ω+driftT (fun ω u => -C u.toNNReal ω) τ t ω
    rw [ambient_driftT_finite,intervalIntegral.integral_neg,hMβ ω _ (min_le_right _ _)]
    ring
  have hOld' : TendstoInMeasure P (predSum (fun t ω => X t ω+D t ω) p) atTop (fun ω => m₁-mOld ω) := by
    rw [←show B=fun t ω => X t ω+D t ω from funext fun t => funext (he t)]
    exact hOld
  have hBm (n : ℕ) := (hB.memLp_elemSum (hp.adapted n) (hp.abs_coef_le n)).aestronglyMeasurable
  have hXm (n : ℕ) := (hX.memLp_elemSum (hp.adapted n) (hp.abs_coef_le n)).aestronglyMeasurable
  have hDm (n : ℕ) : AEStronglyMeasurable (predSum D p n) Q := by
    have h := ((hBm n).mono_ac hQP).sub (hXm n)
    convert h using 1
    funext ω
    change predSum D p n ω=predSum B p n ω-predSum X p n ω
    rw [show B=fun t ω => X t ω+D t ω from funext fun t => funext (he t),ambient_predSum_driver_add]
    ring
  have hDlim : TendstoInMeasure Q (predSum D p) atTop V := by
    apply tendstoInMeasure_of_tendsto_ae hDm
    exact ae_of_all _ fun ω => by
      have hc : Continuous (fun u : ℝ => -C u.toNNReal ω) :=
        ((hCc ω).comp continuous_real_toNNReal).neg
      have hci (r : ℝ) : IntegrableOn (fun u : ℝ => -C u.toNNReal ω) (Ioc 0 r) :=
        (hc.intervalIntegrable 0 r).1
      have hset : below τ ω∩Ioi 0=Ioo 0 (ρ ω:ℝ) := by
        ext u
        simp only [τ,below,mem_inter_iff,mem_Ioo,mem_Ioi,mem_setOf_eq]
        constructor
        · intro hu
          exact ⟨hu.2,(ENNReal.ofReal_lt_iff_lt_toReal hu.2.le ENNReal.coe_ne_top).1 hu.1⟩
        · intro hu
          exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hu.1.le ENNReal.coe_ne_top).2 hu.2,hu.1⟩
      have hc₂ : MemLp (fun u : ℝ => -C u.toNNReal ω) 2 (volume.restrict (below τ ω∩Ioi 0)) := by
        rw [hset]
        letI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) (ρ ω:ℝ))) :=
          isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
        apply MemLp.of_bound hc.aestronglyMeasurable Kc
        filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) (ρ ω:ℝ)))] with u hu
        rw [Real.norm_eq_abs,abs_neg]
        exact hCK ω _ (Real.toNNReal_le_iff_le_coe.2 hu.2.le)
      exact ambient_drift_read_limit p (fun ω u => -C u.toNNReal ω) τ ω (hp.memLp ω) hci hc₂
  have hm (n : ℕ) : AEStronglyMeasurable (predSum (fun t ω => X t ω+D t ω) p n) P := by
    rw [←show B=fun t ω => X t ω+D t ω from funext fun t => funext (he t)]
    exact hBm n
  have h := ambient_corrected_predSum_of_tilt hQP hp.memLp hq.memLp hOld' hNew hClock hImage hDlim hm hDm
    (fun n => (hX.memLp_elemSum (hq.adapted n) (hq.abs_coef_le n)).aestronglyMeasurable)
    hρ.measurable' hX hp hq
  refine h.congr_right (ae_of_all _ fun ω => ?_)
  change mNew ω-mOld ω-(m₂-m₁)-V ω = _
  simp only [V,mul_neg,integral_neg,sub_neg_eq_add]
  rfl

end IGBlueprint.Lib.N4_1
