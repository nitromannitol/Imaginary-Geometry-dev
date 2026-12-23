import IGBlueprint.Lib.N39_2FinAklGen
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import QuantumZipper.Proofs.Thm11.NonSwallowing

/-!
# The one-point estimate for the tamed equation

For the solution of the tamed equation of `ExtAlbertsKozdronLawlerGen` the probability that `L` falls below `log ε`
before the mark reaches the circle or comes near the pole is at most `C ε^{3/4}`, with `C` independent of the taming
(`tamed_bound`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N39_2Fin

open QuantumZipper QuantumZipper.FrozenMart
open IGBlueprint.Lib.ExtAlbertsKozdronLawler

/-- The set at which the tamed path is stopped. -/
def Cl (δ ε : ℝ) : Set St := {x | Dt x ≤ δ} ∪ ({x | x.2.1 ≤ 0} ∪ {x | x.2.2.1 ≤ Real.log ε})

/-- The region visited before. -/
def Kr (δ ε : ℝ) : Set St :=
  {x | δ ≤ Dt x} ∩ ({x | 0 ≤ x.2.1} ∩ ({x | x.2.1 ≤ 1} ∩ ({x | Real.log ε ≤ x.2.2.1} ∩ {x | x.2.2.1 ≤ 0})))

theorem isClosed_Cl (δ ε : ℝ) : IsClosed (Cl δ ε) :=
  (isClosed_le contDiff_Dt.continuous continuous_const).union
    ((isClosed_le (by fun_prop) continuous_const).union (isClosed_le (by fun_prop) continuous_const))

theorem isClosed_Kr (δ ε : ℝ) : IsClosed (Kr δ ε) :=
  (isClosed_le continuous_const contDiff_Dt.continuous).inter
    ((isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const))))

theorem drift_L_nonpos (δ : ℝ) (x : St) : (drift δ x).2.2.1 ≤ 0 := by
  simp only [drift]
  nlinarith [mul_self_nonneg (Real.sinh (2 * kl x.2.1) * (Dd δ x)⁻¹)]

theorem drift_Y_nonpos {δ : ℝ} (hδ : 0 < δ) {x : St} (h : 0 ≤ x.2.1) : (drift δ x).2.1 ≤ 0 := by
  simp only [drift]
  have h1 : 0 ≤ kl x.2.1 := le_max_of_le_right (le_min zero_le_one h)
  have h2 : 0 ≤ Real.sinh (2 * kl x.2.1) := Real.sinh_nonneg_iff.2 (by linarith)
  have h3 : 0 ≤ (Dd δ x)⁻¹ := inv_nonneg.2 (hδ.le.trans (le_max_left _ _))
  nlinarith [mul_nonneg h2 h3]

/-- A projection of the integral equation without noise. -/
theorem proj_eq {δ : ℝ} (hδ : 0 < δ) {u : St} {V : ℝ≥0 → St} {β : ℝ≥0 → ℝ} (hVc : Continuous V)
    (hV : ∀ t : ℝ≥0, V t = u + (∫ r in (0 : ℝ)..t, drift δ (V r.toNNReal)) + β t • noise)
    (p : St →L[ℝ] ℝ) (hp : p noise = 0) (t : ℝ≥0) :
    p (V t) = p u + ∫ r in (0 : ℝ)..t, p (drift δ (V r.toNNReal)) := by
  obtain ⟨⟨K, hK⟩, -⟩ := drift_admissible hδ
  have hc : Continuous fun r : ℝ => drift δ (V r.toNNReal) :=
    hK.continuous.comp (hVc.comp continuous_real_toNNReal)
  rw [hV t, map_add, map_add, map_smul, hp, smul_zero, add_zero]
  congr 1
  exact (p.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm

/-- **The path stays in the region until it is stopped.** -/
theorem stays {δ ε : ℝ} (hδ : 0 < δ) {u : St} (hu : u ∈ Kr δ ε) {V : ℝ≥0 → St} {β : ℝ≥0 → ℝ} (hβ : β 0 = 0)
    (hVc : Continuous V)
    (hV : ∀ t : ℝ≥0, V t = u + (∫ r in (0 : ℝ)..t, drift δ (V r.toNNReal)) + β t • noise)
    {t : ℝ≥0} (ht : ∀ s < t, V s ∉ Cl δ ε) : V t ∈ Kr δ ε := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have : V 0 = u := by rw [hV 0, hβ]; simp
    rwa [this]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  have hpos : 0 < t := pos_iff_ne_zero.2 ht0
  have hcl : ∀ {A : Set St}, IsClosed A → (∀ s < t, V s ∈ A) → V t ∈ A := by
    intro A hA h
    have h6 : Iic t ⊆ V ⁻¹' A := by
      rw [← closure_Iio' (a := t) ⟨0, hpos⟩]
      exact closure_minimal h (hA.preimage hVc)
    exact h6 self_mem_Iic
  have hout : ∀ s < t, δ < Dt (V s) ∧ 0 < (V s).2.1 ∧ Real.log ε < (V s).2.2.1 := by
    intro s hs
    have := ht s hs
    simp only [Cl, mem_union, mem_ofPred_eq, not_or, not_le] at this
    exact this
  have hint : ∀ {f : ℝ → ℝ}, (∀ s : ℝ, 0 ≤ s → s < t → f s ≤ 0) → ∫ r in (0 : ℝ)..t, f r ≤ 0 := by
    intro f hf
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun s hs => hf s hs.1.le hs.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcl (isClosed_le continuous_const contDiff_Dt.continuous) fun s hs => (hout s hs).1.le
  · exact hcl (isClosed_le continuous_const (by fun_prop)) fun s hs => (hout s hs).2.1.le
  · have h7 := proj_eq hδ hVc hV ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
      (by simp [noise]) t
    have h8 := hint (f := fun r => (drift δ (V r.toNNReal)).2.1) fun s hs0 hs =>
      drift_Y_nonpos hδ (hout s.toNNReal ((Real.toNNReal_lt_iff_lt_coe hs0).2 hs)).2.1.le
    simp only [mem_ofPred_eq] at h3 ⊢
    exact h7.le.trans (by simpa using add_le_add h3 h8)
  · exact hcl (isClosed_le continuous_const (by fun_prop)) fun s hs => (hout s hs).2.2.le
  · have h7 := proj_eq hδ hVc hV (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) (by simp [noise]) t
    have h8 := hint (f := fun r => (drift δ (V r.toNNReal)).2.2.1) fun s _ _ => drift_L_nonpos _ _
    simp only [mem_ofPred_eq] at h5 ⊢
    exact h7.le.trans (by simpa using add_le_add h5 h8)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The estimate for the tamed equation.** -/
theorem tamed_bound (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) {u : St} (h0 : 0 < u.2.1)
    (h1 : u.2.1 ≤ 1) (hL : u.2.2.1 = 0) (hD : δ ≤ Dt u) {U : ℝ≥0 → Ω → St}
    (hU : ∀ ω (t : ℝ≥0), U t ω = u + (∫ r in (0 : ℝ)..t, drift δ (U r.toNNReal ω)) + B t ω • noise) (T : ℝ≥0) :
    MeasurableSet {ω | (U (hittingBtwn U (Cl δ ε) 0 T ω) ω).2.2.1 ≤ Real.log ε} ∧
    P {ω | (U (hittingBtwn U (Cl δ ε) 0 T ω) ω).2.2.1 ≤ Real.log ε} ≤ ENNReal.ofReal (cAkl * ε ^ (3 / 4 : ℝ)) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible hδ
  set 𝓕 := NonSwallow.bmFilt hBm
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hK.continuous hM hU
  have hUm : ∀ t, Measurable[𝓕 t] (U t) :=
    Dynkin.measurable_of_integralEq 𝓕 (NonSwallow.bmFilt_adapted hBm) hBc hK hM hU hUc
  set τ : Ω → ℝ≥0 := fun ω => hittingBtwn U (Cl δ ε) 0 T ω with hτ
  have hst : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) :=
    ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUm hUc (isClosed_Cl δ ε) T
  have hτT : ∀ ω, τ ω ≤ T := fun ω => hittingBtwn_le ω
  have hτm : Measurable τ := measurable_of_Iic fun s => by
    have h := 𝓕.le s _ (hst s)
    simp only [WithTop.coe_le_coe] at h
    exact h
  have hUτ : Measurable fun ω => U (τ ω) ω := by
    have h2 : Measurable (Function.uncurry U) :=
      measurable_uncurry_of_continuous_of_measurable hUc fun t => (hUm t).mono (𝓕.le t) le_rfl
    exact h2.comp (hτm.prodMk measurable_id)
  have huK : u ∈ Kr δ ε := ⟨hD, h0.le, h1, by
    show Real.log ε ≤ u.2.2.1
    rw [hL]; exact Real.log_nonpos hε.le hε1, hL.le⟩
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Cl δ ε) → U t ω ∈ Kr δ ε := fun ω t _ ht =>
    stays hδ huK (hB0 ω) (hUc ω) (hU ω) ht
  have hτK : ∀ ω, U (τ ω) ω ∈ Kr δ ε := fun ω =>
    hUK ω _ (hτT ω) fun s hs => notMem_of_lt_hittingBtwn hs zero_le
  have hoff : ∀ x ∈ Kr δ ε, 0 < Dt x := fun x hx => hδ.trans_le hx.1
  have hdyn := RS.integral_localDynkin_stopped_le hB hBc 𝓕 (NonSwallow.bmFilt_adapted hBm)
    (NonSwallow.bmFilt_le_past hBm) hK hM hU isOpen_Off (isClosed_Cl δ ε) (isClosed_Kr δ ε) hoff
    (contDiffOn_lyap ε) (fun x hx _ => lyap_gen hδ hε hx.2.1 hx.2.2.1 hx.1) T hUK
    (fun x hx => lyap_bdd hε (hoff x hx) hx.2.1 hx.2.2.1 hx.2.2.2.1)
  have hmin : ∀ ω, min T (τ ω) = τ ω := fun ω => min_eq_right (hτT ω)
  have hdyn' : ∫ ω, lyap ε (U (τ ω) ω) ∂P ≤ lyap ε u := by
    simpa only [← hτ, hmin] using hdyn
  have hmeas : MeasurableSet {ω | (U (τ ω) ω).2.2.1 ≤ Real.log ε} :=
    measurableSet_le hUτ.snd.snd.fst measurable_const
  refine ⟨hmeas, ?_⟩
  have hint : Integrable (fun ω => lyap ε (U (τ ω) ω)) P :=
    Integrable.of_bound ((measurable_lyap ε).comp hUτ).aestronglyMeasurable cAkl (.of_forall fun ω => by
      have hx := hτK ω
      exact lyap_bdd hε (hoff _ hx) hx.2.1 hx.2.2.1 hx.2.2.2.1)
  have hnn : ∀ ω, 0 ≤ lyap ε (U (τ ω) ω) := fun ω => lyap_nonneg hε (hoff _ (hτK ω)) (hτK ω).2.1 (hτK ω).2.2.2.1
  have h5 : P.real {ω | (U (τ ω) ω).2.2.1 ≤ Real.log ε} ≤ ∫ ω, lyap ε (U (τ ω) ω) ∂P := by
    rw [← integral_indicator_one hmeas]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) hint fun ω => ?_
    by_cases hω : ω ∈ {ω | (U (τ ω) ω).2.2.1 ≤ Real.log ε}
    · rw [indicator_of_mem hω]
      exact one_le_lyap hε (hoff _ (hτK ω)) (hτK ω).2.1 (le_antisymm hω (hτK ω).2.2.2.1)
    · rw [indicator_of_notMem hω]
      exact hnn ω
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h5.trans (hdyn'.trans (lyap_start hε hε1 (hδ.trans_le hD) h0.le h1 hL)))

end IGBlueprint.Lib.N39_2Fin
