import IGBlueprint.Lib.N72_3FinNulEst

/-!
# Node 72.3, `NullStep`: the estimate for one pair of curves, second part

`nu_est`: the mean of the derivative of the flow on the event `Stay`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

/-- The state keeps away from the ends by `ε` up to the time `T`, and by `η` at the time `T`. -/
def Stay (ε η x M : ℝ) (w w' : ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, nuU ε x M w w' t ∉ nuC ε) ∧ η ≤ Ys ε x w T ∧ η ≤ Ys ε M w' T ∧ Ys ε x w T + Ys ε M w' T ≤ 2 * π - η

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The noise of the first curve. -/
def wm (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (r : ℝ) : ℝ := -Real.sqrt κ * B r.toNNReal ω

/-- The noise of the second curve. -/
def wp (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (r : ℝ) : ℝ := Real.sqrt κ * B r.toNNReal ω

/-- **The mean of the derivative of the flow.** -/
theorem nu_est (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {κ ε η x M : ℝ}
    (hκ : 4 < κ) (hε : 0 < ε) (hεπ : ε < π) (hη : 0 < η) (hηπ : η ≤ π) (T : ℝ≥0) :
    ∫⁻ ω, {ω | Stay ε η x M (wm κ B ω) (wp κ B ω) T}.indicator (fun ω => ENNReal.ofReal (Real.exp (Dl ε x (wm κ B ω) T))) ω ∂P ≤
      ENNReal.ofReal (nuF κ (x, M, 0) / nuc κ η) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set U : ℝ≥0 → Ω → ℝ × ℝ × ℝ := fun t ω => nuU ε x M (wm κ B ω) (wp κ B ω) t with hU_def
  have hU : ∀ ω (t : ℝ≥0), U t ω = (x, M, 0) + (∫ r in (0 : ℝ)..t, nuB ε (U r.toNNReal ω)) + B t ω • nuE κ := fun ω t =>
    nuU_eq hε hεπ x M (hBc ω) t
  obtain ⟨L, hb⟩ := lip_nuB hε hεπ
  obtain ⟨Mb, hbM⟩ := bdd_nuB hε hεπ
  have hU0 : ∀ ω, U 0 ω = (x, M, 0) := fun ω => by rw [hU ω 0]; simp [hB0 ω]
  have hc0 : 0 < nuc κ η := Real.exp_pos _
  by_cases hin : ((x, M, 0) : ℝ × ℝ × ℝ) ∈ nuC ε
  · have h0 : ∀ ω, {ω | Stay ε η x M (wm κ B ω) (wp κ B ω) T}.indicator (fun ω => ENNReal.ofReal (Real.exp (Dl ε x (wm κ B ω) T))) ω = 0 := fun ω =>
      indicator_of_notMem (fun h => h.1 0 ⟨le_rfl, T.coe_nonneg⟩ (by
        have := hU0 ω
        simp only [hU_def, NNReal.coe_zero] at this
        rw [this]; exact hin)) _
    simp only [h0, lintegral_zero]; exact zero_le
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  set 𝓕 := NonSwallow.bmFilt hBm
  have hUad : Adapted 𝓕 U := Dynkin.measurable_of_integralEq 𝓕 (NonSwallow.bmFilt_adapted hBm) hBc hb hbM hU hUc
  have hK := closed_nuK ε
  have hCl := closed_nuC ε
  have hKO := nuK_sub hε
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ nuC ε) → U t ω ∈ nuK ε := by
    intro ω t _ ht
    have key : ∀ s, U s ω ∉ nuC ε → U s ω ∈ nuK ε := fun s hs => by
      simp only [nuC, mem_ofPred_eq, not_or, not_le] at hs
      exact ⟨hs.1.le, hs.2.1.le, hs.2.2.le, Dl_nonpos _ _ s.coe_nonneg⟩
    rcases eq_or_ne t 0 with h0 | hne
    · rw [h0]; exact key 0 (by rw [hU0]; exact hin)
    have hcl := closure_minimal (fun s (hs : s ∈ Iio t) => key s (ht s hs)) (hK.preimage (hUc ω))
    have hne' : (Iio t).Nonempty := ⟨0, show (0 : ℝ≥0) < t from pos_iff_ne_zero.2 hne⟩
    exact hcl (by rw [closure_Iio' hne']; exact mem_Iic.2 le_rfl)
  have hFM : ∀ v ∈ nuK ε, |nuF κ v| ≤ 1 := fun v hv => by
    rw [abs_of_pos (show 0 < nuF κ v from Real.exp_pos _)]; exact nuF_le_one hκ (hKO hv) hv.2.2.2
  have hsup := integral_localDynkin_stopped_le hB hBc 𝓕 (NonSwallow.bmFilt_adapted hBm) (NonSwallow.bmFilt_le_past hBm) hb hbM hU isOpen_nuO hCl hK hKO
    (contDiffOn_nuF κ) (fun v hv _ => gen_nuF_le hκ (hKO hv) ⟨hv.1, by linarith [hv.2.1, hv.2.2.1]⟩ ⟨hv.2.1, by linarith [hv.1, hv.2.2.1]⟩) T hUK hFM
  set τ := hittingBtwn U (nuC ε) 0 T with hτ_def
  have hτT : ∀ ω, τ ω ≤ T := fun ω => hittingBtwn_le ω
  have hfK : ∀ ω, U (min T (τ ω)) ω ∈ nuK ε := fun ω => by
    rw [min_eq_right (hτT ω)]
    exact hUK ω _ (hτT ω) fun q hq => notMem_of_lt_hittingBtwn hq (zero_le)
  have hτst : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) := ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUad hUc hCl T
  have hprog : IsStronglyProgressive 𝓕 U := (hUad.stronglyAdapted).isStronglyProgressive_of_continuous hUc
  have hgm : StronglyMeasurable fun ω => U (min T (τ ω)) ω := by
    have h := hprog.stronglyMeasurable_stoppedProcess hτst T
    have heq : stoppedProcess U (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) T = fun ω => U (min T (τ ω)) ω := by
      funext ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rw [heq] at h
    exact h
  classical
  have hF'm : Measurable (nuO.piecewise (nuF κ) 0) :=
    ContinuousOn.measurable_piecewise (contDiffOn_nuF κ).continuousOn continuousOn_const isOpen_nuO.measurableSet
  have hfeq : (fun ω => nuF κ (U (min T (τ ω)) ω)) = fun ω => nuO.piecewise (nuF κ) 0 (U (min T (τ ω)) ω) := by
    funext ω; rw [piecewise_eq_of_mem _ _ _ (hKO (hfK ω))]
  have hfsm : StronglyMeasurable fun ω => nuF κ (U (min T (τ ω)) ω) := by
    rw [hfeq]; exact (hF'm.comp hgm.measurable).stronglyMeasurable
  have hfi : Integrable (fun ω => nuF κ (U (min T (τ ω)) ω)) P := ItoLite.integrable_of_bound_abs hfsm fun ω => hFM _ (hfK ω)
  have hfi' : Integrable (fun ω => nuF κ (U (min T (τ ω)) ω) / nuc κ η) P := hfi.div_const _
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal (nuF κ (U (min T (τ ω)) ω) / nuc κ η)) fun ω => ?_).trans ?_
  · by_cases h : ω ∈ {ω | Stay ε η x M (wm κ B ω) (wp κ B ω) T}
    · rw [indicator_of_mem h]
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc0).2 ?_)
      have hτe : τ ω = T := by
        refine le_antisymm (hτT ω) (not_lt.1 fun hlt => ?_)
        have hex : ∃ j ∈ Icc 0 T, U j ω ∈ nuC ε := by
          by_contra hno
          push Not at hno
          have : τ ω = T := by
            rw [hτ_def, hittingBtwn_def]
            exact ite_eq_right (by push Not; exact hno)
          exact hlt.ne this
        have := hittingBtwn_mem_bp hCl (hUc ω) hex
        exact h.1 (τ ω) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hτT ω)⟩ this
      rw [min_eq_right (hτT ω), hτe, mul_comm]
      exact nuF_low hκ hη hηπ (v := U T ω) h.2.1 h.2.2.1 h.2.2.2
    · rw [indicator_of_notMem h]; exact zero_le
  · rw [← ofReal_integral_eq_lintegral_ofReal hfi' (ae_of_all _ fun ω => div_nonneg (Real.exp_pos _).le hc0.le), integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsup hc0.le)

end IGBlueprint.Lib.N72_3Fin
