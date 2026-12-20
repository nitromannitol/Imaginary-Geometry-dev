import IGBlueprint.Lib.MathlibAll

/-! A bounded patching argument for martingales. Each step has the right conditional
mean but may stop too early. Keep its value whenever it misses the desired endpoint.
Uniform continuity will make all steps exact eventually on each good path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem patch_grid (ha : StronglyAdapted 𝓕 M) (r : ℕ → ℝ≥0) (hr : Monotone r)
    (N : ℕ) (Z : ℕ → Ω → ℝ) (C : ℝ) (hb : ∀ᵐ ω ∂P, ‖M (r 0) ω‖ ≤ C)
    (hz : ∀ i, i < N → Measurable[𝓕 (r (i+1))] (Z i) ∧
      (∀ᵐ ω ∂P, ‖Z i ω‖ ≤ C) ∧ ∀ A, MeasurableSet[𝓕 (r i)] A →
      ∫ ω in A, Z i ω ∂P = ∫ ω in A, M (r i) ω ∂P)
    (A : Set Ω) (hA : MeasurableSet[𝓕 (r 0)] A) :
    ∃ V : Ω → ℝ, Measurable[𝓕 (r N)] V ∧ (∀ᵐ ω ∂P, ‖V ω‖ ≤ C) ∧
      (∫ ω in A, V ω ∂P) = (∫ ω in A, M (r 0) ω ∂P) ∧
      ∀ ω, (∀ i, i < N → Z i ω = M (r (i+1)) ω) → V ω = M (r N) ω := by
  classical
  induction N with
  | zero => exact ⟨_,(ha _).measurable,hb,rfl,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨V,hv,hb',he,hv'⟩ := ih (fun j hj => hz j (by omega))
    obtain ⟨hm,hn,hi⟩ := hz i (by omega)
    let D := {ω | V ω = M (r i) ω}
    have hD : MeasurableSet[𝓕 (r i)] D := measurableSet_eq_fun hv (ha _).measurable
    have hD' : MeasurableSet D := 𝓕.le _ _ hD
    have hA' := 𝓕.mono (hr (Nat.zero_le i)) _ hA
    have hvi : Integrable V P := Integrable.of_bound
      (hv.mono (𝓕.le _) le_rfl).aestronglyMeasurable C hb'
    have hzi : Integrable (Z i) P := Integrable.of_bound
      (hm.mono (𝓕.le _) le_rfl).aestronglyMeasurable C hn
    have hle := 𝓕.mono (hr (Nat.le_succ i))
    refine ⟨D.piecewise (Z i) V,hm.piecewise (hle _ hD) (hv.mono hle le_rfl),?_,?_,?_⟩
    · filter_upwards [hb',hn] with ω h h'
      unfold Set.piecewise
      split <;> assumption
    · rw [integral_piecewise hD' hzi.restrict.integrableOn hvi.restrict.integrableOn,← he]
      refine Eq.trans ?_ (integral_add_compl hD' hvi.restrict)
      congr 1
      rw [Measure.restrict_restrict hD',hi _ (hD.inter hA')]
      refine setIntegral_congr_ae (hD'.inter (𝓕.le _ _ hA)) ?_
      exact Eventually.of_forall fun ω h => (show V ω = M (r i) ω from h.1).symm
    · intro ω h
      have hw := hv' ω fun j hj => h j (by omega)
      rw [piecewise_eq_of_mem D _ _ (show ω ∈ D from hw)]
      exact h i (by omega)

theorem martingale_of_fine_steps (ha : StronglyAdapted 𝓕 M)
    (C : ℝ) (hb : ∀ t, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ C)
    (hstep : ∀ s t, s ≤ t → ∃ (r : ℕ → ℕ → ℝ≥0) (Z : ℕ → ℕ → Ω → ℝ),
      (∀ n, Monotone (r n)) ∧ (∀ n, r n 0 = s) ∧ (∀ n, r n (n+1) = t) ∧
      (∀ n i, i < n+1 → Measurable[𝓕 (r n (i+1))] (Z n i) ∧
        (∀ᵐ ω ∂P, ‖Z n i ω‖ ≤ C) ∧ ∀ A, MeasurableSet[𝓕 (r n i)] A →
        ∫ ω in A, Z n i ω ∂P = ∫ ω in A, M (r n i) ω ∂P) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i, i < n+1 → Z n i ω = M (r n (i+1)) ω) :
    Martingale M 𝓕 P := by
  have hi (t) : Integrable (M t) P := Integrable.of_bound
    ((ha t).mono (𝓕.le t)).aestronglyMeasurable C (hb t)
  refine ⟨ha,fun s t hst => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
    (𝓕.le s) (hi t) (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_)
      (ha s).aestronglyMeasurable)⟩
  obtain ⟨r,Z,hr,hs,ht,hz,hex⟩ := hstep s t hst
  choose V hv hbound he hv' using fun n => patch_grid ha (r n) (hr n) (n+1)
    (Z n) C (hb _) (hz n) A (by rw [hs]; exact hA)
  have hlim : Tendsto (fun n => ∫ ω in A, V n ω ∂P) atTop
      (𝓝 (∫ ω in A, M t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((hv n).mono (𝓕.le _) le_rfl).aestronglyMeasurable.restrict)
      (integrable_const _) (fun n => ae_restrict_of_ae (hbound n)) (ae_restrict_of_ae ?_)
    filter_upwards [hex] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    exact (show V n ω = M t ω by rw [hv' n ω hn,ht]).symm
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  exact Eventually.of_forall fun n => by dsimp only; rw [he n,hs]

end IGBlueprint.Lib.N1_1.GapCutoff
