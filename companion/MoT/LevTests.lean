import QuantumZipper.Proofs.Probability.BrownianPathMeas
import MoT.LevRegenDef

/-!
# Tests of the words of: the hypotheses can be satisfied.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem bmCov_nn (s t : ℝ≥0) : bmCov s t = ((min s t : ℝ≥0) : ℝ) := by
  show (|(s : ℝ)| + |(t : ℝ)| - |(t : ℝ) - s|) / 2 = _
  rw [abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, NNReal.coe_min]
  rcases le_total (s : ℝ) t with h | h
  · rw [abs_of_nonneg (by linarith), min_eq_left h]; ring
  · rw [abs_of_nonpos (by linarith), min_eq_right h]; ring

/-- Two independent Brownian motions give planar Brownian motion with every variance and correlation. -/
theorem isPlanarBM_of_indep {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsBrownianReal B₁ P)
    (h₂ : IsBrownianReal B₂ P) (hi : IndepFun (path B₁) (path B₂) P) (σ : ℝ) {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    IsPlanarBM σ ρ (fun t ω => (σ * B₁ t ω, σ * (ρ * B₁ t ω + √(1 - ρ ^ 2) * B₂ t ω))) P := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have := h₁.isGaussianProcess.isProbabilityMeasure
  have L₁ : ∀ t, MemLp (B₁ t) 2 P := fun t => (h₁.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have L₂ : ∀ t, MemLp (B₂ t) 2 P := fun t => (h₂.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have c0 : ∀ s t, cov[B₁ s, B₂ t; P] = 0 := fun s t =>
    (hi.comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero (L₁ s) (L₂ t)
  have c0' : ∀ s t, cov[B₂ s, B₁ t; P] = 0 := fun s t => by rw [covariance_comm]; exact c0 t s
  have e1 : ∀ t, (fun ω => σ * B₁ t ω) = σ • B₁ t := fun t => rfl
  have e2 : ∀ t, (fun ω => σ * (ρ * B₁ t ω + √(1 - ρ ^ 2) * B₂ t ω)) = σ • (ρ • B₁ t + √(1 - ρ ^ 2) • B₂ t) := fun t => rfl
  have c1 := h₁.toIsPreBrownianReal.covariance_eval
  have c2 := h₂.toIsPreBrownianReal.covariance_eval
  refine ⟨⟨fun I => ?_⟩, fun t => ?_, fun t => ?_, fun s t => ?_, fun s t => ?_, fun s t => ?_, ?_⟩
  · have h := IndepFun.hasGaussianLaw (h₁.isGaussianProcess.hasGaussianLaw I) (h₂.isGaussianProcess.hasGaussianLaw I)
      (hi.comp (φ := fun f : ℝ≥0 → ℝ => I.restrict f) (ψ := fun f : ℝ≥0 → ℝ => I.restrict f)
        (Finset.measurable_restrict I) (Finset.measurable_restrict I))
    let L : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ × ℝ) := ContinuousLinearMap.pi fun i =>
      (σ • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (σ • (ρ • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _) +
          √(1 - ρ ^ 2) • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))
    exact h.map_fun L
  · simp only [integral_const_mul, h₁.toIsPreBrownianReal.integral_eval, mul_zero]
  · simp only [integral_const_mul]
    rw [integral_add ((L₁ t).integrable one_le_two |>.const_mul _) ((L₂ t).integrable one_le_two |>.const_mul _)]
    simp [integral_const_mul, h₁.toIsPreBrownianReal.integral_eval, h₂.toIsPreBrownianReal.integral_eval]
  · simp only [e1, covariance_smul_left, covariance_smul_right, c1, bmCov_nn]; ring
  · have A : ∀ u, MemLp (ρ • B₁ u) 2 P := fun u => (L₁ u).const_smul _
    have B : ∀ u, MemLp (√(1 - ρ ^ 2) • B₂ u) 2 P := fun u => (L₂ u).const_smul _
    simp only [e2, covariance_smul_left, covariance_smul_right, covariance_add_left (A s) (B s) ((A t).add (B t)),
      covariance_add_right (A s) (A t) (B t), covariance_add_right (B s) (A t) (B t), c1, c2, c0, c0', bmCov_nn]
    linear_combination σ ^ 2 * ((min s t : ℝ≥0) : ℝ) * hs
  · have A : ∀ u, MemLp (ρ • B₁ u) 2 P := fun u => (L₁ u).const_smul _
    have B : ∀ u, MemLp (√(1 - ρ ^ 2) • B₂ u) 2 P := fun u => (L₂ u).const_smul _
    simp only [e1, e2, covariance_smul_left, covariance_smul_right, covariance_add_right (L₁ s) (A t) (B t), c1, c0, bmCov_nn]
    ring
  · filter_upwards [h₁.cont, h₂.cont] with ω a b
    unfold path
    fun_prop

/-- Planar Brownian motion with every variance and correlation exists. -/
theorem exists_isPlanarBM (σ : ℝ) {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (Z : ℝ≥0 → Ω' → ℝ × ℝ), IsProbabilityMeasure P ∧ IsPlanarBM σ ρ Z P := by
  obtain ⟨Ω', _, P, B, _, hB⟩ := QuantumZipper.brownianMotionExists
  have hm : AEMeasurable (path B) P := QuantumZipper.IsBrownianReal.aemeasurable_pathOf hB
  have h₁ : IsBrownianReal (fun t (ω : Ω' × Ω') => B t ω.1) (P.prod P) :=
    { hasLaw := fun I => (hB.hasLaw I).comp measurePreserving_fst.hasLaw
      cont := measurePreserving_fst.quasiMeasurePreserving.ae hB.cont }
  have h₂ : IsBrownianReal (fun t (ω : Ω' × Ω') => B t ω.2) (P.prod P) :=
    { hasLaw := fun I => (hB.hasLaw I).comp measurePreserving_snd.hasLaw
      cont := measurePreserving_snd.quasiMeasurePreserving.ae hB.cont }
  exact ⟨Ω' × Ω', _, P.prod P, _, inferInstance, isPlanarBM_of_indep h₁ h₂ (indepFun_prod₀ hm hm) σ hρ⟩

/-- The augmented natural filtration of a process: the measurable events which agree up to a null set with an event of
`σ(X_s : s ≤ t)`. -/
def augFilt {E : Type*} [MeasurableSpace E] (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' := fun A => MeasurableSet A ∧ ∃ B, MeasurableSet[⨆ s : Iic t, MeasurableSpace.comap (X s) inferInstance] B ∧
        A =ᵐ[P] B
      measurableSet_empty := ⟨.empty, ∅, @MeasurableSet.empty _ (_), ae_eq_refl _⟩
      measurableSet_compl := fun A ⟨h, B, hB, e⟩ => ⟨h.compl, Bᶜ, @MeasurableSet.compl _ _ (_) hB, e.compl⟩
      measurableSet_iUnion := fun f h => by
        choose h1 B hB e using h
        exact ⟨.iUnion h1, ⋃ i, B i, @MeasurableSet.iUnion _ _ (_) _ _ hB, EventuallyEqSet.countable_iUnion e⟩ }
  mono' s t h A := fun ⟨hA, B, hB, e⟩ => ⟨hA, B, (iSup_le fun u : Iic s =>
    le_iSup (fun u : Iic t => MeasurableSpace.comap (X u) inferInstance) ⟨u.1, u.2.trans h⟩) _ hB, e⟩
  le' _ _ h := h.1

/-- For measurable Brownian motion the augmented natural filtration satisfies `IsIncrFilt`, if the increments after `t` are
independent of the past. -/
theorem isIncrFilt_augFilt {E : Type*} [Sub E] [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hi : ∀ t, Indep (⨆ s : Iic t, MeasurableSpace.comap (X s) inferInstance)
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (t + u) ω - X t ω) MeasurableSpace.pi) P) :
    IsIncrFilt (augFilt X P) X P where
  adapted t A hA := ⟨hm t hA, _, (le_iSup (fun s : Iic t => MeasurableSpace.comap (X s) inferInstance) ⟨t, mem_Iic.2 le_rfl⟩) _ ⟨A, hA, rfl⟩,
    ae_eq_refl _⟩
  indep t := by
    rw [Indep_iff]
    rintro A C ⟨hA, B, hB, e⟩ hC
    rw [measure_congr (e.inter (ae_eq_refl C)), measure_congr e]
    exact (Indep_iff _ _ _).1 (hi t) B C hB hC
  null A hA h0 := ⟨hA, ∅, @MeasurableSet.empty _ (_), ae_eq_empty.2 h0⟩

theorem isClock_id : IsClock univ (fun t => t) where
  cont := continuous_id
  mono := monotone_id
  zero := rfl
  top := tendsto_id
  supp t := by
    simp only [mem_univ, true_iff]
    exact fun ε hε => (tsub_le_self).trans_lt (lt_add_of_pos_right t hε)

end MoT.Lev
