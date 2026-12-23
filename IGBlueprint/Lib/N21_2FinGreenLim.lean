import IGBlueprint.Lib.N21_2FinGround

/-! # Node 21.2: the Green covariance under small changes of the test -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N21_2Fin

open N24_4

variable {U : Set ℂ} {R C : ℝ}

theorem pair_l2 (hC : ∀ f ∈ zeroSpace U, ∫ z in closedBall (0 : ℂ) R, f z ^ 2 ≤ C * ‖gradFeat univ f‖ ^ 2)
    {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) (hs : Function.support w ⊆ closedBall 0 R)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    |∫ z, f z * w z| ≤ Real.sqrt C * Real.sqrt (∫ z, w z ^ 2) * ‖gradFeat univ f‖ := by
  have hw2 : MemLp w 2 volume := compact_mem hw hk
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 R) (fun z h =>
    show f z * w z = 0 from mul_eq_zero_of_right _ (not_not.mp fun h' => h (hs h')))]
  have h := N2_2Ito.abs_integral_mul_le
    ((compact_mem hf.1.continuous hf.2.1).restrict (closedBall 0 R)) (hw2.restrict _)
  refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt (hC f hf))
    (Real.sqrt_le_sqrt (setIntegral_le_integral hw2.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))) (by positivity) (by positivity)).trans (le_of_eq ?_))
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  ring

/-- **Every continuous density with compact support is admissible.** -/
theorem grounded_all (hU : Crossed U) {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) :
    Grounded U w := by
  have key : ∀ {w : ℂ → ℝ}, Continuous w → HasCompactSupport w →
      IsAdmissibleDual univ (zeroSpace U) (volume.withDensity fun z => ENNReal.ofReal (w z)) := fun {w} hw hk => by
    have hw' : Continuous fun z => max (w z) 0 := hw.max continuous_const
    have hk' : HasCompactSupport fun z => max (w z) 0 := hk.comp_left (g := fun x => max x 0) (by simp)
    have he : (fun z => ENNReal.ofReal (w z)) = fun z => ENNReal.ofReal (max (w z) 0) := by
      funext z
      rcases le_total (w z) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    rw [he]
    obtain ⟨R, -, hR⟩ := disk_bound hk'
    obtain ⟨C, hC0, hC⟩ := l2_bound hU R
    refine admissible_bound (isGoodMeas_withDensity hw' hk')
      (C := Real.sqrt C * Real.sqrt (∫ z, max (w z) 0 ^ 2)) fun f hf => ?_
    rw [density_eq hw' (fun z => le_max_right _ _)]
    exact pair_l2 hC hw' hk' hR hf
  exact ⟨key hw hk, key hw.neg hk.neg⟩

theorem vector_bound (hU : Crossed U)
    (hC : ∀ f ∈ zeroSpace U, ∫ z in closedBall (0 : ℂ) R, f z ^ 2 ≤ C * ‖gradFeat univ f‖ ^ 2)
    {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) (hs : Function.support w ⊆ closedBall 0 R) :
    ‖groundedVector U w‖ ≤ Real.sqrt C * Real.sqrt (∫ z, w z ^ 2) := by
  set v := groundedVector U w with hv
  set c := Real.sqrt C * Real.sqrt (∫ z, w z ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hmem : v ∈ gradClosure univ (zeroSpace U) := grounded_mem U w
  by_cases hp : ∃ u ∈ zeroSpace U, 0 < dirichletEnergyOn univ u
  · have hcl : IsClosed {x : GradSpace univ | |⟪v, x⟫| ≤ c * ‖x‖} :=
      isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
    have h1 : v ∈ {x : GradSpace univ | |⟪v, x⟫| ≤ c * ‖x‖} := by
      refine closure_minimal ?_ hcl (ground_dense hmem)
      rintro _ ⟨u, hu, rfl⟩
      show |⟪v, gradFeat univ u⟫| ≤ c * ‖gradFeat univ u‖
      rw [hv, signed_test hp (grounded_all hU hw hk) hw hu]
      simp only [mul_comm (w _)]
      exact pair_l2 hC hw hk hs hu
    have h2 : |⟪v, v⟫| ≤ c * ‖v‖ := h1
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h2
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; exact hc0
    · exact le_of_mul_le_mul_right h2 h0
  · rw [eq_zero_of_mem_gradClosure_of_nopos (ground_space U) hp hmem, norm_zero]
    exact hc0

/-- **The Green covariance is continuous along changes of the test which are small in `L²`.** -/
theorem green_tendsto (hU : Crossed U) {φ : ℂ → ℝ} {ζ : ℕ → ℂ → ℝ} (hφ : Continuous φ) (hφk : HasCompactSupport φ)
    (hζ : ∀ k, Continuous (ζ k)) (hζk : ∀ k, HasCompactSupport (ζ k)) (hs : ∀ k, Function.support (ζ k) ⊆ closedBall 0 R)
    (hl : Tendsto (fun k => ∫ z, ζ k z ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => greenCov U (φ - ζ k) (φ - ζ k)) atTop (𝓝 (greenCov U φ φ)) := by
  obtain ⟨C, hC0, hC⟩ := l2_bound hU R
  have hsub : ∀ k, groundedVector U (φ - ζ k) = groundedVector U φ - groundedVector U (ζ k) := fun k => by
    have h := signed_add (grounded_all hU (hφ.sub (hζ k)) (hφk.sub (hζk k))) (grounded_all hU (hζ k) (hζk k))
      (by rw [sub_add_cancel]; exact grounded_all hU hφ hφk) (hφ.sub (hζ k)) (hζ k)
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have h0 : Tendsto (fun k => groundedVector U (ζ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => vector_bound hU hC (hζ k) (hζk k) (hs k)) ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hl
    rw [Real.sqrt_zero] at this
    simpa using this.const_mul (Real.sqrt C)
  have h1 : Tendsto (fun k => groundedVector U (φ - ζ k)) atTop (𝓝 (groundedVector U φ)) := by
    simp only [hsub]
    simpa using tendsto_const_nhds.sub h0
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) h1 h1
  have e1 : greenCov U φ φ = ⟪groundedVector U φ, groundedVector U φ⟫ :=
    signed_pair (grounded_all hU hφ hφk) (grounded_all hU hφ hφk)
  rw [e1]
  refine h2.congr fun k => ?_
  exact (signed_pair (grounded_all hU (hφ.sub (hζ k)) (hφk.sub (hζk k)))
    (grounded_all hU (hφ.sub (hζ k)) (hφk.sub (hζk k)))).symm

end IGBlueprint.Lib.N21_2Fin
