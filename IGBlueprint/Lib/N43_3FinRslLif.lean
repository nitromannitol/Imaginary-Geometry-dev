import IGBlueprint.Lib.N43_3FinRstDefs
import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N5_2FinE

/-!
# Node 43.3, the field in the slit chart: the argument of the derivative

`mea_lift`: the argument of the derivative of a random map of the half-plane which vanishes at infinity is jointly measurable. It is
read from the derivative along the vertical lines, by the increment `N73_1Fin.liftM` of the argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib

/-- The direction of a number. -/
def dir (c : ℂ) : ℂ := c / (‖c‖ : ℂ)

theorem measurable_dir : Measurable dir :=
  measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

theorem dir_of_arg {x : ℝ} {c : ℂ} (h : ArgOf x c) : dir c = cis x := by
  have h0 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h.1
  unfold dir
  rw [div_eq_iff h0, mul_comm]
  exact h.2

/-- The parameter of the vertical segment above `y` of length `n`, from the top down to `y`. -/
def downSeg (n : ℕ) (r : ℝ) : ℝ := n * (1 - max 0 (min r 1))

theorem downSeg_nonneg (n : ℕ) (r : ℝ) : 0 ≤ downSeg n r :=
  mul_nonneg n.cast_nonneg (sub_nonneg.2 (max_le zero_le_one (min_le_right _ _)))

theorem up_mem {y : ℂ} (hy : y ∈ H) {t : ℝ} (ht : 0 ≤ t) : y + t * Complex.I ∈ H := by
  show 0 < (y + t * Complex.I).im
  have : 0 < y.im := hy
  simp; linarith

theorem up_tendsto {y : ℂ} (hy : y ∈ H) :
    Tendsto (fun n : ℕ => y + (n : ℝ) * Complex.I) atTop (cocompact ℂ ⊓ 𝓟 H) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => up_mem hy n.cast_nonneg)⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := Complex.abs_im_le_norm (y + (n : ℝ) * Complex.I)
  have h2 : (y + (n : ℝ) * Complex.I).im = y.im + n := by simp
  rw [h2] at h1
  have h3 : 0 < y.im := hy
  exact (by linarith : (n : ℝ) ≤ y.im + n).trans ((le_abs_self _).trans h1)

/-- The increment of the argument of `d` along the vertical segment. -/
def rise (d : ℂ → ℂ) (y : ℂ) (n : ℕ) : ℝ := N73_1Fin.liftM (fun r => dir (d (y + (downSeg n r : ℝ) * Complex.I))) 1

theorem rise_eq {d : ℂ → ℂ} {τ : ℂ → ℝ} (hc : ContinuousOn τ H) (hd : ∀ y ∈ H, ArgOf (τ y) (d y)) {y : ℂ} (hy : y ∈ H)
    (n : ℕ) : rise d y n = τ y - τ (y + (n : ℝ) * Complex.I) := by
  have h1 : Continuous fun r : ℝ => τ (y + (downSeg n r : ℝ) * Complex.I) := by
    refine hc.comp_continuous ?_ fun r => up_mem hy (downSeg_nonneg n r)
    unfold downSeg; fun_prop
  have h2 : (fun r : ℝ => dir (d (y + (downSeg n r : ℝ) * Complex.I))) = fun r => cis (τ (y + (downSeg n r : ℝ) * Complex.I)) :=
    funext fun r => dir_of_arg (hd _ (up_mem hy (downSeg_nonneg n r)))
  unfold rise
  rw [h2, N73_1Fin.liftM_eq h1 1]
  have e1 : downSeg n 1 = 0 := by unfold downSeg; simp
  have e0 : downSeg n 0 = n := by unfold downSeg; simp
  rw [e1, e0]; simp

/-- **The argument of the derivative of a random map** is jointly measurable. -/
theorem mea_lift {Ω : Type} [MeasurableSpace Ω] {F : Ω × ℂ → ℂ} (hF : Measurable F) :
    ∃ T : Ω × ℂ → ℝ, Measurable T ∧ ∀ (ω : Ω) (τ : ℂ → ℝ), DifferentiableOn ℂ (fun y => F (ω, y)) H →
      Lift H (fun y => F (ω, y)) τ → Tendsto τ (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) → ∀ y ∈ H, T (ω, y) = τ y := by
  obtain ⟨d, hd, hde⟩ := N4_6FieldRandom.exists_measurable_deriv_at (Ω := Ω × ℂ) (G := fun p z => F (p.1, p.2 + z))
    (fun z => hF.comp (measurable_fst.prodMk (measurable_snd.add_const z))) 0
  have hm : ∀ n : ℕ, Measurable fun p : Ω × ℂ => rise (fun y => d (p.1, y)) p.2 n := fun n => by
    refine (N73_1Fin.measurable_liftM 1).comp (Measurable.of_eval fun r => ?_)
    exact measurable_dir.comp (hd.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  refine ⟨fun p => limUnder atTop fun n => rise (fun y => d (p.1, y)) p.2 n,
    (StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable, fun ω τ h1 h2 h3 y hy => ?_⟩
  have hdv : ∀ y ∈ H, ArgOf (τ y) (d (ω, y)) := fun y hy => by
    have h4 : DifferentiableAt ℂ (fun y => F (ω, y)) y := h1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)
    have h5 : DifferentiableAt ℂ (fun z => F (ω, y + z)) 0 := by
      have h6 : DifferentiableAt ℂ (fun y => F (ω, y)) (y + 0) := by rwa [add_zero]
      exact h6.comp (f := fun z => y + z) 0 (by fun_prop)
    rw [hde (ω, y) h5]
    have h7 : deriv (fun z => F (ω, y + z)) 0 = deriv (fun y => F (ω, y)) y := by
      rw [deriv_comp_const_add (f := fun y => F (ω, y)), add_zero]
    rw [h7]; exact h2.2 y hy
  refine Tendsto.limUnder_eq ?_
  simp_rw [rise_eq h2.1 hdv hy]
  simpa using (h3.comp (up_tendsto hy)).const_sub (τ y)

end IGBlueprint.Lib.N43_3Fin.Rst
