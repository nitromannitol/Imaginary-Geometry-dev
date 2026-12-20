import IGBlueprint.Lib.N3_2ZhanDensity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace IGBlueprint.Lib.N3_2

/-- Every power moment is smooth in the subunit interval. The induction
reuses the same beta-integrability bound for multiplication by t. -/
theorem eulerMoment_contDiffOn {g : ℝ→ℝ} (hg : Measurable g)
    (hi : IntegrableOn g (Ioo (0:ℝ) 1)) (p : ℝ) :
    ContDiffOn ℝ ∞ (eulerMoment g p) (Ioo (-1:ℝ) 1) := by
  apply contDiffOn_infty.2
  intro n
  induction n generalizing g p with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx=>(hasDerivAt_eulerMoment hg hi hx).continuousAt.continuousWithinAt
  | succ n IH =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx=>(hasDerivAt_eulerMoment hg hi hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hc : ContDiffOn ℝ (n:ℕ∞ω) (fun _ : ℝ=>-p) (Ioo (-1:ℝ) 1) := contDiffOn_const
    have h := hc.mul (IH (hg.mul measurable_id) (integrable_weight_mul_id hg hi) (p-1))
    exact h.congr fun x hx=>(hasDerivAt_eulerMoment hg hi hx).deriv

/-- The Euler continuation through zero cross-ratio remains positive on
(-1,1), including the values reached by small variations of a seed. -/
theorem eulerIntegral_pos_subunit {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ioo (-1:ℝ) 1) :
    0<eulerIntegral a q x := by
  have hm : Measurable (eulerWeight a q) := by unfold eulerWeight; fun_prop
  have hi := integrable_power_moment hm (integrable_eulerWeight ha (by linarith : -1<q)) (p:=q) hx
  have hp (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : 0<eulerWeight a q t*(1-x*t)^q := by
    have hxt := mul_le_mul_of_nonneg_right hx.2.le ht.1.le
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.2]) _))
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f:=fun t=>eulerWeight a q t*(1-x*t)^q) ?_ hi).2
  · have he : Function.support (fun t=>eulerWeight a q t*(1-x*t)^q) ∩ Ioo (0:ℝ) 1 = Ioo 0 1 :=
      Subset.antisymm inter_subset_right fun t ht=>⟨(hp t ht).ne',ht⟩
    rw [he,Real.volume_Ioo]; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hp t ht).le

/-- The actual intermediate Euler factor extends smoothly across the
zero cross-ratio axes and is positive in an open neighborhood there. -/
theorem intermediateU_smooth_positive {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContDiffOn ℝ ∞ (intermediateU k ρ) (Ioo (-1:ℝ) 1) ∧
      ∀ x∈Ioo (-1:ℝ) 1,0 < intermediateU k ρ x := by
  by_cases h : ρ=0
  · have he : intermediateU k ρ=fun _=>1 := by funext x; simp [intermediateU,h]
    rw [he]; exact ⟨contDiffOn_const,fun _ _=>zero_lt_one⟩
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    have he : intermediateU k ρ=eulerHyp (2*ρ/k) (4/k-1) := by funext x; simp [intermediateU,h]
    rw [he]
    have hm : Measurable (eulerWeight (2*ρ/k) (4/k-1)) := by unfold eulerWeight; fun_prop
    let I := eulerIntegral (2*ρ/k) (4/k-1)
    have hi : ContDiffOn ℝ ∞ I (Ioo (-1:ℝ) 1) :=
      eulerMoment_contDiffOn hm (integrable_eulerWeight ha (by linarith : -1<4/k-1)) _
    refine ⟨hi.div_const _,fun x hx=>div_pos (eulerIntegral_pos_subunit ha hq hx) (eulerIntegral_pos ha hq (by norm_num))⟩

/-- The logarithm of the actual Euler factor is smooth on the entire
subunit interval, for the protected density's differentiations. -/
theorem intermediateU_log_smooth {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContDiffOn ℝ ∞ (fun x=>Real.log (intermediateU k ρ x)) (Ioo (-1:ℝ) 1) := by
  obtain ⟨h₁,h₂⟩ := intermediateU_smooth_positive hk hk4 hρ
  exact h₁.log fun x hx=>(h₂ x hx).ne'

end IGBlueprint.Lib.N3_2
