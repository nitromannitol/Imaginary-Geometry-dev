import IGBlueprint.Lib.N27_1Q5Log
import IGBlueprint.Lib.N27_1FinBnk
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N26_2
import IGBlueprint.Lib.N4_2Reflect

/-!
# Node 27.1, piece Q13: the model half disc in the bank chart

`seat w₀` sends the half disc of radius `2` into the bank chart, with `i` at `w₀`. The map `mdl` is the bank chart
seen from the seed of the model ray; the lift `A` of the bank gives a lift of its divided differences.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bank shd)

/-- The affine map of the model half disc into the bank chart. -/
def seat (w₀ u : ℂ) : ℂ := w₀.im * u + w₀.re

/-- The model half disc, seen from its seed `i`. -/
def modelU : Set ℂ := {u | u + Complex.I ∈ halfDisk 2}

/-- The bank chart in the coordinate of the model, seen from its seed. -/
def mdl (φ : ℂ → ℂ) (w₀ u : ℂ) : ℂ := φ (seat w₀ (u + Complex.I)) - φ w₀

theorem seat_I (w₀ : ℂ) : seat w₀ Complex.I = w₀ := by
  unfold seat; exact Complex.ext (by simp) (by simp)

theorem seat_real (w₀ : ℂ) (x : ℝ) : seat w₀ x = ((w₀.im * x + w₀.re : ℝ) : ℂ) := by
  unfold seat; push_cast; ring

theorem seat_cont (w₀ : ℂ) : Continuous (seat w₀) := by unfold seat; fun_prop

theorem seat_sub (w₀ u v : ℂ) : seat w₀ u - seat w₀ v = w₀.im * (u - v) := by unfold seat; ring

theorem seat_inj {w₀ : ℂ} (h : 0 < w₀.im) : Function.Injective (seat w₀) := fun u v he => by
  have h1 := seat_sub w₀ u v
  rw [he, sub_self] at h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 h.ne'))

theorem seat_im (w₀ u : ℂ) : (seat w₀ u).im = w₀.im * u.im := by unfold seat; simp

theorem seat_norm {w₀ : ℂ} (h : 0 < w₀.im) {u : ℂ} (hu : ‖u‖ < 2) : ‖seat w₀ u‖ < |w₀.re| + 2 * w₀.im := by
  calc ‖seat w₀ u‖ ≤ ‖(w₀.im : ℂ) * u‖ + ‖(w₀.re : ℂ)‖ := norm_add_le _ _
    _ = w₀.im * ‖u‖ + |w₀.re| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h.le, Real.norm_eq_abs]
    _ < |w₀.re| + 2 * w₀.im := by nlinarith

theorem seat_shd {w₀ : ℂ} (h : 0 < w₀.im) {u : ℂ} (hu : ‖u‖ < 2) (hi : 0 ≤ u.im) :
    seat w₀ u ∈ shd (|w₀.re| + 2 * w₀.im) :=
  ⟨by rw [seat_im]; positivity, seat_norm h hu⟩

theorem seat_half {w₀ : ℂ} (h : 0 < w₀.im) {u : ℂ} (hu : u ∈ halfDisk 2) :
    seat w₀ u ∈ halfDisk (|w₀.re| + 2 * w₀.im) :=
  ⟨show 0 < (seat w₀ u).im by rw [seat_im]; exact mul_pos h hu.1,
    mem_ball_zero_iff.2 (seat_norm h (mem_ball_zero_iff.1 hu.2))⟩

theorem half_shd {r : ℝ} {w : ℂ} (h : w ∈ halfDisk r) : w ∈ shd r :=
  ⟨le_of_lt (show 0 < w.im from h.1), mem_ball_zero_iff.1 h.2⟩

theorem half_mono {r r' : ℝ} (h : r ≤ r') : halfDisk r ⊆ halfDisk r' := fun _ hw => ⟨hw.1, ball_subset_ball h hw.2⟩

theorem shd_mono {r r' : ℝ} (h : r ≤ r') : shd r ⊆ shd r' := fun _ hw => ⟨hw.1, hw.2.trans_le h⟩

theorem modelU_open : IsOpen modelU := (N26_2.isOpen_halfDisk 2).preimage (by fun_prop : Continuous fun u : ℂ => u + Complex.I)

theorem zero_modelU : (0 : ℂ) ∈ modelU := by
  show (0 : ℂ) + Complex.I ∈ halfDisk 2
  rw [zero_add]
  exact ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩

theorem modelU_convex : Convex ℝ modelU := by
  have h1 : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have h2 := h1.translate_preimage_left Complex.I
  exact h2

theorem modelU_sc : IsSimplyConnected modelU := by
  have : ContractibleSpace modelU := modelU_convex.contractibleSpace ⟨0, zero_modelU⟩
  exact (inferInstance : SimplyConnectedSpace modelU)

/-- A continuous logarithm of the map seen from the seed is holomorphic. -/
theorem log_diff {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U) (h0 : (0 : ℂ) ∈ U) {Φ g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ U) (hi : InjOn Φ U) (hg : ContinuousOn g U)
    (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) : DifferentiableOn ℂ g U := by
  have hΦ0 : Φ 0 = 0 := by rw [← hge 0 h0, zero_mul]
  obtain ⟨k, hk, hke⟩ := N27_1Q5.exists_factor hU hUs h0 hd hi hΦ0
  have h1 : ∀ z ∈ U, z ≠ 0 → Complex.exp (g z) = Complex.exp (k z) := fun z hz hz0 =>
    mul_left_cancel₀ hz0 ((hge z hz).trans (hke z hz).symm)
  have h2 : ∀ z ∈ U, Complex.exp (g z) = Complex.exp (k z) := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · have a1 : Tendsto (fun z => Complex.exp (g z)) (𝓝[≠] 0) (𝓝 (Complex.exp (g 0))) :=
        ((Complex.continuous_exp.tendsto _).comp (hg.continuousAt (hU.mem_nhds h0))).mono_left nhdsWithin_le_nhds
      have a2 : Tendsto (fun z => Complex.exp (k z)) (𝓝[≠] 0) (𝓝 (Complex.exp (k 0))) :=
        ((Complex.continuous_exp.tendsto _).comp
          (hk.continuousOn.continuousAt (hU.mem_nhds h0))).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique a1 (a2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds h0)] with z hz hzU using (h1 z hzU hz).symm
    · exact h1 z hz hz0
  exact InteractingSLE.differentiableOn_of_continuousOn_of_exp_eq hU hg hk.cexp h2

theorem argOf_pos_mul {a t : ℝ} (ht : 0 < t) {w : ℂ} (h : ArgOf a w) : ArgOf a ((t : ℂ) * w) := by
  have h1 : ArgOf 0 (t : ℂ) := ⟨Complex.ofReal_ne_zero.2 ht.ne', by simp [cis, abs_of_pos ht]⟩
  simpa using N27_2.arg_mul h1 h

variable {d : Side} {e : PlaneRay} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {q s r : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ}
  {T : ℝ → ℝ} {w₀ : ℂ}

theorem seat_mem (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) {u : ℂ} (hu : u ∈ modelU) :
    seat w₀ (u + Complex.I) ∈ halfDisk r := half_mono hsm.le (seat_half hw₀ hu)

theorem mdl_diff (hB : Bank d e F L q s r φ A T) (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) :
    DifferentiableOn ℂ (mdl φ w₀) modelU := by
  have h1 : DifferentiableOn ℂ (fun u => seat w₀ (u + Complex.I)) modelU := by unfold seat; fun_prop
  exact (hB.diff.comp h1 fun u hu => seat_mem hw₀ hsm hu).sub_const _

theorem mdl_inj (hB : Bank d e F L q s r φ A T) (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) :
    InjOn (mdl φ w₀) modelU := fun _ hu _ hv he =>
  add_right_cancel (seat_inj hw₀ (hB.inj (half_shd (seat_mem hw₀ hsm hu)) (half_shd (seat_mem hw₀ hsm hv))
    (sub_left_injective he)))

theorem lift_cont (hB : Bank d e F L q s r φ A T) (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) :
    ContinuousOn (Function.uncurry fun u v => A (seat w₀ (u + Complex.I)) (seat w₀ (v + Complex.I)))
      (modelU ×ˢ modelU) := by
  have hc := seat_cont w₀
  refine hB.acont.comp (f := fun p : ℂ × ℂ => (seat w₀ (p.1 + Complex.I), seat w₀ (p.2 + Complex.I)))
    (by fun_prop) fun p hp => ?_
  exact ⟨half_shd (seat_mem hw₀ hsm hp.1), half_shd (seat_mem hw₀ hsm hp.2), fun _ => (seat_mem hw₀ hsm hp.1).1⟩

theorem lift_arg (hB : Bank d e F L q s r φ A T) (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) :
    ∀ u ∈ modelU, ∀ v ∈ modelU, ArgOf (A (seat w₀ (u + Complex.I)) (seat w₀ (v + Complex.I)))
      (N4_2.dd (mdl φ w₀) u v) := by
  intro u hu v hv
  have hu' := seat_mem hw₀ hsm hu
  have hv' := seat_mem hw₀ hsm hv
  have ht : (w₀.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw₀.ne'
  unfold N4_2.dd
  split_ifs with h
  · subst h
    have h1 : HasDerivAt (fun u => seat w₀ (u + Complex.I)) (w₀.im : ℂ) u := by
      have := (((hasDerivAt_id u).add_const Complex.I).const_mul (w₀.im : ℂ)).add_const (w₀.re : ℂ)
      simpa [seat] using this
    have h2 := (hB.diff.differentiableAt ((N26_2.isOpen_halfDisk r).mem_nhds hu')).hasDerivAt
    have h3 : deriv (mdl φ w₀) u = (w₀.im : ℂ) * deriv φ (seat w₀ (u + Complex.I)) := by
      rw [mul_comm]
      exact ((HasDerivAt.comp u h2 h1).sub_const _).deriv
    rw [h3]
    exact argOf_pos_mul hw₀ (hB.adiag _ hu')
  · have hne : seat w₀ (u + Complex.I) ≠ seat w₀ (v + Complex.I) := fun he =>
      h (add_right_cancel (seat_inj hw₀ he))
    have h1 := argOf_pos_mul hw₀ (hB.aarg _ (half_shd hu') _ (half_shd hv') hne)
    have h2 : seat w₀ (v + Complex.I) - seat w₀ (u + Complex.I) = w₀.im * (v - u) := by
      rw [seat_sub]; ring
    have h3 : (mdl φ w₀ u - mdl φ w₀ v) / (u - v) = (w₀.im : ℂ) *
        ((φ (seat w₀ (v + Complex.I)) - φ (seat w₀ (u + Complex.I))) /
          (seat w₀ (v + Complex.I) - seat w₀ (u + Complex.I))) := by
      have e1 : u - v ≠ 0 := sub_ne_zero.2 h
      have e2 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      rw [h2]
      unfold mdl
      field_simp
      ring
    rw [h3]; exact h1

end IGBlueprint.Lib.N27_1Q13
