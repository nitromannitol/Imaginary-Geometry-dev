import IGBlueprint.Lib.N72_7FinFnrSma
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `GlueP`: the reflection of the lifted flow

`inv_neg'`: the lifted inverse map of the driver `-W` is the reflection of the one of `W`. So `foot_left`, `small_at` hold on the other side of the root: `foot_right`, `small_right`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.Lib.N72_7Fin.Kgl

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N72_7Fin.Fnr

variable {W : Angle} (g : AllGen W)
include g

omit g in
theorem ref_im (z : ℂ) : (-conj z).im = z.im := by simp

/-- **The lifted inverse map of the reflected driver.** -/
theorem inv_neg' (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : radialCoverInv (fun s => -W s) t z = -conj (radialCoverInv W t (-conj z)) := by
  have g' : AllGen fun s => -W s := N66_2Fin.allGen_neg g
  have s1 := radialCoverInv_spec g.cont (g.gen0 t)
  have s2 := radialCoverInv_spec g'.cont (g'.gen0 t)
  -- the segment from the driver to `z`
  set c : ℝ → ℂ := fun r => ((-W t : ℝ) : ℂ) + r * (z - ((-W t : ℝ) : ℂ)) with hc
  have hcc : Continuous c := by unfold c; fun_prop
  have him : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (c r).im := fun r hr => by
    have : (c r).im = r * z.im := by simp [hc]
    rw [this]; exact mul_nonneg hr.1 hz
  have h1 := N49_3Fin.lift_const (θ := fun r => Complex.I * radialCoverInv (fun s => -W s) t (c r)) (θ' := fun r => Complex.I * -conj (radialCoverInv W t (-conj (c r)))) zero_le_one
    (continuousOn_const.mul (s2.1.comp hcc.continuousOn him))
    (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn (s1.1.comp (Complex.continuous_conj.comp hcc).neg.continuousOn fun r hr => by
      show 0 ≤ (-conj (c r)).im; rw [ref_im]; exact him r hr)).neg)
    (fun r hr => by
      have h2 := him r hr
      rw [s2.2.2.2.2.2.1 _ h2]
      have h3 := s1.2.2.2.2.2.1 (-conj (c r)) (by rw [ref_im]; exact h2)
      have e1 : ∀ w : ℂ, Complex.exp (Complex.I * -conj w) = conj (Complex.exp (Complex.I * w)) := fun w => by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I]; congr 1; ring
      rw [e1, h3, N20_2.radialInv_neg (g.gen0 t) (g'.gen0 t) (N23_1Fin.exp_mem_closure_D_iff.2 h2), e1]) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have c0 : c 0 = ((-W t : ℝ) : ℂ) := by simp [hc]
  have c1 : c 1 = z := by simp [hc]
  have h4 := N72_3Fin.Roo.cover_neg g t
  unfold radialCoverTip at h4
  simp only [c0, c1] at h1
  have h5 : -conj (((-W t : ℝ) : ℂ)) = (W t : ℂ) := by rw [Complex.conj_ofReal]; push_cast; ring
  rw [h5, h4] at h1
  simp only [sub_self] at h1
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -h1)

theorem step_neg (u v : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : coverStep (fun s => -W s) u v z = -conj (coverStep W u v (-conj z)) :=
  inv_neg' (N28_1Fin.allGen_shift g u) (v - u) hz

/-- At an earlier time the point `q > W 0` is neither the driver, nor its copy below, nor between them. -/
theorem foot_right {s S : ℝ≥0} (hsS : s < S) {q : ℝ} (hS : radialCoverTip W S = q) (hq : W 0 < q) (h1 : ∀ t < S, radialCoverTip W t ≠ q)
    (h2 : ∀ t < S, radialCoverTip W t ≠ ((q + 2 * π : ℝ) : ℂ)) :
    ¬((coverStep W s S (W S)).im = 0 ∧ W s - 2 * π ≤ (coverStep W s S (W S)).re ∧ (coverStep W s S (W S)).re ≤ W s) := by
  have g' : AllGen fun s => -W s := N66_2Fin.allGen_neg g
  have e : ∀ t, ∀ c : ℝ, radialCoverTip (fun s => -W s) t = ((-c : ℝ) : ℂ) ↔ radialCoverTip W t = c := fun t c => by
    rw [N72_3Fin.Roo.cover_neg g]
    constructor
    · intro h
      have h3 := congrArg conj (neg_injective (h.trans (by push_cast; rfl : ((-c : ℝ) : ℂ) = -(c : ℂ))))
      simpa using h3
    · intro h; rw [h]; simp
  have k := foot_left g' hsS (q := -q) ((e S q).2 hS) (by linarith) (fun t ht h => h1 t ht ((e t q).1 h))
    (fun t ht h => h2 t ht ((e t _).1 (by rw [h]; congr 1; ring)))
  rw [step_neg g s S (by simp), show -conj (((-W S : ℝ) : ℂ)) = (W S : ℂ) by rw [Complex.conj_ofReal]; push_cast; ring] at k
  rintro ⟨a, b, c⟩
  refine k ⟨by rw [ref_im]; exact a, ?_, ?_⟩ <;> rw [Complex.neg_re, Complex.conj_re] <;> linarith

/-- **The picture is small, uniformly up to the visit of `q > W 0`.** -/
theorem small_right {S : ℝ≥0} {q : ℝ} (hS : radialCoverTip W S = q) (hq : W 0 < q) (h1 : ∀ t < S, radialCoverTip W t ≠ q)
    (h2 : ∀ t < S, radialCoverTip W t ≠ ((q + 2 * π : ℝ) : ℂ)) {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ t₀ < S, ∀ t ∈ Ioo t₀ S, (∃ ν : ℝ → ℝ, MonotoneOn ν (Icc (W t) (W t + c)) ∧ ∀ θ ∈ Icc (W t) (W t + c), radialCoverInv W t θ = ν θ) →
      ∀ z : ℂ, 0 ≤ z.im → ‖z - W t‖ ≤ δ → ‖radialCoverInv W t z - q‖ ≤ η := by
  have g' : AllGen fun s => -W s := N66_2Fin.allGen_neg g
  have e : ∀ t, ∀ c : ℝ, radialCoverTip (fun s => -W s) t = ((-c : ℝ) : ℂ) ↔ radialCoverTip W t = c := fun t c => by
    rw [N72_3Fin.Roo.cover_neg g]
    constructor
    · intro h
      have h3 := congrArg conj (neg_injective (h.trans (by push_cast; rfl : ((-c : ℝ) : ℂ) = -(c : ℂ))))
      simpa using h3
    · intro h; rw [h]; simp
  obtain ⟨δ, hδ, t₀, ht₀, k⟩ := small_at g' (q := -q) ((e S q).2 hS) (by linarith) (fun t ht h => h1 t ht ((e t q).1 h))
    (fun t ht h => h2 t ht ((e t _).1 (by rw [h]; congr 1; ring))) hc hη
  refine ⟨δ, hδ, t₀, ht₀, fun t ht ⟨ν, n1, n2⟩ z hz hzd => ?_⟩
  have nr : ∀ w : ℂ, ‖-conj w‖ = ‖w‖ := fun w => by rw [norm_neg, Complex.norm_conj]
  have h3 := k t ht ⟨fun θ => -ν (-θ), fun a ha b hb hab => neg_le_neg (n1 ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)), fun θ hθ => by
    rw [inv_neg' g t (by simp), show -conj (θ : ℂ) = ((-θ : ℝ) : ℂ) by rw [Complex.conj_ofReal]; push_cast; ring, n2 (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, Complex.conj_ofReal]
    push_cast; ring⟩ (-conj z) (by rw [ref_im]; exact hz) (by
      rw [show -conj z - ((-W t : ℝ) : ℂ) = -conj (z - W t) by rw [map_sub, Complex.conj_ofReal]; push_cast; ring, nr]; exact hzd)
  rw [inv_neg' g t (by rw [ref_im]; exact hz), show -conj (-conj z) = z by simp] at h3
  rwa [show -conj (radialCoverInv W t z) - ((-q : ℝ) : ℂ) = -conj (radialCoverInv W t z - q) by rw [map_sub, Complex.conj_ofReal]; push_cast; ring, nr] at h3

end IGBlueprint.Lib.N72_7Fin.Kgl
