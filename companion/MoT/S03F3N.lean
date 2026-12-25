import MoT.S03F3H
import MoT.S03F3M

/-!
# F3, part N: the exponential chart, and uniform convergence after pairing in the angle
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-! ## Uniform convergence -/

theorem unif_aux {ι : Type} {e : ι → ℕ × Bool} {a : ι → C(ℝ, ℝ)} (ht : Tame (fun i => (e i).1) a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) {s t : ℝ} (hst : s ≤ t) (hb : ∀ i, χ t * ang1 (e i) t = χ s * ang1 (e i) s) (R : ℝ) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ x ∈ Icc (-R) R, ‖a i x * ∫ y in s..t, χ y * ang (e i) y‖ ≤ u i := by
  have h1 : ContDiff ℝ 1 (deriv χ) := ((contDiff_succ_iff_deriv (n := 1)).1 hχ).2.2
  have d1 : ∀ y, HasDerivAt χ (deriv χ y) y := fun y => (hχ.differentiable two_ne_zero y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv χ) (deriv (deriv χ) y) y := fun y => (h1.differentiable one_ne_zero y).hasDerivAt
  have c2 : Continuous (deriv (deriv χ)) := h1.continuous_deriv le_rfl
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn h1.continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn c2.continuousOn
  obtain ⟨m, hm, hs⟩ := ht |R|
  refine ⟨fun i => m i / (((e i).1 : ℝ) + 1) ^ 2 * (2 * N + (t - s) * M), hs.mul_right _, fun i x hx => ?_⟩
  have h2 := by_parts hst (by positivity : (0 : ℝ) < ((e i).1 : ℝ) + 1) (hasDeriv_ang1 (e i)) (hasDeriv_ang2 (e i))
    (continuous_ang (e i)) d1 d2 c2 (abs_ang2 (e i)) (hb i) hN hM
  have h3 := hm i x ((abs_le.2 hx).trans (le_abs_self R))
  rw [norm_mul]
  calc _ ≤ m i * ((2 * N + (t - s) * M) / (((e i).1 : ℝ) + 1) ^ 2) :=
        mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)
    _ = _ := by ring

theorem cos_unif {a : ℕ → C(ℝ, ℝ)} (ht : Tame (fun n => n) a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (R : ℝ) : ∃ g : ℝ → ℝ, TendstoUniformlyOn
      (fun (N : ℕ) x => ∑ n ∈ Finset.range N,
        a n x * ∫ y in (0 : ℝ)..π, χ y * Real.cos (((n : ℝ) + 1) * y)) g atTop (Icc (-R) R) := by
  obtain ⟨u, hu, hb⟩ := unif_aux (e := fun n : ℕ => (n, true)) ht hχ Real.pi_pos.le (fun n => by
    have h1 : Real.sin (((n : ℝ) + 1) * π) = 0 := by
      have := Real.sin_nat_mul_pi (n + 1); push_cast at this; exact this
    simp [ang1, h1]) R
  exact ⟨_, tendstoUniformlyOn_tsum_nat hu hb⟩

theorem ang_unif {a : ℕ × Bool → C(ℝ, ℝ)} (ht : Tame (fun i => i.1) a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hp : Function.Periodic χ (2 * π)) (R : ℝ) : ∃ g : ℝ → ℝ, TendstoUniformlyOn
      (fun (s : Finset (ℕ × Bool)) x => ∑ i ∈ s, a i x * ∫ y in (-π)..π, χ y * ang i y) g atTop
      (Icc (-R) R) := by
  obtain ⟨u, hu, hb⟩ := unif_aux (e := fun i : ℕ × Bool => i) ht hχ (by linarith [Real.pi_pos] : -π ≤ π) (fun i => by
    have := hp (-π)
    rw [show -π + 2 * π = π by ring] at this
    rw [ang1_per, this]) R
  exact ⟨_, tendstoUniformlyOn_tsum hu hb⟩

/-! ## The exponential chart -/

theorem norm_exp_log (z : ℂ) : Real.log ‖Complex.exp z‖ = z.re := by rw [Complex.norm_exp, Real.log_exp]

theorem ang_exp (i : ℕ × Bool) (z : ℂ) : ang i (Complex.exp z).arg = ang i z.im := by
  have h : (Complex.exp z * ((‖Complex.exp z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1) =
      Complex.exp ((((i.1 : ℝ) + 1) * z.im : ℝ) * Complex.I) := by
    have h1 : Complex.exp z * ((‖Complex.exp z‖⁻¹ : ℝ) : ℂ) = Complex.exp (z.im * Complex.I) := by
      rw [Complex.norm_exp, ← Real.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => enter [1]; rw [← Complex.re_add_im z]
      push_cast; ring
    rw [h1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [ang_eq (Complex.exp_ne_zero z), h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; rfl

theorem loc_half (X : C(ℝ, ℝ)) : LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := by
  refine ContinuousOn.locallyIntegrableOn (X.continuous.comp_continuousOn
    (ContinuousOn.log continuous_norm.continuousOn fun z hz => ?_)) hWin.isOpen.measurableSet
  exact norm_ne_zero_iff.2 (half_ne hz hz).1

theorem chart_radial {V U : Window} (hV : Conf Complex.exp V U) (X : C(ℝ, ℝ))
    (hX : LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points U)) (Y : Fld U) (φ : Test V) :
    comp V Complex.exp (radFld U X + Y) φ = (∫ z, X z.re * φ z) + comp V Complex.exp Y φ := by
  obtain ⟨ψ, hψ, he⟩ := push_eval hV φ
  rw [he, he]
  show radFld U X ψ + Y ψ = _
  congr 1
  unfold radFld
  rw [Lib.N25_2.regular_apply hX, hψ.integral hV.diff hV.inj hV.maps fun z => X (Real.log ‖z‖)]
  simp only [norm_exp_log]

theorem conf_strip {V : Window} (hV : points V ⊆ {z | 0 < z.im ∧ z.im < π}) : Conf Complex.exp V hWin := by
  refine ⟨Complex.differentiable_exp.differentiableOn, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have h1 := hV hz
    have h2 := hV hw
    have hp := Real.pi_pos
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [h1.1]) h1.2.le (by linarith [h2.1]) h2.2.le h
  · have h1 := hV hz
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2)

theorem chart_half {V : Window} (hV : points V ⊆ {z | 0 < z.im ∧ z.im < π}) {a : ℕ → C(ℝ, ℝ)} {Y : HField}
    (h : CosSeries a Y) (φ : Test V) :
      HasSum (fun n : ℕ => ∫ z, a n z.re * Real.cos (((n : ℝ) + 1) * z.im) * φ z)
        (comp V Complex.exp Y φ) := by
  have hc := conf_strip hV
  obtain ⟨ψ, hψ, he⟩ := push_eval hc φ
  rw [he]
  refine (h.sum ψ).congr_fun fun n => ?_
  rw [hψ.integral hc.diff hc.inj hc.maps fun z => a n (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg)]
  congr 1; funext z
  have := ang_exp (n, true) z
  simp only [ang, ite_true] at this
  rw [this, norm_exp_log]

theorem conf_cyl {V : Window} (hV : InjOn Complex.exp (points V)) : Conf Complex.exp V ⊤ :=
  ⟨Complex.differentiable_exp.differentiableOn, hV, fun _ _ => trivial⟩

theorem chart_plane {V : Window} (hV : InjOn Complex.exp (points V)) {a : ℕ × Bool → C(ℝ, ℝ)} {Y : PlaneField}
    (h : AngSeries a Y) (φ : Test V) :
      HasSum (fun i : ℕ × Bool => ∫ z, a i z.re * ang i z.im * φ z) (comp V Complex.exp Y φ) := by
  have hc := conf_cyl hV
  obtain ⟨ψ, hψ, he⟩ := push_eval hc φ
  rw [he]
  refine (h.sum ψ).congr_fun fun i => ?_
  rw [hψ.integral hc.diff hc.inj hc.maps fun z => a i (Real.log ‖z‖) * ang i z.arg]
  congr 1; funext z
  rw [ang_exp, norm_exp_log]

end MoT.S03F3
