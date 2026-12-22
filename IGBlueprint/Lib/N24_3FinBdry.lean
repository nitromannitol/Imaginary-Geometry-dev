import IGBlueprint.Lib.N24_3FinOld
import IGBlueprint.Lib.N21_1

/-! # Node 24.3: the angle of the boundary data under the collar lift

Along Hausdorff convergent hulls, the lifts `Lam` converge locally uniformly with their
derivatives on a strip around the real line. Hence the difference of the arguments of
`1 - E (G z - G y)` and `1 - E (z - y)` is half the increment of `G - id`, up to an error which
vanishes as `z` tends to the real line (`arg_tendsto`), and the branch correction of the lift
vanishes there too (`branch_tendsto`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

theorem E_sub_int (ζ : ℂ) (n : ℤ) : E (ζ - n*(2*π)) = E ζ := by
  have h1 := E_add (ζ - n*(2*π)) (n*(2*π))
  rw [E_int,mul_one,sub_add_cancel] at h1
  exact h1.symm

theorem E_lt {θ : ℂ} (h : 0 < θ.im) : 0 < (1 - E θ).re := by
  have h1 : ‖E θ‖ < 1 := by rw [norm_E]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h2 := (Complex.re_le_norm (E θ)).trans_lt h1
  simp only [Complex.sub_re,Complex.one_re]; linarith

/-- The first order quotient of `1 - E` at zero. -/
theorem quot_tendsto : Tendsto (fun θ : ℂ => (1 - E θ)/θ) (𝓝[≠] 0) (𝓝 (-Complex.I)) := by
  have h1 := (E_deriv 0).tendsto_slope
  have h2 : E 0 = 1 := by simp [E]
  rw [h2,one_mul] at h1
  refine (h1.neg).congr fun θ => ?_
  rw [slope_def_field,h2,sub_zero]; ring

/-- Two arguments in the right half plane. -/
theorem arg_sub_tendsto {u v : ℕ → ℂ} (hu : ∀ n, 0 < (u n).re) (hv : ∀ n, 0 < (v n).re) {r : ℂ}
    (hr : 0 < r.re) (hi : r.im = 0) (h : Tendsto (fun n => u n/v n) atTop (𝓝 r)) :
    Tendsto (fun n => (u n).arg - (v n).arg) atTop (𝓝 0) := by
  have h0 : r.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hr.le,hi⟩
  have h1 : Tendsto (fun n => (u n/v n).arg) atTop (𝓝 0) := by
    rw [← h0]
    exact ((Complex.continuousAt_arg (Or.inl hr)).tendsto).comp h
  refine h1.congr fun n => ?_
  have hu0 : u n ≠ 0 := fun h => by have := hu n; rw [h] at this; simp at this
  have hv0 : v n ≠ 0 := fun h => by have := hv n; rw [h] at this; simp at this
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hu n)))
  have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hv n)))
  have hv1 : (v n)⁻¹.arg = -(v n).arg := by
    rw [Complex.arg_inv,ite_eq_right (fun h => by linarith [Real.pi_pos])]
  rw [div_eq_mul_inv,Complex.arg_mul hu0 (inv_ne_zero hv0) (by rw [hv1]; constructor <;> linarith),hv1]
  ring

section Seq
variable {G : ℕ → ℂ → ℂ} {G₀ : ℂ → ℂ} {ℓ : ℝ → ℝ} {r : ℝ}
  (hd : ∀ n, DifferentiableOn ℂ (G n) (T r)) (hd₀ : DifferentiableOn ℂ G₀ (T r))
  (hG : TendstoLocallyUniformlyOn G G₀ atTop (T r)) (hr : 0 < r)
include hd hd₀ hG hr

theorem slope_tendsto {x : ℝ} {z y : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 x)) (hy : Tendsto y atTop (𝓝 x))
    (hne : ∀ n, z n ≠ y n) :
    Tendsto (fun n => (G n (z n) - G n (y n))/(z n - y n)) atTop (𝓝 (deriv G₀ x)) := by
  have hx := ofReal_mem_T hr x
  have h1 := hG.deriv (Eventually.of_forall hd) (isOpen_T r)
  have hc := ((hd₀.deriv (isOpen_T r)).continuousOn.continuousAt ((isOpen_T r).mem_nhds hx))
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 h1) (ε/3) (by positivity) x hx
  rw [(isOpen_T r).nhdsWithin_eq hx] at ht
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht ((isOpen_T r).mem_nhds hx))
    (hc (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))))
  obtain ⟨N,hN⟩ := ((ht'.and (hz.eventually (Metric.ball_mem_nhds _ hδ))).and
    (hy.eventually (Metric.ball_mem_nhds _ hδ))).exists_forall_of_atTop
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨⟨h2,h3⟩,h4⟩ := hN n hn.le
  have hD : ∀ w ∈ ball (x : ℂ) δ, HasDerivAt (fun w => G n w - deriv G₀ x*w) (deriv (G n) w - deriv G₀ x) w := by
    intro w hw
    have h5 := ((hd n).differentiableAt ((isOpen_T r).mem_nhds (hb hw).1.2)).hasDerivAt
    have h6 := h5.sub ((hasDerivAt_id w).const_mul (deriv G₀ x))
    rw [mul_one] at h6
    exact h6
  have h5 := (convex_ball (x : ℂ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2*ε/3)
    (fun w hw => (hD w hw).hasDerivWithinAt) (fun w hw => by
      have h6 : dist (deriv G₀ w) (deriv (G n) w) < ε/3 := h2 w (hb hw).1.1
      have h7 : dist (deriv G₀ w) (deriv G₀ x) < ε/3 := (hb hw).2
      rw [dist_eq_norm] at h6 h7
      calc _ = ‖(deriv G₀ w - deriv G₀ x) - (deriv G₀ w - deriv (G n) w)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)) h4 h3
  have hne' : z n - y n ≠ 0 := sub_ne_zero.2 (hne n)
  rw [dist_eq_norm,show (G n (z n) - G n (y n))/(z n - y n) - deriv G₀ x =
    (G n (z n) - deriv G₀ x*z n - (G n (y n) - deriv G₀ x*y n))/(z n - y n) by field_simp; ring,norm_div,
    div_lt_iff₀ (norm_pos_iff.2 hne')]
  refine h5.trans_lt ?_
  have := norm_pos_iff.2 hne'
  nlinarith

omit hd hr in
theorem val_tendsto {ζ : ℂ} (hζ : ζ ∈ T r) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 ζ)) :
    Tendsto (fun n => G n (z n)) atTop (𝓝 (G₀ ζ)) :=
  hG.tendsto_comp ((hd₀.continuousOn.continuousAt ((isOpen_T r).mem_nhds hζ)).continuousWithinAt) hζ
    (tendsto_nhdsWithin_iff.2 ⟨hz,hz.eventually ((isOpen_T r).mem_nhds hζ)⟩)

variable (hp : ∀ n, ∀ ζ ∈ T r, G n (ζ+2*π) = G n ζ + 2*π) (hℓ : ∀ x : ℝ, G₀ x = ℓ x) (hs : StrictMono ℓ)
  (hℓp : ∀ x, ℓ (x+2*π) = ℓ x + 2*π) (hpos : ∀ x : ℝ, 0 < (deriv G₀ x).re ∧ (deriv G₀ x).im = 0)
  (hre : ∀ n, ∀ x : ℝ, (G n x).im = 0) (hup : ∀ n, ∀ ζ ∈ S r, 0 < (G n ζ).im)
include hℓ hs hℓp hpos hre hup

theorem arg_tendsto₀ {x y : ℝ} (hxy : 0 ≤ x-y) (hxy' : x-y < 2*π) {z : ℕ → ℂ} {w : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 x)) (hzS : ∀ n, z n ∈ S r) (hw : Tendsto w atTop (𝓝 y)) :
    Tendsto (fun n => (1 - E (G n (z n) - G n (w n))).arg - (1 - E (z n - w n)).arg -
      ((G n (z n) - G n (w n)).re - (z n - w n).re)/2) atTop (𝓝 0) := by
  have hw' : Tendsto (fun n => (w n : ℂ)) atTop (𝓝 y) := (Complex.continuous_ofReal.tendsto y).comp hw
  have h1 := (val_tendsto hd₀ hG (ofReal_mem_T hr x) hz).sub (val_tendsto hd₀ hG (ofReal_mem_T hr y) hw')
  have h2 := hz.sub hw'
  rw [hℓ,hℓ,← Complex.ofReal_sub] at h1
  rw [← Complex.ofReal_sub] at h2
  have hr1 := (Complex.continuous_re.tendsto _).comp h1
  have hr2 := (Complex.continuous_re.tendsto _).comp h2
  rw [Complex.ofReal_re] at hr1 hr2
  have him1 : ∀ n, 0 < (G n (z n) - G n (w n)).im := fun n => by
    rw [Complex.sub_im,hre,sub_zero]; exact hup n _ (hzS n)
  have him2 : ∀ n, 0 < (z n - w n).im := fun n => by
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (hzS n).1
  rcases hxy.eq_or_lt with h0 | h0
  · obtain rfl : x = y := by linarith
    have hs1 := slope_tendsto hd hd₀ hG hr hz hw' (fun n h => by have := him2 n; rw [h] at this; simp at this)
    have hn1 : Tendsto (fun n => G n (z n) - G n (w n)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using h1,Eventually.of_forall fun n h => by
        have := him1 n; rw [h] at this; simp at this⟩
    have hn2 : Tendsto (fun n => z n - w n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using h2,Eventually.of_forall fun n h => by
        have := him2 n; rw [h] at this; simp at this⟩
    have h3 := ((quot_tendsto.comp hn1).div (quot_tendsto.comp hn2) (by simp)).mul hs1
    rw [div_self (by simp),one_mul] at h3
    have h4 := arg_sub_tendsto (fun n => E_lt (him1 n)) (fun n => E_lt (him2 n)) (hpos x).1 (hpos x).2 (h3.congr fun n => by
      have e1 : G n (z n) - G n (w n) ≠ 0 := fun h => by have := him1 n; rw [h] at this; simp at this
      have e2 : z n - (w n : ℂ) ≠ 0 := fun h => by have := him2 n; rw [h] at this; simp at this
      have e3 : 1 - E (z n - w n) ≠ 0 := fun h => by have := E_lt (him2 n); rw [h] at this; simp at this
      show ((1 - E (G n (z n) - G n (w n)))/(G n (z n) - G n (w n)))/((1 - E (z n - w n))/(z n - w n)) *
        ((G n (z n) - G n (w n))/(z n - w n)) = _
      field_simp)
    simpa using h4.sub ((hr1.sub hr2).div_const 2)
  · have hy2 : ℓ x - ℓ y < 2*π := by have := hs (show x < y+2*π by linarith); rw [hℓp] at this; linarith
    have hy1 : 0 < ℓ x - ℓ y := sub_pos.2 (hs (by linarith))
    have hA : ∀ t : ℝ, 0 < t → t < 2*π → ∀ u : ℕ → ℂ, Tendsto u atTop (𝓝 t) →
        Tendsto (fun n => (1 - E (u n)).arg) atTop (𝓝 (t/2-π/2)) := by
      intro t ht ht' u hu
      rw [← N21_1.arg_one_sub_cis ⟨ht,ht'⟩]
      have h3 : 0 < (1 - cis t).re := by
        have h4 : Real.cos t ≠ 1 := fun h => by
          obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff t).1 h
          have hk0 : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have : 0 < k := by exact_mod_cast hk0
          have : k < 1 := by exact_mod_cast hk1
          omega
        have h5 := lt_of_le_of_ne (Real.cos_le_one t) h4
        rw [Complex.sub_re,cis,Complex.exp_ofReal_mul_I_re,Complex.one_re]; linarith
      refine ((Complex.continuousAt_arg (Or.inl h3)).tendsto).comp ?_
      exact ((continuous_const.sub E_cont).tendsto (t : ℂ)).comp hu
    have h3 := ((hA _ hy1 hy2 _ h1).sub (hA _ h0 hxy' _ h2)).sub ((hr1.sub hr2).div_const 2)
    refine (h3.congr fun n => rfl).trans (le_of_eq (congrArg 𝓝 ?_))
    ring

include hp in
/-- The angle difference at the boundary. -/
theorem arg_tendsto {x y : ℝ} {z : ℕ → ℂ} {w : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 x)) (hzS : ∀ n, z n ∈ S r) (hw : Tendsto w atTop (𝓝 y)) :
    Tendsto (fun n => (1 - E (G n (z n) - G n (w n))).arg - (1 - E (z n - w n)).arg -
      ((G n (z n) - G n (w n)).re - (z n - w n).re)/2) atTop (𝓝 0) := by
  set k := ⌊(x-y)/(2*π)⌋
  have hp0 : 0 < 2*π := by positivity
  have h1 : (k : ℝ)*(2*π) ≤ x-y := (le_div_iff₀ hp0).1 (Int.floor_le _)
  have h2 : x-y < (k+1)*(2*π) := (div_lt_iff₀ hp0).1 (Int.lt_floor_add_one _)
  have hpk : ∀ n, ∀ t : ℝ, G n (t + k*(2*π) : ℝ) = G n t + k*(2*π) := fun n t => by
    have hstep : ∀ t : ℝ, G n ((t+2*π : ℝ) : ℂ) = G n t + 2*π := fun t => by
      have := hp n t (ofReal_mem_T hr t); push_cast; exact this
    induction k using Int.induction_on generalizing t with
    | zero => simp
    | succ i hi =>
      have h3 := hstep (t + (i : ℝ)*(2*π))
      have h4 := hi t
      push_cast at h3 h4 ⊢
      rw [h4] at h3
      rw [show (t : ℂ) + (i+1)*(2*π) = t + i*(2*π) + 2*π by ring,h3]; ring
    | pred i hi =>
      have h3 := hstep (t + (-(i : ℝ)-1)*(2*π))
      have h4 := hi t
      push_cast at h3 h4 ⊢
      rw [show (t : ℂ) + (-i-1)*(2*π) + 2*π = t + -i*(2*π) by ring,h4] at h3
      linear_combination -h3
  have h3 := arg_tendsto₀ hd hd₀ hG hr hℓ hs hℓp hpos hre hup (y := y + k*(2*π)) (by linarith) (by linarith) hz hzS
    (hw.add_const (k*(2*π)))
  refine h3.congr fun n => ?_
  rw [hpk n (w n)]
  have e1 : E (G n (z n) - (G n (w n) + k*(2*π))) = E (G n (z n) - G n (w n)) := by
    rw [← sub_sub]; exact E_sub_int _ k
  have e2 : E (z n - ((w n + k*(2*π) : ℝ) : ℂ)) = E (z n - w n) := by
    push_cast; rw [← sub_sub]; exact E_sub_int _ k
  have e3 : (k : ℂ)*(2*π) = ((k*(2*π) : ℝ) : ℂ) := by push_cast; ring
  rw [e1,e2,e3]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
  ring

end Seq

end IGBlueprint.Lib.N24_3Fin
