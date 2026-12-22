import IGBlueprint.Lib.N24_3AnchoredLogLimit
import IGBlueprint.Lib.N24_3CombinedLogExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- The actual real arguments on the closed collar converge from
one interior calibration point and uniform convergence of their
complex phases. The integer turn is included in the conclusion. -/
theorem anchored_argument_moving_limit {K : Set ℂ} (hc : IsCompact K)
    (hconn : IsPreconnected K) {w : ℂ} (hw : w∈K)
    {E : ℕ→ℂ→ℂ} {E₀ : ℂ→ℂ} {b : ℕ→ℂ→ℝ} {b₀ : ℂ→ℝ}
    (hE : ∀ n,ContinuousOn (E n) K) (hE₀ : ContinuousOn E₀ K)
    (hb : ∀ n,ContinuousOn (b n) K) (hb₀ : ContinuousOn b₀ K)
    (hArg : ∀ n z,z∈K→ ArgOf (b n z) (E n z))
    (hArg₀ : ∀ z∈K,ArgOf (b₀ z) (E₀ z))
    (hlim : TendstoUniformlyOn E E₀ atTop K)
    (hanchor : Tendsto (fun n=>b n w) atTop (𝓝 (b₀ w)))
    {z : ℕ→ℂ} {z₀ : ℂ} (hz : ∀ᶠ n in atTop,z n∈K) (hz₀ : z₀∈K)
    (hzlim : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n=>b n (z n)) atTop (𝓝 (b₀ z₀)) := by
  let lift (f : ℂ→ℂ) (a : ℂ→ℝ) (v : ℂ) : ℂ :=
    (Real.log ‖f v‖:ℂ)+(a v:ℂ)*Complex.I
  have hLift (f : ℂ→ℂ) (a : ℂ→ℝ) (hf : ContinuousOn f K) (ha : ContinuousOn a K)
      (harg : ∀ v∈K,ArgOf (a v) (f v)) :
      ContinuousOn (lift f a) K ∧ ∀ v∈K,Complex.exp (lift f a v)=f v := by
    refine ⟨(Complex.continuous_ofReal.comp_continuousOn
      ((continuous_norm.comp_continuousOn hf).log (fun v hv=>norm_ne_zero_iff.2 (harg v hv).1))).add
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul continuousOn_const),?_⟩
    intro v hv
    dsimp [lift]
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.2 (harg v hv).1)]
    exact (harg v hv).2.symm
  have hEw := hlim.tendsto_at hw
  have hnorm := hEw.norm
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.2 (hArg₀ w hw).1)).tendsto.comp hnorm
  have ha : Tendsto (fun n=>lift (E n) (b n) w) atTop (𝓝 (lift E₀ b₀ w)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlog).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hanchor).mul_const Complex.I)
  have h := anchored_log_moving_limit hc hconn hw
    (fun n=>(hLift _ _ (hE n) (hb n) (hArg n)).1) (hLift _ _ hE₀ hb₀ hArg₀).1
    (fun n=>(hLift _ _ (hE n) (hb n) (hArg n)).2) (hLift _ _ hE₀ hb₀ hArg₀).2
    hlim ha hz hz₀ hzlim
  simpa only [lift,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp h

/-- The regular phase of a reflected reciprocal transition is
continuous through the circle. Positive oriented stretch identifies
its lifted boundary angle even if the two separate exterior
logarithms diverge at the physical access. -/
theorem combined_phase_boundary {A : ℂ→ℂ} {q : ℂ} {b : ℝ}
    (hq : ‖q‖=1) (hAq : ‖A q‖=1)
    {d : ℝ} (hd : 0< d) (hder : deriv A q=(d:ℂ)*(A q/q))
    (hArg : ArgOf b ((A q/q)^2/deriv A q)) :
    cis b=A q/q := by
  have hq0 : q≠0 := norm_pos_iff.1 (by rw [hq];norm_num)
  have hA0 : A q≠0 := norm_pos_iff.1 (by rw [hAq];norm_num)
  have hd0 : (d:ℂ)≠0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hquot : (A q/q)^2/deriv A q=(d:ℂ)⁻¹*(A q/q) := by
    rw [hder]
    field_simp [hq0,hA0,hd0]
  have h := hArg.2
  rw [hquot,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,norm_div,hAq,hq,div_one,mul_one,
    Complex.ofReal_inv] at h
  exact (mul_left_cancel₀ (inv_ne_zero hd0) h).symm

end IGBlueprint.Lib.N24_3
