import IGBlueprint.Lib.N21_2EarlyScale
import IGBlueprint.Lib.N21_3Green2

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

/-- Exterior Green kernel in reciprocal physical coordinates. The
uniform error of its logarithmic singularity vanishes even when the
two points approach each other. -/
theorem earlyGreen_uniform {e : PlaneRay} (he : e.generated) (M : ℝ) (hM : 0≤M) :
    ∀ ε>0,∀ᶠ s : ℝ in atBot,∀ u v : ℂ,‖u‖≤M → ‖v‖≤M → u≠v →
      |green2 (cInv e s u) (cInv e s v)+s+Real.log ‖u-v‖|<ε := by
  intro ε hε
  have hlog : ContinuousAt Real.log (1:ℝ) := Real.continuousAt_log one_ne_zero
  obtain ⟨δ,hδ,hδL⟩ := Metric.continuousAt_iff.1 hlog (ε/2) (by linarith)
  have hrestrict : ∀ᶠ s : ℝ in atBot,M≤Real.exp (-s)/16 := by
    have h := (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const (by norm_num : (0:ℝ)<16)
    exact h.eventually_ge_atTop M
  have hsmall : Tendsto (fun s : ℝ=>8*N4_5U.kC*Real.exp s*M) atBot (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((Real.tendsto_exp_atBot.const_mul (8*N4_5U.kC)).mul_const M)
  have htiny : ∀ᶠ s : ℝ in atBot,8*N4_5U.kC*Real.exp s*M<min δ 1 :=
    hsmall.eventually (gt_mem_nhds (lt_min hδ one_pos))
  have hnumT : Tendsto (fun s : ℝ=>(Real.exp s*(2*M))^2) atBot (𝓝 0) := by
    simpa only [zero_mul,zero_pow (by decide : (2:ℕ)≠0)] using (Real.tendsto_exp_atBot.mul_const (2*M)).pow 2
  have hnum := hnumT.eventually (gt_mem_nhds hδ)
  filter_upwards [hrestrict,htiny,hnum] with s hs hsm hnu
  intro u v hu hv huv
  have hscale (w : ℂ) (hw : ‖w‖≤M) : cInv e s w=(Real.exp s:ℂ)*earlyScale e s w := by
    unfold earlyScale
    rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hbound (w : ℂ) (hw : ‖w‖≤M) : ‖earlyScale e s w‖≤2*M := by
    have h := earlyScale_value_bound he s (hw.trans hs)
    have hh : 8*N4_5U.kC*Real.exp s*‖w‖^2≤M := by
      have hK : 0≤8*N4_5U.kC*Real.exp s := by have := N4_5U.kC_pos;positivity
      have h1 : 8*N4_5U.kC*Real.exp s*‖w‖≤1 :=
        (mul_le_mul_of_nonneg_left hw hK).trans ((lt_min_iff.1 hsm).2.le)
      nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg w)]
    have htri := norm_add_le (earlyScale e s w-w) w
    rw [sub_add_cancel] at htri
    linarith
  have hJ (w : ℂ) (hw : ‖w‖≤M) : ‖cInv e s w‖≤Real.exp s*(2*M) := by
    rw [hscale w hw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound w hw) (Real.exp_pos _).le
  have hnumdist : dist ‖1-cInv e s u*star (cInv e s v)‖ 1<δ := by
    rw [← norm_one (α:=ℂ)]
    have h := dist_norm_norm_le (1-cInv e s u*star (cInv e s v)) 1
    rw [dist_eq_norm,show (1-cInv e s u*star (cInv e s v)) - 1=-(cInv e s u*star (cInv e s v)) by ring,norm_neg,norm_mul,norm_star] at h
    exact h.trans_lt ((mul_le_mul (hJ u hu) (hJ v hv) (norm_nonneg _) (by positivity)).trans_lt (by simpa only [pow_two] using hnu))
  have hnumLog := hδL hnumdist
  rw [Real.log_one,Real.dist_eq,sub_zero] at hnumLog
  have hdist := earlyScale_difference_bound he s hu hv hs
  have hn : 0<‖u-v‖ := norm_pos_iff.2 (sub_ne_zero.mpr huv)
  let A := earlyScale e s u-earlyScale e s v
  have hratio : dist (‖A‖/‖u-v‖) 1<min δ 1 := by
    have hh := dist_norm_norm_le A (u-v)
    rw [dist_eq_norm] at hh
    have h' : |‖A‖-‖u-v‖|≤8*N4_5U.kC*Real.exp s*M*‖u-v‖ := hh.trans hdist
    rw [Real.dist_eq,show ‖A‖/‖u-v‖-1=(‖A‖-‖u-v‖)/‖u-v‖ by field_simp [hn.ne'],abs_div,abs_of_pos hn]
    exact (div_le_iff₀ hn).2 h' |>.trans_lt hsm
  have hdenLog := hδL (hratio.trans_le (min_le_left _ _))
  rw [Real.dist_eq,Real.log_one,sub_zero] at hdenLog
  have hA : ‖A‖≠0 := by
    intro hz
    rw [hz,zero_div,Real.dist_eq,zero_sub,abs_neg,abs_one] at hratio
    exact (not_lt_of_ge (min_le_right _ _)) hratio
  have hden : Real.log ‖cInv e s u-cInv e s v‖=s+Real.log ‖u-v‖+Real.log (‖A‖/‖u-v‖) := by
    rw [hscale u hu,hscale v hv,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_ne_zero _) hA,Real.log_exp]
    rw [Real.log_div hA hn.ne']
    ring
  unfold green2
  rw [hden]
  have heq : Real.log ‖1-cInv e s u*star (cInv e s v)‖-(s+Real.log ‖u-v‖+Real.log (‖A‖/‖u-v‖))+s+Real.log ‖u-v‖ =
      Real.log ‖1-cInv e s u*star (cInv e s v)‖-Real.log (‖A‖/‖u-v‖) := by ring
  rw [heq]
  exact (abs_sub _ _).trans_lt (by linarith)

end IGBlueprint.Lib.N21_2
