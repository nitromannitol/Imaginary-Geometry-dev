import IGBlueprint.Lib.N59_2VerticalChart
import IGBlueprint.Lib.N59_2SobolevFourier

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The apparent inverse-height singularity in a rescaled holomorphic
chart is removed by the vanishing of its pure horizontal imaginary
derivatives at the real interval. -/
theorem rescaled_chart_derivative_bound {F : ℂ→ℂ} {r M : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hM : 0≤M) (z : ℂ) (n : ℕ)
    (hF : ContDiffAt ℂ n F (verticalScale r hr.ne' z))
    (hA : ‖iteratedDeriv n F (verticalScale r hr.ne' z)‖≤M)
    (hIm : |(iteratedDeriv n F (verticalScale r hr.ne' z)).im|≤r*M*|z.im|) :
    ‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z‖≤
      (2:ℝ)^n*M*(1+|z.im|) := by
  let a := iteratedDeriv n F (verticalScale r hr.ne' z)
  let m (e : Fin n→Fin 2) (j : Fin n) : ℂ := if e j=0 then 1 else I
  let C := M*(1+|z.im|)
  have hb (e : Fin n→Fin 2) :
      ‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z (m e)‖≤C := by
    rw [rescaled_chart_derivative hr.ne' z n hF]
    change ‖verticalScale r⁻¹ (inv_ne_zero hr.ne') ((∏ j,verticalScale r hr.ne' (m e j))*a)‖≤C
    by_cases he : ∀ j,e j=0
    · have hp : (∏ j,verticalScale r hr.ne' (m e j))=1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp [m,he j,verticalScale]
      rw [hp,one_mul]
      have hEq : verticalScale r⁻¹ (inv_ne_zero hr.ne') a=(a.re:ℂ)+(r⁻¹*a.im:ℝ)*I := by
        apply Complex.ext <;> simp
      rw [hEq]
      have hh := norm_add_le (a.re:ℂ) ((r⁻¹*a.im:ℝ)*I)
      rw [norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.2 hr)] at hh
      have him := mul_le_mul_of_nonneg_left hIm (by positivity : 0≤r⁻¹)
      have him' : r⁻¹*|a.im|≤M*|z.im| := by
        simpa only [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] using him
      exact hh.trans (by change |a.re|+r⁻¹*|a.im|≤M*(1+|z.im|); nlinarith [(abs_re_le_norm a).trans hA])
    · push_neg at he
      obtain ⟨j₀,hj₀⟩ := he
      have hj (j : Fin n) : ‖verticalScale r hr.ne' (m e j)‖≤1 := by
        by_cases hj : e j=0
        · simp [m,hj,verticalScale]
        · simpa [m,hj,verticalScale,abs_of_pos hr] using hr1
      have hp : ‖∏ j,verticalScale r hr.ne' (m e j)‖≤r := by
        rw [norm_prod,←Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
        have h1 : (∏ j ∈ Finset.univ.erase j₀,‖verticalScale r hr.ne' (m e j)‖)≤1 :=
          Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hj j)
        have h2 : ‖verticalScale r hr.ne' (m e j₀)‖=r := by simp [m,hj₀,verticalScale,abs_of_pos hr]
        rw [h2]
        exact mul_le_of_le_one_left hr.le h1
      have h := verticalScale_inv_norm_le hr hr1 ((∏ j,verticalScale r hr.ne' (m e j))*a)
      rw [norm_mul] at h
      have hb := mul_le_mul_of_nonneg_left (mul_le_mul hp hA (norm_nonneg _) hr.le) (by positivity : 0≤r⁻¹)
      have hbound : r⁻¹*(r*M)=M := by field_simp [hr.ne']
      rw [hbound] at hb
      exact h.trans (hb.trans (by dsimp [C]; nlinarith [mul_nonneg hM (abs_nonneg z.im)]))
  calc
    _ ≤ ∑ e : Fin n→Fin 2,‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.ne') (F (verticalScale r hr.ne' w))) z (m e)‖ :=
      multilinear_norm_basis_sum _
    _ ≤ ∑ _e : Fin n→Fin 2,C := Finset.sum_le_sum fun e _ => hb e
    _ = _ := by
      simp [C,Finset.sum_const,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end IGBlueprint.Lib.N59_2
