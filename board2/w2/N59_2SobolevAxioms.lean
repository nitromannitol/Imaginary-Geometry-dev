import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section
open MeasureTheory Real Complex
open scoped SchwartzMap FourierTransform ComplexInnerProductSpace
open LineDeriv
namespace IGBlueprint.Lib.N59_2

/-- Fourier multipliers for all iterated directional derivatives of a test. -/
theorem fourier_iterated_line {n : ℕ} (m : Fin n → ℂ) (f : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    (𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)) ξ =
      (∏ j : Fin n, (2*(Real.pi:ℂ)*I)*((inner ℝ ξ (m j):ℝ):ℂ))*(𝓕 f : 𝓢(ℂ,ℂ)) ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left,SchwartzMap.fourier_lineDerivOp_eq,Fin.prod_univ_succ]
    have htemp : (inner ℝ · (m 0)).HasTemperateGrowth := ((innerSL ℝ).flip (m 0)).hasTemperateGrowth
    simp only [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply htemp,Complex.real_smul,smul_eq_mul]
    rw [ih (Fin.tail m)]
    simp only [Fin.tail]
    ring

/-- Plancherel turns the directional derivative bound into an explicit polynomial weight. -/
theorem iterated_line_L2 {n : ℕ} (m : Fin n → ℂ) (f : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, ‖∂^{m} f z‖^2) =
      ∫ ξ : ℂ, (∏ j : Fin n, ((2*Real.pi)^2*(inner ℝ ξ (m j))^2)) * ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (∂^{m} f)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change ‖(𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)) ξ‖^2 = _
    rw [fourier_iterated_line,norm_mul,mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- A cubic Fourier weight controls every directional derivative of order
at most three, uniformly for unit directions. -/
theorem iterated_line_le_H3 {n : ℕ} (hn : n≤3) (m : Fin n → ℂ) (hm : ∀ j, ‖m j‖≤1)
    (f : 𝓢(ℂ,ℂ))
    (hInt : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2)) :
    (∫ z : ℂ, ‖∂^{m} f z‖^2) ≤ (2*Real.pi)^6*
      ∫ ξ : ℂ, (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
  rw [iterated_line_L2,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity)
    (hInt.const_mul _) (ae_of_all _ fun ξ => ?_)
  have hprod : (∏ j : Fin n, (2*Real.pi)^2*(inner ℝ ξ (m j))^2) ≤
      ((2*Real.pi)^2*(1+‖ξ‖^2))^n := by
    calc _ ≤ ∏ _j : Fin n, (2*Real.pi)^2*(1+‖ξ‖^2) := ?_
         _ = _ := by simp
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : |inner ℝ ξ (m j)|≤‖ξ‖ :=
      (abs_real_inner_le_norm ξ (m j)).trans (mul_le_of_le_one_right (norm_nonneg _) (hm j))
    have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 he
    rw [sq_abs] at h
    linarith
  have hbase : 1≤(2*Real.pi)^2*(1+‖ξ‖^2) := by
    apply one_le_mul_of_one_le_of_one_le
    · nlinarith [Real.pi_gt_three]
    · linarith [sq_nonneg ‖ξ‖]
  have h' := hprod.trans (pow_le_pow_right₀ hbase hn)
  have h'' : (∏ j : Fin n, (2*Real.pi)^2*(inner ℝ ξ (m j))^2) ≤
      (2*Real.pi)^6*(1+‖ξ‖^2)^3 := by
    simpa only [mul_pow,←pow_mul] using h'
  convert mul_le_mul_of_nonneg_right h'' (sq_nonneg ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖) using 1 <;> try ring


/-- A cubic isotropic multiplier is controlled by the two pure
third-order directional multipliers and the zeroth-order weight. -/
theorem cubic_weight_le (ξ : ℂ) :
    (1+‖ξ‖^2)^3 ≤ 27*(1+((2*Real.pi)^2*(inner ℝ ξ (1:ℂ))^2)^3+
      ((2*Real.pi)^2*(inner ℝ ξ I)^2)^3) := by
  have hre : inner ℝ ξ (1:ℂ)=ξ.re := by
    rw [real_inner_eq_re_inner ℂ]
    simp [Complex.inner]
  have him : inner ℝ ξ I=ξ.im := by
    rw [real_inner_eq_re_inner ℂ]
    simp [Complex.inner,mul_re]
  rw [hre,him,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  let M := max 1 (max (ξ.re^2) (ξ.im^2))
  have h1 : 1≤M := le_max_left _ _
  have hr : ξ.re^2≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hi : ξ.im^2≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 1+ (ξ.re*ξ.re+ξ.im*ξ.im)≤3*M := by nlinarith
  have h0 : 0≤1+(ξ.re*ξ.re+ξ.im*ξ.im) := by nlinarith [sq_nonneg ξ.re,sq_nonneg ξ.im]
  have hMp : M^3≤1+(ξ.re^2)^3+(ξ.im^2)^3 := by
    dsimp [M]
    rcases le_total 1 (max (ξ.re^2) (ξ.im^2)) with h|h
    · rw [max_eq_right h]
      rcases le_total (ξ.re^2) (ξ.im^2) with h'|h'
      · rw [max_eq_right h']; linarith [pow_nonneg (sq_nonneg ξ.re) 3]
      · rw [max_eq_left h']; linarith [pow_nonneg (sq_nonneg ξ.im) 3]
    · rw [max_eq_left h]; linarith [pow_nonneg (sq_nonneg ξ.re) 3,pow_nonneg (sq_nonneg ξ.im) 3]
  have hp : 1≤(2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hR := pow_le_pow_left₀ (sq_nonneg ξ.re) (le_mul_of_one_le_left (sq_nonneg ξ.re) hp) 3
  have hI := pow_le_pow_left₀ (sq_nonneg ξ.im) (le_mul_of_one_le_left (sq_nonneg ξ.im) hp) 3
  calc
    _ ≤ (3*M)^3 := pow_le_pow_left₀ h0 hM 3
    _ = 27*M^3 := by ring
    _ ≤ _ := by linarith


/-- In two real dimensions the norm of a multilinear map is bounded
by the sum of its values on the real and imaginary unit directions. -/
theorem multilinear_norm_basis_sum {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℂ) :
    ‖M‖ ≤ ∑ e : Fin n→Fin 2, ‖M (fun j => if e j=0 then 1 else I)‖ := by
  let b (j : Fin 2) : ℂ := if j=0 then 1 else I
  change ‖M‖≤∑ e : Fin n→Fin 2, ‖M (fun j => b (e j))‖
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro m
  let c (i : Fin n) (j : Fin 2) : ℝ := if j=0 then (m i).re else (m i).im
  have hm : m=fun i => ∑ j : Fin 2,c i j • b j := by
    funext i
    rw [Fin.sum_univ_two]
    simpa [c,b,Complex.real_smul] using (Complex.re_add_im (m i)).symm
  calc
    ‖M m‖ = ‖∑ e : Fin n→Fin 2,(∏ j,c j (e j)) • M (fun j => b (e j))‖ := by
      rw [hm,M.map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      rw [M.map_smul_univ]
    _ ≤ ∑ e : Fin n→Fin 2, ‖(∏ j,c j (e j)) • M (fun j => b (e j))‖ := norm_sum_le _ _
    _ ≤ ∑ e : Fin n→Fin 2, (∏ j,‖m j‖)*‖M (fun j => b (e j))‖ := by
      apply Finset.sum_le_sum
      intro e he
      rw [norm_smul,norm_prod]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      rw [Real.norm_eq_abs]
      by_cases h : e j=0
      · simpa [c,h] using abs_re_le_norm (m j)
      · simpa [c,h] using abs_im_le_norm (m j)
    _ = _ := by rw [mul_comm,Finset.mul_sum]


/-- Every directional Fourier weight is integrable by Schwartz decay. -/
theorem iterated_line_weight_integrable {n : ℕ} (m : Fin n → ℂ) (f : 𝓢(ℂ,ℂ)) :
    Integrable (fun ξ : ℂ => (∏ j : Fin n, ((2*Real.pi)^2*(inner ℝ ξ (m j))^2)) * ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2) := by
  have h := ((𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)).memLp 2).integrable_norm_pow (by decide : (2:ℕ)≠0)
  refine h.congr (ae_of_all _ fun ξ => ?_)
  change ‖(𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)) ξ‖^2 = _
  rw [fourier_iterated_line,norm_mul,mul_pow,norm_prod,←Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem cubic_weight_integral_le (f : 𝓢(ℂ,ℂ)) :
    (∫ ξ : ℂ, (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2) ≤ 27 *
      ((∫ ξ : ℂ, ‖f ξ‖^2) +
      (∫ ξ : ℂ, ‖∂^{fun _ : Fin 3 => (1:ℂ)} f ξ‖^2) +
      (∫ ξ : ℂ, ‖∂^{fun _ : Fin 3 => I} f ξ‖^2)) := by
  let w (ξ : ℂ) := ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2
  let r (ξ : ℂ) := ((2*Real.pi)^2*(inner ℝ ξ (1:ℂ))^2)^3*w ξ
  let i (ξ : ℂ) := ((2*Real.pi)^2*(inner ℝ ξ I)^2)^3*w ξ
  have hw : Integrable w := ((𝓕 f : 𝓢(ℂ,ℂ)).memLp 2).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hr : Integrable r := by simpa [r,w] using iterated_line_weight_integrable (fun _ : Fin 3 => (1:ℂ)) f
  have hi : Integrable i := by simpa [i,w] using iterated_line_weight_integrable (fun _ : Fin 3 => I) f
  rw [←SchwartzMap.integral_norm_sq_fourier f,iterated_line_L2,iterated_line_L2]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _ ≤ 27*((∫ ξ,w ξ)+(∫ ξ,r ξ)+(∫ ξ,i ξ))
  have he : (∫ ξ : ℂ,w ξ+r ξ+i ξ)=(∫ ξ,w ξ)+(∫ ξ,r ξ)+(∫ ξ,i ξ) := by
    calc
      _ = (∫ ξ,w ξ+r ξ)+(∫ ξ,i ξ) := integral_add (hw.add hr) hi
      _ = _ := congrArg (fun a => a+(∫ ξ,i ξ)) (integral_add hw hr)
  rw [←he,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) (((hw.add hr).add hi).const_mul 27)
     (ae_of_all _ fun ξ => ?_)
  have h := mul_le_mul_of_nonneg_right (cubic_weight_le ξ) (sq_nonneg ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖)
  convert h using 1 <;> dsimp [w,r,i] <;> ring


/-- The integrated operator norm of each derivative of order at most three
is controlled by the same Fourier weight, using the finite basis. -/
theorem iterated_fderiv_le_H3 {n : ℕ} (hn : n≤3) (f : 𝓢(ℂ,ℂ))
    (hInt : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2)) :
    (∫ z : ℂ, ‖iteratedFDeriv ℝ n f z‖^2) ≤ (2:ℝ)^(2*n)*(2*Real.pi)^6*
      ∫ ξ : ℂ, (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
  let m (e : Fin n→Fin 2) (j : Fin n) : ℂ := if e j=0 then 1 else I
  let G (e : Fin n→Fin 2) (z : ℂ) := ‖∂^{m e} f z‖^2
  have hG (e : Fin n→Fin 2) : Integrable (G e) :=
    ((∂^{m e} f).memLp 2).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hpoint (z : ℂ) : ‖iteratedFDeriv ℝ n f z‖^2 ≤ (2:ℝ)^n*∑ e,G e z := by
    have h := multilinear_norm_basis_sum (iteratedFDeriv ℝ n f z)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n→Fin 2))
      (fun e => ‖iteratedFDeriv ℝ n f z (m e)‖) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hcs
    simp only [G,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    exact h'.trans (by simpa only [mul_comm] using hcs)
  have hsum : Integrable (fun z => ∑ e,G e z) := integrable_finsetSum _ (fun e _ => hG e)
  calc
    _ ≤ ∫ z,(2:ℝ)^n*∑ e,G e z := integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (hsum.const_mul _) (ae_of_all _ hpoint)
    _ = (2:ℝ)^n*∑ e,∫ z,G e z := by rw [integral_const_mul,integral_finsetSum _ (fun e _ => hG e)]
    _ ≤ (2:ℝ)^n*∑ _e : Fin n→Fin 2,(2*Real.pi)^6*∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun e _ => iterated_line_le_H3 hn (m e) (fun j => by by_cases he : e j=0 <;> simp [m,he]) f hInt
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [show 2*n=n+n by omega,pow_add]
      ring

end IGBlueprint.Lib.N59_2
#print axioms IGBlueprint.Lib.N59_2.fourier_iterated_line
#print axioms IGBlueprint.Lib.N59_2.iterated_line_L2
#print axioms IGBlueprint.Lib.N59_2.iterated_line_le_H3
#print axioms IGBlueprint.Lib.N59_2.cubic_weight_le
#print axioms IGBlueprint.Lib.N59_2.multilinear_norm_basis_sum
#print axioms IGBlueprint.Lib.N59_2.iterated_line_weight_integrable
#print axioms IGBlueprint.Lib.N59_2.cubic_weight_integral_le
#print axioms IGBlueprint.Lib.N59_2.iterated_fderiv_le_H3
