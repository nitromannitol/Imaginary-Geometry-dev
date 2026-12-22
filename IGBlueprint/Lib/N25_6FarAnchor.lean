import IGBlueprint.Lib.N25_6DiffBranch
import IGBlueprint.Lib.N24_1HarmonicDiff

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper ConformalImage

/-- A distant fixed disk close to the real axis avoids every hull in a
uniform bounding ball and both the old and moving target cuts. Its
height can be made smaller than any positive target clearance. -/
theorem exists_far_anchor {R δ : ℝ} (hR : 0<R) (hδ : 0<δ) :
    ∃ z₀ : ℂ,∃ ε>0,∀ z∈ball z₀ ε,0<z.im ∧ z.im<δ ∧ R<‖z‖ := by
  let d := min (δ/4) (1/2)
  have hd : 0<d := lt_min (by positivity) (by norm_num)
  let z₀ : ℂ := ((R+2:ℝ):ℂ)+(d:ℂ)*I
  have hzRe : z₀.re=R+2 := by simp [z₀,Complex.mul_re]
  have hzIm : z₀.im=d := by simp [z₀,Complex.mul_im]
  refine ⟨z₀,d/2,half_pos hd,fun z hz=>?_⟩
  have hdist : ‖z-z₀‖<d/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
  have hIm := (Complex.abs_im_le_norm (z-z₀)).trans_lt hdist
  have hRe := (Complex.abs_re_le_norm (z-z₀)).trans_lt hdist
  rw [Complex.sub_im,hzIm,abs_lt] at hIm
  rw [Complex.sub_re,hzRe,abs_lt] at hRe
  exact ⟨by linarith [hIm.1],by linarith [hIm.2,min_le_left (δ/4) (1/2)],
    (show R<z.re by linarith [hRe.1,min_le_right (δ/4) (1/2)]).trans_le (Complex.re_le_norm _)⟩

/-- At a distant low anchor the two normalized divided-difference
logs have the exact principal target formula in both coordinates.
No assumption on the height or diameter of the actual compact cap. -/
theorem diffExt_far_anchor {W : ℝ→ℝ} {s R : ℝ} {a : ℂ} (ha : 0<a.im)
    {L₁ L₂ : ℂ→ℂ} {d : ℂ→ℝ} {u b : ℝ}
    (hL₁ : EqOn L₁ (fun z=>Complex.log ((reflectMapOut (fun z=>fwdMap W s z+W s) z-
      (fwdMap W s a+W s))/(z-a))) (H\closedBall (0:ℂ) R))
    (hL₂ : EqOn L₂ (fun z=>Complex.log ((reflectMapOut (fun z=>fwdMap W s z+W s) z-
      star (fwdMap W s a+W s))/(z-star a))) (H\closedBall (0:ℂ) R))
    (hd : ∀ z∈H\fwdHull W s,d z=u*((L₁ z).im+(L₂ z).im)+b*((L₁ z).re-(L₂ z).re))
    {z : ℂ} (hz : z∈H\fwdHull W s) (hFar : R<‖z‖)
    (hLow : z.im<a.im) (hkLow : (fwdMap W s z).im<(fwdMap W s a).im)
    (hkPos : 0<(fwdMap W s z).im) :
    d z=targetDiff u b (fwdMap W s a+W s) (fwdMap W s z+W s)-targetDiff u b a z := by
  let k (w : ℂ) := fwdMap W s w+W s
  let a' := k a
  have hk : 0<(k z).im := by simpa [k] using hkPos
  have ha' : 0<a'.im := by have h := hkLow; simp [k,a'] at hk ⊢;linarith
  have hzFar : z∈H\closedBall (0:ℂ) R := ⟨hz.1,by simpa [mem_closedBall_zero_iff,not_le] using hFar⟩
  have hu₁ : 0<(I*(k z-a')).re := by simp [Complex.mul_re,k,a'];linarith
  have hv₁ : 0<(I*(z-a)).re := by simp [Complex.mul_re];linarith
  have hu₂ : 0<(-I*(k z-star a')).re := by simp [Complex.mul_re];linarith
  have hv₂ : 0<(-I*(z-star a)).re := by simp [Complex.mul_re];linarith [show 0<z.im from hz.1]
  have he₁ : (k z-a')/(z-a)=(I*(k z-a'))/(I*(z-a)) := (mul_div_mul_left _ _ Complex.I_ne_zero).symm
  have he₂ : (k z-star a')/(z-star a)=(-I*(k z-star a'))/(-I*(z-star a)) :=
    (mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero)).symm
  have h₁ := hL₁ hzFar
  have h₂ := hL₂ hzFar
  change L₁ z=Complex.log ((reflectMapOut k z-a')/(z-a)) at h₁
  change L₂ z=Complex.log ((reflectMapOut k z-star a')/(z-star a)) at h₂
  rw [reflectMapOut_of_pos k hz.1,he₁,log_div_of_re_pos hu₁ hv₁] at h₁
  rw [reflectMapOut_of_pos k hz.1,he₂,log_div_of_re_pos hu₂ hv₂] at h₂
  have hn₁ : ‖k z-a'‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h; dsimp [k,a'] at he; simp at he;linarith)
  have hn₂ : ‖k z-star a'‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;simp at he;linarith)
  have hn₃ : ‖z-a‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;linarith)
  have hn₄ : ‖z-star a‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;simp at he;linarith [show 0<z.im from hz.1])
  rw [hd _ hz,h₁,h₂]
  change _=targetDiff u b a' (k z)-targetDiff u b a z
  unfold targetDiff
  simp only [Complex.sub_im,Complex.sub_re,Complex.log_im,Complex.log_re,norm_mul,Complex.norm_I,norm_neg,one_mul]
  rw [Real.log_div hn₁ hn₂,Real.log_div hn₃ hn₄]
  ring

end IGBlueprint.Lib.N25_6
