import IGBlueprint.Lib.N25_6CutoffSmooth

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper ConformalImage

/-- The compact inner cap is uniformly separated from low strips over
the exterior real rays of every strictly wider interval. -/
theorem cap_exterior_strips {B : Cap} (hB : B.valid) {l r : ℝ}
    (hl : l<B.l) (hr : B.r<r) :
    ∃ ε>0,∀ z∈closure (points B.inside),(z.re<l∨r<z.re)→ε≤z.im := by
  let K := closure (points B.inside)
  let A : Set ℂ := {z : ℂ | z.im=0∧(z.re≤l∨r≤z.re)}
  have hA : IsClosed A := (isClosed_eq continuous_im continuous_const).inter
    ((isClosed_le continuous_re continuous_const).union (isClosed_le continuous_const continuous_re))
  have hKA : Disjoint K A := by
    refine Set.disjoint_left.2 fun z hz hzA=>?_
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzA.1)
    have hflat := N4_1.cap_real_mem_flat_of_closure hB (he ▸ hz)
    rcases hzA.2 with h|h
    · exact (not_le_of_gt (h.trans_lt hl)) hflat.1
    · exact (not_le_of_gt (hr.trans_le h)) hflat.2
  obtain ⟨ε,hε,hD⟩ := hKA.exists_thickenings (N4_1.isCompact_closure_cap hB) hA
  refine ⟨ε,hε,fun z hz hside=>?_⟩
  by_contra! hlt
  have him := cap_closure_Hbar hB hz
  have hreal : (z.re:ℂ)∈A := ⟨by simp,hside.elim (fun h=>Or.inl h.le) (fun h=>Or.inr h.le)⟩
  have hdist : z∈thickening ε A := by
    refine mem_thickening_iff.2 ⟨z.re,hreal,?_⟩
    rw [dist_eq_norm,show z-(z.re:ℂ)=(z.im:ℂ)*I by apply Complex.ext <;> simp,
      norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (show 0≤z.im from him)]
    exact hlt
  exact Set.disjoint_left.1 hD (self_subset_thickening hε K hz) hdist

/-- The normalized lower-target logarithm is principal globally on
the surviving half-plane, using only one far normalization point. -/
theorem lower_log_of_mapOut {E : Set ℂ} (hE : IsHPHull E) {k : ℂ→ℂ}
    (hk : IsMapOut E k) {a : ℂ} (ha : a∈H\E)
    {R : ℝ} (hER : E⊆closedBall (0:ℂ) R)
    {T : ℝ} {L : ℂ→ℂ} (hLc : ContinuousOn L (H\E))
    (hLe : ∀ z∈H\E,Complex.exp (L z)=(k z-star (k a))/(z-star a))
    (hFar : EqOn L (fun z=>Complex.log ((reflectMapOut k z-star (k a))/(z-star a)))
      (H\closedBall (0:ℂ) T)) :
    EqOn L (fun z=>lowerTargetLog (k a) (k z)-lowerTargetLog a z) (H\E) := by
  let z₀ : ℂ := ((|R|+|T|+1:ℝ):ℂ)*I
  have hzHp : z₀∈H := by
    change 0<z₀.im
    simp [z₀,Complex.mul_im]
    positivity
  have hzn : ‖z₀‖=|R|+|T|+1 := by
    simp only [z₀,norm_mul,Complex.norm_I,mul_one]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hzD : z₀∈H\E := ⟨hzHp,fun he=>by linarith [mem_closedBall_zero_iff.1 (hER he),le_abs_self R,abs_nonneg T]⟩
  have hzT : z₀∈H\closedBall (0:ℂ) T := ⟨hzHp,fun he=>by linarith [mem_closedBall_zero_iff.1 he,le_abs_self T,abs_nonneg R]⟩
  exact lower_difference_globally hE.isConnected.isPreconnected diff_subset hk.1.1.continuousOn
    hk.1.2.mapsTo ha.1 (hk.1.2.mapsTo ha) hLc hLe hzD
    (by rw [hFar hzT]; simp only [reflectMapOut_of_pos k hzHp])

/-- Principal branch formulas for both normalized logarithms give the
literal difference of the current and initial target corrections. -/
theorem diffExt_principal_formula {k : ℂ→ℂ} {a z : ℂ}
    (ha : 0<a.im) (hz : 0<z.im) (hkz : 0<(k z).im)
    (hlow : z.im<a.im) (hklow : (k z).im<(k a).im)
    {d : ℝ} {L₁ L₂ : ℂ} {u b : ℝ}
    (h₁ : L₁=Complex.log (I*(k z-k a))-Complex.log (I*(z-a)))
    (h₂ : L₂=lowerTargetLog (k a) (k z)-lowerTargetLog a z)
    (hd : d=u*(L₁.im+L₂.im)+b*(L₁.re-L₂.re)) :
    d=targetDiff u b (k a) (k z)-targetDiff u b a z := by
  have ha' : 0<(k a).im := hkz.trans hklow
  have hn₁ : ‖k z-k a‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;linarith)
  have hn₂ : ‖k z-star (k a)‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;simp at he;linarith)
  have hn₃ : ‖z-a‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;linarith)
  have hn₄ : ‖z-star a‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
    have he:=congrArg Complex.im h;simp at he;linarith)
  rw [hd,h₁,h₂]
  unfold targetDiff lowerTargetLog
  simp only [Complex.sub_im,Complex.sub_re,Complex.log_im,Complex.log_re,norm_mul,Complex.norm_I,norm_neg,one_mul]
  rw [Real.log_div hn₁ hn₂,Real.log_div hn₃ hn₄]
  ring

end IGBlueprint.Lib.N25_6
