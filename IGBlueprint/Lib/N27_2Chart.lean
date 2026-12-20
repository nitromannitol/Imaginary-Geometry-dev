import IGBlueprint.Lib.N27_2Slit
import IGBlueprint.Meetings

/-! Exponential coordinates on the increasing bank of a slit uniformization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace IGBlueprint.Lib.N27_2

def diskParam (c : ℝ) (z : ℂ) := Complex.exp (((c : ℂ)+z)*Complex.I)

lemma diskParam_real (c u : ℝ) : diskParam c u = cis (c+u) := by
  simp [diskParam,cis]

lemma norm_param (c : ℝ) (z : ℂ) : ‖diskParam c z‖ = Real.exp (-z.im) := by
  simp [diskParam,Complex.norm_exp]

lemma param_inj {c : ℝ} {z w : ℂ} (hz : |z.re| < π) (hw : |w.re| < π)
    (he : diskParam c z = diskParam c w) : z = w := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him := congrArg Complex.im hn
  simp at him
  have hn0 : n = 0 := by
    have h1 := abs_lt.mp hz
    have h2 := abs_lt.mp hw
    by_contra hn'
    rcases lt_or_gt_of_ne hn' with h|h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_pos,h1.1,h2.2,h1.2,h2.1]
    · have : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_pos,h1.1,h2.2,h1.2,h2.1]
  rw [hn0] at hn
  simp at hn
  exact hn

theorem chart {p : ℝ → ℂ} {d : ℝ} (hd : 0 < d)
    (hc : ContinuousOn p (Icc (-d) d)) (hi : InjOn p (Icc (-d) d)) :
    ∃ (r : ℝ) (φ : ℂ → ℂ) (g : ℝ → ℝ),
      0 < r ∧ ContinuousOn φ (closure (halfDisk r)) ∧ InjOn φ (closure (halfDisk r)) ∧
      DifferentiableOn ℂ φ (halfDisk r) ∧ Continuous g ∧ g 0 = 0 ∧
      StrictMonoOn g (Icc (-r) r) ∧ ∀ x : ℝ, φ x = p (g x) := by
  obtain ⟨f,g,c,hf,cg,hg,hfg,hg0,J,hJ,hm⟩ := slit_chart hd hc hi
  let B := {z : ℂ | 0 ≤ z.im}
  let φ := fun z => f (pt (diskParam c z))
  have dP : Differentiable ℂ (diskParam c) := by unfold diskParam; fun_prop
  have hb (z : ℂ) (hz : z ∈ B) : pt (diskParam c z) ∈ closure disc := by
    have hd' : diskParam c z ∈ closure D := by
      rw [N74_1Full.closure_D,mem_closedBall_zero_iff,norm_param,Real.exp_le_one_iff]
      exact neg_nonpos.mpr hz
    exact (OnePoint.continuous_coe.continuousOn (s := closure D)).image_closure (mem_image_of_mem pt hd')
  have hφ : ContinuousOn φ B := hf.2.comp
    (OnePoint.continuous_coe.comp dP.continuous).continuousOn hb
  have hb0 : (0 : ℂ) ∈ B := by change (0:ℝ) ≤ (0:ℂ).im; simp
  have hreal (x : ℝ) : φ x = pt (p (g (c+x))) := by
    unfold φ; rw [diskParam_real]; exact hfg _
  have hn0 : φ 0 ≠ pole := by
    simpa only [Complex.ofReal_zero,pole] using
      (hreal 0).trans_ne (OnePoint.coe_ne_infty _)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hφ 0 hb0).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hn0))
  have ht : ∀ᶠ z : ℂ in 𝓝 0, z ∈ V ∧ c+z.re ∈ J ∧ |z.re| < π := by
    have hc' : Continuous (fun z : ℂ => c+z.re) := by fun_prop
    have ha : Continuous (fun z : ℂ => |z.re|) := by fun_prop
    exact (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ V from hV).and
      (((hc'.tendsto 0).eventually (show ∀ᶠ u in 𝓝 (c+(0:ℂ).re), u ∈ J by simpa using hJ)).and
      ((ha.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.pi_pos))))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  let K := closure (halfDisk (r/2))
  have small {z : ℂ} (hz : z ∈ K) : z ∈ V ∧ c+z.re ∈ J ∧ |z.re| < π := by
    have hz' : z ∈ closedBall (0 : ℂ) (r/2) :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hz
    exact hs (closedBall_subset_ball (by linarith : r/2 < r) hz')
  have kb : K ⊆ B :=
    closure_minimal (fun z hz => (show 0 < z.im from hz.1).le) (isClosed_le continuous_const Complex.continuous_im)
  have hn {z : ℂ} (hz : z ∈ K) : φ z ≠ pole := hsub ⟨(small hz).1,kb hz⟩
  have inD {z : ℂ} (hz : 0 < z.im) : pt (diskParam c z) ∈ disc := by
    apply mem_image_of_mem
    rw [D,mem_ball_zero_iff,norm_param,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz
  have realEq {z : ℂ} (hz : z.im = 0) : φ z = pt (p (g (c+z.re))) := by
    have h0 : (z.re : ℂ) = z := Complex.ext rfl hz.symm
    exact (congrArg φ h0.symm).trans (hreal _)
  have outside {z : ℂ} (hz : z.im = 0) : φ z ∈ (pt ∘ p) '' Icc (-d) d :=
    ⟨_,hg _,(realEq hz).symm⟩
  have inside {z : ℂ} (hz : 0 < z.im) : φ z ∉ (pt ∘ p) '' Icc (-d) d :=
    hf.1.2.2.1.mapsTo (inD hz)
  refine ⟨r/2,value ∘ φ,fun x => g (c+x),half_pos hr,?_,?_,?_,cg.comp (by fun_prop),
    by simpa using hg0,?_,fun x => congrArg value (hreal x)⟩
  · intro z hz
    have cv : ContinuousAt value (φ z) := by
      rw [← N74_1Full.pt_value (hn hz)]
      exact SphereRiemann.continuousAt_value _
    exact cv.comp_continuousWithinAt (hφ.mono kb z hz)
  · intro z hz w hw he
    have he' : φ z = φ w := (N74_1Full.pt_value (hn hz)).symm.trans
      ((congrArg pt he).trans (N74_1Full.pt_value (hn hw)))
    rcases (show 0 ≤ z.im from kb hz).eq_or_lt with hzi|hzi <;>
      rcases (show 0 ≤ w.im from kb hw).eq_or_lt with hwi|hwi
    · rw [realEq hzi.symm,realEq hwi.symm] at he'
      have h := hm.injOn (small hz).2.1 (small hw).2.1 (hi (hg _) (hg _) (OnePoint.coe_injective he'))
      exact Complex.ext (add_left_cancel h) (hzi.symm.trans hwi)
    · exact (inside hwi (he' ▸ outside hzi.symm)).elim
    · exact (inside hzi (he'.symm ▸ outside hwi.symm)).elim
    · exact param_inj (c := c) (small hz).2.2 (small hw).2.2
        (OnePoint.coe_injective (hf.1.2.2.1.injOn (inD hzi) (inD hwi) he'))
  · intro z hz
    exact ((hf.1.2.2.2.2 _ (inD hz.1) (hn (subset_closure hz))).comp z (dP z)).differentiableWithinAt
  · have hm' {x : ℝ} (hx : x ∈ Icc (-(r/2)) (r/2)) : c+x ∈ J := by
      have hxr : (x : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff,Complex.norm_real, Real.norm_eq_abs,abs_lt]
        constructor <;> linarith [hx.1,hx.2]
      exact (hs hxr).2.1
    exact fun x hx y hy hxy => hm (hm' hx) (hm' hy) (by linarith)

end IGBlueprint.Lib.N27_2
