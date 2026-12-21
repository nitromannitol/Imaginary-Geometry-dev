import IGBlueprint.Lib.N4_1ActualTargetRate

/-! Real buffer endpoints in the normalized passive-target chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem target_wall_interval_clear {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r)
    (hL : N.middle.l ≤ L) (hLi : L < N.inner.l) (hRi : N.inner.r < R) (hRx : R < x) :
    let a := A.wall x
    let l := Sec7.targetChangeReal a (A.wall L)
    let r := Sec7.targetChangeReal a (A.wall R)
    let K := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    l < 0 ∧ 0 < r ∧ ∀ y ∈ Icc l r, (y : ℂ) ∉ closure K := by
  intro a l r K
  have ha : 0 < a := right_anchor_wall_pos hN hA hx
  have hLR : L < R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  have hL0 : L < 0 := hLi.trans hN.1.1
  have hR0 : 0 < R := hN.1.2.1.trans hRi
  have hmid : Icc L R ⊆ N.middle.flat := fun y hy => ⟨hL.trans hy.1,hy.2.trans (hRx.trans hx.2).le⟩
  have hout : ∀ y ∈ N.middle.flat, y ∈ N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hy)).1
  have hxmid : x ∈ N.middle.flat := ⟨hL.trans (hLR.trans hRx).le,hx.2.le⟩
  have hlt : ∀ y ∈ Icc L R, A.wall y < a := fun y hy =>
    hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hy)) (hout _ hxmid) (hy.2.trans_lt hRx)
  let f := fun y : ℝ => Sec7.targetChangeReal a (A.wall y)
  have hmono : StrictMonoOn f (Icc L R) := fun y hy z hz hyz =>
    Sec7.strictMonoOn_targetChangeReal_Iio ha (hlt y hy) (hlt z hz)
      (hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hy)) (hout _ (hmid hz)) hyz)
  have hwall0 : A.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hA.2.1]
    rfl
  have hf0 : f 0 = 0 := by simp [f,hwall0]
  have hleft : L ∈ Icc L R := ⟨le_rfl,hLR.le⟩
  have hright : R ∈ Icc L R := ⟨hLR.le,le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc L R := ⟨hL0.le,hR0.le⟩
  have hc : ContinuousOn (fun y : ℝ => A.wall y) (Icc L R) := by
    apply ContinuousOn.congr (continuous_re.comp_continuousOn ((launch_closed_outer_coordinate hA).1.comp
      continuous_ofReal.continuousOn fun y hy => cap_real_mem_closure hN.2.2.1 (hout y (hmid hy))))
    intro y hy
    change A.wall y = (localCoord A.embed (y : ℂ)).re
    rw [localCoord_real hA (hout y (hmid hy)),ofReal_re]
  have hfc : ContinuousOn f (Icc L R) := by
    intro y hy
    apply ContinuousAt.comp_continuousWithinAt (f := fun z : ℝ => A.wall z)
      (g := Sec7.targetChangeReal a) _ (hc y hy)
    unfold Sec7.targetChangeReal
    fun_prop (disch := exact sub_ne_zero.mpr (hlt y hy).ne')
  refine ⟨by simpa [f,hf0] using (hmono hleft hzero hL0),by simpa [f,hf0] using (hmono hzero hright hR0),?_⟩
  intro y hy
  change y ∈ Icc (f L) (f R) at hy
  rw [← hfc.image_Icc_of_monotoneOn hLR.le hmono.monotoneOn] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨ε,hε,-,hball⟩ := launch_image_halfball hN hA (cap_real_mem_closure hN.2.1 (hmid hp))
  let D := localCoord A.embed '' points N.outer.inside
  let e := affHomeo a ha (-1)
  have hD : D ⊆ H := by rintro z ⟨w,hw,rfl⟩; exact (embed_pt hA hw).2
  have hdE : Sec7.targetChange a '' D = e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    apply EqOn.image_eq
    intro z hz
    exact targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hKeq : K = e '' (H \ anchorMap a '' D) := by
    change H \ Sec7.targetChange a '' D = _
    rw [hdE]
    exact (image_affHomeo_diff_H (x := -1) ha _).symm
  have hpne : (A.wall p : ℂ) ≠ (a : ℂ) := fun he => (hlt p hp).ne (Complex.ofReal_injective he)
  have hclear := anchorMap_not_mem_closure_hdiff hpne (not_mem_closure_hdiff_of_halfball hε hball)
  change (f p : ℂ) ∉ closure K
  rw [← Sec7.targetChange_ofReal, targetChange_eq_anchor_affine ha hpne,hKeq,← e.image_closure]
  exact fun h => hclear (e.injective.mem_set_image.1 h)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_wall_interval_clear
