import IGBlueprint.Lib.N4_1CommonCapChart
import IGBlueprint.Lib.N4_1TargetChart

/-! The two normalized passive-target charts of the outer cap
have the same target. Their mapping-out coordinates agree up to
a positive affine map, as required for comparing the force words. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Bornology
open InteractingSLE SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem targetChange_conformal {a : ℝ} (ha : 0<a) :
    IsConformalBijection (Sec7.targetChange a) H H := by
  refine ⟨?_,Sec7.bijOn_targetChange_H ha⟩
  unfold Sec7.targetChange
  exact differentiableOn_id.div ((differentiableOn_const (a:ℂ)).sub differentiableOn_id)
    (fun z hz => sub_ne_zero.2 (Sec7.ne_ofReal_of_mem_H hz a).symm)

theorem launch_target_outer_chart {N : Nest} {A : Launch} (hA : A.valid N)
    {x : ℝ} (ha : 0<A.wall x) {φ : ℂ → ℂ}
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    IsConformalBijection (φ ∘ Sec7.targetChange (A.wall x) ∘ localCoord A.embed) (points N.outer.inside) H := by
  let D := localCoord A.embed '' points N.outer.inside
  let E := Sec7.targetChange (A.wall x) '' D
  have hD : D⊆H := by
    rintro z ⟨w,hw,rfl⟩
    exact (embed_pt hA hw).2
  have hE : E⊆H := by
    rintro z ⟨w,hw,rfl⟩
    exact Sec7.targetChange_mem_H ha (hD hw)
  have hK : H \ (H \ E)=E := sdiff_sdiff_cancel_left hE
  have h₁ : IsConformalBijection (localCoord A.embed) (points N.outer.inside) D :=
    ⟨hA.2.2.2.2.2.2.1,(injOn_localCoord hA).bijOn_image⟩
  have h₂ : IsConformalBijection (Sec7.targetChange (A.wall x)) D E :=
    ⟨(targetChange_conformal ha).1.mono hD,(targetChange_conformal ha).2.injOn.mono hD |>.bijOn_image⟩
  have h₃ : IsConformalBijection φ E H := hK ▸ hφ.1
  exact isConformalBijection_comp h₃ (isConformalBijection_comp h₂ h₁)

theorem mapOut_escape_of_escape {X : Type*} {L : Filter X} {f : X → ℂ} {D : Set ℂ}
    {φ : ℂ → ℂ} (hφ : IsMapOut (H \ D) φ) (hD : D⊆H)
    (hf : Tendsto f L (cobounded ℂ)) (hm : ∀ᶠ x in L, f x∈D) :
    Tendsto (φ ∘ f) L (cobounded ℂ) := by
  have hK : H \ (H \ D)=D := sdiff_sdiff_cancel_left hD
  have hd := hφ.2
  change Tendsto (fun z => φ z-z) (cobounded ℂ ⊓ 𝓟 (H \ (H \ D))) (𝓝 0) at hd
  rw [hK] at hd
  have hdiff := hd.comp (tendsto_inf.2 ⟨hf,tendsto_principal.2 hm⟩)
  have hn := tendsto_norm_cobounded_atTop.comp hf
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 fun R => ?_
  have hnd : Tendsto (fun z => ‖φ (f z)-f z‖) L (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp hdiff
  filter_upwards [hn.eventually_ge_atTop (R+1),hnd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with z hzR hzD
  have h := norm_sub_norm_le (f z) (φ (f z))
  rw [norm_sub_rev] at h
  change R≤‖φ (f z)‖
  change R+1≤‖f z‖ at hzR
  change ‖φ (f z)-f z‖<1 at hzD
  linarith

theorem launch_target_escape {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x:ℂ)∈closure (points N.middle.inside)) (ha : 0<A.wall x) :
    Tendsto (Sec7.targetChange (A.wall x) ∘ localCoord A.embed)
      (𝓝[points N.outer.inside] (x:ℂ)) (cobounded ℂ) := by
  have hn := tendsto_norm_cobounded_atTop.comp (launch_anchor_escape hN hA hx)
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [hn.eventually_ge_atTop ((R+1)/A.wall x),self_mem_nhdsWithin] with z hzR hz
  let w := localCoord A.embed z
  have hne := Sec7.ne_ofReal_of_mem_H (embed_pt hA hz).2 (A.wall x)
  have he : Sec7.targetChange (A.wall x) w+1=(A.wall x:ℂ)*anchorMap (A.wall x) w := by
    rw [targetChange_eq_anchor_affine ha hne,coe_affHomeo,ofReal_neg,ofReal_one]
    ring
  have ht := norm_add_le (Sec7.targetChange (A.wall x) w) (1:ℂ)
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_one] at ht
  have hzR' : R+1≤A.wall x*‖anchorMap (A.wall x) w‖ := by
    exact (div_le_iff₀ ha).1 hzR |>.trans_eq (mul_comm _ _)
  change R≤‖Sec7.targetChange (A.wall x) w‖
  linarith

theorem common_target_cap_affine {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r) {φ ψ : ℂ → ℂ}
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ) :
    ∃ a : ℝ, 0<a ∧ ∃ b : ℝ,
      EqOn (ψ ∘ Sec7.targetChange (B.wall x) ∘ localCoord B.embed)
        (fun z => (a:ℂ)*(φ ∘ Sec7.targetChange (A.wall x) ∘ localCoord A.embed) z+b)
        (points N.outer.inside) := by
  let U := points N.outer.inside
  let L := 𝓝[U] (x:ℂ)
  have hxmid : x∈N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  have hxcl := cap_real_mem_closure hN.2.1 hxmid
  have hxU : (x:ℂ)∈closure U := closure_mono (middle_subset_outer hN) hxcl
  let _ : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxU
  have he (E : Launch) (hE : E.valid N) {F : ℂ→ℂ}
      (hF : IsMapOut (H \ Sec7.targetChange (E.wall x) '' (localCoord E.embed '' U)) F) :
      Tendsto (F ∘ Sec7.targetChange (E.wall x) ∘ localCoord E.embed) L (cobounded ℂ) := by
    have hpos := right_anchor_wall_pos hN hE hx
    exact mapOut_escape_of_escape (f := Sec7.targetChange (E.wall x) ∘ localCoord E.embed) hF
      (by rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact Sec7.targetChange_mem_H hpos (embed_pt hE hz).2)
      (launch_target_escape hN hE hxcl hpos)
      ((show ∀ᶠ z in L, z∈U from self_mem_nhdsWithin).mono (fun z hz => ⟨_,⟨z,hz,rfl⟩,rfl⟩))
  exact chart_affine_of_escape N.outer.inside.isOpen
    ⟨_,launch_target_outer_chart hA (right_anchor_wall_pos hN hA hx) hφ⟩
    ⟨_,launch_target_outer_chart hB (right_anchor_wall_pos hN hB hx) hψ⟩
    (L := L) self_mem_nhdsWithin (he A hA hφ) (he B hB hψ)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_target_cap_affine
