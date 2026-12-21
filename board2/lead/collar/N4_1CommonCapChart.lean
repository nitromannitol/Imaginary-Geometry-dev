import IGBlueprint.Lib.N4_1CapImageRate
import InteractingSLE.Foundations.PrimeEnd.Basic

/-! The maps out of the retargeted outer caps are conformal charts
with the same boundary anchor at infinity. Consequently they differ
by a positive affine normalization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Bornology
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

theorem chart_affine_of_escape {D : Set ℂ} (hD : IsOpen D) (ψ φ : HChart D)
    {L : Filter ℂ} [L.NeBot] (hmem : ∀ᶠ z in L, z ∈ D)
    (hψ : Tendsto ψ.1 L (cobounded ℂ)) (hφ : Tendsto φ.1 L (cobounded ℂ)) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, EqOn φ.1 (fun z => (a : ℂ) * ψ.1 z + b) D := by
  obtain ⟨a,b,c,d,hdet,hEq⟩ := ψ.exists_realMobius hD φ
  have hψi : Tendsto (fun z => (ψ.1 z)⁻¹) L (𝓝 0) := tendsto_inv₀_cobounded.comp hψ
  have hφi : Tendsto (fun z => (φ.1 z)⁻¹) L (𝓝 0) := tendsto_inv₀_cobounded.comp hφ
  have hleft : Tendsto (fun z => (c : ℂ) + (d : ℂ) * (ψ.1 z)⁻¹) L (𝓝 (c : ℂ)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hψi.const_mul (d : ℂ))
  have hright : Tendsto (fun z => ((a : ℂ) + (b : ℂ) * (ψ.1 z)⁻¹) * (φ.1 z)⁻¹) L (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (a : ℂ))).add (hψi.const_mul (b : ℂ)) |>.mul hφi
  have he : (fun z => (c : ℂ) + (d : ℂ) * (ψ.1 z)⁻¹) =ᶠ[L]
      (fun z => ((a : ℂ) + (b : ℂ) * (ψ.1 z)⁻¹) * (φ.1 z)⁻¹) := by
    filter_upwards [hmem] with z hz
    have hψH := ψ.mapsTo hz
    have hφH := φ.mapsTo hz
    have hψ0 : ψ.1 z ≠ 0 := by
      intro h
      have hi : 0 < (ψ.1 z).im := hψH
      rw [h,zero_im] at hi
      exact lt_irrefl _ hi
    have hφ0 : φ.1 z ≠ 0 := by
      intro h
      have hi : 0 < (φ.1 z).im := hφH
      rw [h,zero_im] at hi
      exact lt_irrefl _ hi
    have hh := hEq hz
    change φ.1 z = QuantumZipper.CA.realMobius a b c d (ψ.1 z) at hh
    have hden := QuantumZipper.CA.realMobius_denom_ne_zero hdet hψH
    have hm : φ.1 z * ((c : ℂ) * ψ.1 z + d) = (a : ℂ) * ψ.1 z + b := by
      rw [hh,QuantumZipper.CA.realMobius,div_mul_cancel₀ _ hden]
    field_simp [hψ0,hφ0]
    linear_combination hm
  have hcz : (c : ℂ) = 0 := tendsto_nhds_unique (hleft.congr' he) hright
  have hc : c = 0 := ofReal_eq_zero.mp hcz
  have had : 0 < a*d := by simpa [hc] using hdet
  have hd : d ≠ 0 := by rintro rfl; simp at had
  have hp : 0 < a/d := div_pos_iff.2 (mul_pos_iff.1 had)
  refine ⟨a/d,hp,b/d,fun z hz => ?_⟩
  rw [hEq hz,Function.comp_apply,QuantumZipper.CA.realMobius,hc,ofReal_zero,zero_mul,zero_add]
  push_cast
  field_simp

theorem launch_retarget_outer_chart {N : Nest} {A : Launch} (hA : A.valid N)
    (x : ℝ) {φ : ℂ → ℂ}
    (hφ : IsMapOut (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    IsConformalBijection (φ ∘ anchorMap (A.wall x) ∘ localCoord A.embed) (points N.outer.inside) H := by
  let D := localCoord A.embed '' points N.outer.inside
  let E := anchorMap (A.wall x) '' D
  have hD : D ⊆ H := by
    rintro z ⟨w,hw,rfl⟩
    exact (embed_pt hA hw).2
  have hE : E ⊆ H := by
    rintro z ⟨w,hw,rfl⟩
    exact anchorMap_upper _ (hD hw)
  have hK : H \ (H \ E) = E := sdiff_sdiff_cancel_left hE
  have h₁ : IsConformalBijection (localCoord A.embed) (points N.outer.inside) D :=
    ⟨hA.2.2.2.2.2.2.1,(injOn_localCoord hA).bijOn_image⟩
  have h₂ : IsConformalBijection (anchorMap (A.wall x)) D E :=
    ⟨(anchorMap_differentiableOn _).mono hD,(anchorMap_injective _).injOn.bijOn_image⟩
  have h₃ : IsConformalBijection φ E H := by
    rw [← hK]
    exact hφ.1
  exact isConformalBijection_comp h₃ (isConformalBijection_comp h₂ h₁)

theorem launch_anchor_escape {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside)) :
    Tendsto (anchorMap (A.wall x) ∘ localCoord A.embed) (𝓝[points N.outer.inside] (x : ℂ)) (cobounded ℂ) := by
  let U := points N.outer.inside
  let a := A.wall x
  have hxU : (x : ℂ) ∈ closure U := closure_mono (middle_subset_outer hN) hx
  have hreal : localCoord A.embed x = (a : ℂ) := localCoord_real hA (Ioo_subset_Icc_self (contact_strict hN hx).1)
  have hc : Tendsto (localCoord A.embed) (𝓝[U] (x : ℂ)) (𝓝 (a : ℂ)) := by
    rw [← hreal]
    exact ((launch_closed_outer_coordinate hA).1 _ hxU).mono subset_closure
  have hsub : Tendsto (fun z => localCoord A.embed z - (a : ℂ)) (𝓝[U] (x : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa using hc.sub_const (a : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hp : localCoord A.embed z ∈ H := (embed_pt hA hz).2
      refine sub_ne_zero.mpr ?_
      intro he
      have hi : 0 < (localCoord A.embed z).im := hp
      rw [he,ofReal_im] at hi
      exact lt_irrefl _ hi
  have hi := tendsto_inv₀_nhdsNE_zero.comp hsub
  exact tendsto_neg_cobounded.comp hi

theorem launch_mapOut_anchor_escape {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside)) {φ : ℂ → ℂ}
    (hφ : IsMapOut (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    Tendsto (φ ∘ anchorMap (A.wall x) ∘ localCoord A.embed) (𝓝[points N.outer.inside] (x : ℂ)) (cobounded ℂ) := by
  let U := points N.outer.inside
  let f := anchorMap (A.wall x) ∘ localCoord A.embed
  let E := f '' U
  have hE : E ⊆ H := by
    rintro z ⟨w,hw,rfl⟩
    exact anchorMap_upper _ (embed_pt hA hw).2
  have hK : H \ (H \ E) = E := sdiff_sdiff_cancel_left hE
  have hret := launch_anchor_escape hN hA hx
  have hf : Tendsto f (𝓝[U] (x : ℂ)) (cobounded ℂ ⊓ 𝓟 E) := by
    refine tendsto_inf.2 ⟨hret,tendsto_principal.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨z,hz,rfl⟩
  have hd : Tendsto (fun z => φ z - z) (cobounded ℂ ⊓ 𝓟 E) (𝓝 0) := by
    have he : E = anchorMap (A.wall x) '' (localCoord A.embed '' U) := by
      dsimp [E,f]
      rw [image_image]
      rfl
    have h := hφ.2
    change Tendsto (fun z => φ z - z) (cobounded ℂ ⊓ 𝓟 (H \ (H \ anchorMap (A.wall x) '' (localCoord A.embed '' U)))) (𝓝 0) at h
    rw [← he,hK] at h
    exact h
  have hdiff := hd.comp hf
  have hn := tendsto_norm_cobounded_atTop.comp hret
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 fun R => ?_
  have hnd : Tendsto (fun z => ‖φ (f z)-f z‖) (𝓝[U] (x : ℂ)) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp hdiff
  filter_upwards [hn.eventually_ge_atTop (R+1),hnd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with z hzR hzD
  have h := norm_sub_norm_le (f z) (φ (f z))
  rw [norm_sub_rev] at h
  change R ≤ ‖φ (f z)‖
  change R+1 ≤ ‖f z‖ at hzR
  change ‖φ (f z)-f z‖ < 1 at hzD
  linarith

theorem common_cap_affine {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside)) {φ ψ : ℂ → ℂ}
    (hφ : IsMapOut (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ anchorMap (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ,
      EqOn (ψ ∘ anchorMap (B.wall x) ∘ localCoord B.embed)
        (fun z => (a : ℂ) * (φ ∘ anchorMap (A.wall x) ∘ localCoord A.embed) z + b)
        (points N.outer.inside) := by
  let U := points N.outer.inside
  let L := 𝓝[U] (x : ℂ)
  have hxU : (x : ℂ) ∈ closure U := closure_mono (middle_subset_outer hN) hx
  let _ : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxU
  exact chart_affine_of_escape N.outer.inside.isOpen
    ⟨_,launch_retarget_outer_chart hA x hφ⟩ ⟨_,launch_retarget_outer_chart hB x hψ⟩
    (L := L) self_mem_nhdsWithin (launch_mapOut_anchor_escape hN hA hx hφ)
      (launch_mapOut_anchor_escape hN hB hx hψ)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_affine_of_escape
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_outer_chart
#print axioms IGBlueprint.Lib.N4_1.launch_anchor_escape
#print axioms IGBlueprint.Lib.N4_1.launch_mapOut_anchor_escape
#print axioms IGBlueprint.Lib.N4_1.common_cap_affine
