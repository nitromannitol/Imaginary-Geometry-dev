import IGBlueprint.Lib.N4_1CommonTargetChart
import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N4_1AmbientInitialLift
import IGBlueprint.Lib.N4_1AmbientArgCalibration
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.SphereTopology

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
open IGBlueprint.Lib.SphereTopology
namespace IGBlueprint.Lib.N4_1

/-- Two derivative lifts of positively affinely related conformal maps
agree when their real boundary normalization agrees. -/
theorem affine_lifts_eq {U : Set ℂ} (hU : IsOpen U) (hcU : IsPreconnected U)
    {f g : ℂ → ℂ} (hfd : DifferentiableOn ℂ f U)
    {c : ℝ} (hc : 0<c) {b : ℝ} (he : EqOn g (fun z => (c:ℂ)*f z+b) U)
    {α β : ℂ → ℝ} (hα : Lift U f α) (hβ : Lift U g β)
    {x : ℝ} (hx : (x:ℂ)∈closure U) (hlim : Tendsto (fun z => β z-α z) (𝓝[U] (x:ℂ)) (𝓝 0)) :
    EqOn α β U := by
  have harg (z : ℂ) (hz : z∈U) : ArgOf (α z) (deriv g z) := by
    have hdf := (hfd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hev : g =ᶠ[𝓝 z] (fun y => (c:ℂ)*f y+b) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact he hy
    have hdg := ((hdf.const_mul (c:ℂ)).add_const (b:ℂ)).congr_of_eventuallyEq hev
    rw [hdg.deriv]
    simpa only [zero_add] using N4_5X.argOf_mul (N4_5X.argOf_pos hc) (hα.2 z hz)
  have hmaps : MapsTo (fun z => β z-α z) U N4_5.TT := by
    intro z hz
    have h := N4_5.sub_mem_TT (N4_5X.argOf_sub_mem_TT (hβ.2 z hz)) (N4_5X.argOf_sub_mem_TT (harg z hz))
    convert h using 1
    ring
  haveI : NeBot (𝓝[U] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hcont : ContinuousOn (fun z => β z-α z) U := hβ.1.sub hα.1
  intro z hz
  have hconst : ∀ᶠ y in 𝓝[U] (x:ℂ), β y-α y=β z-α z :=
    (show ∀ᶠ y in 𝓝[U] (x:ℂ), y∈U from self_mem_nhdsWithin).mono fun y hy => hcU.constant_of_mapsTo N4_5.isDiscrete_TT hcont hmaps hy hz
  exact (sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hlim)).symm

/-- The original launch lifts and the left-calibrated reference chart
lifts combine to the very same physical reference derivative lift. -/
theorem common_reference_lift {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {q : ℝ} (hm : A.matchesOn N q B)
    {x L : ℝ} (hx : x∈Ioo N.inner.r N.middle.r) (hL : L∈Ioo N.middle.l N.inner.l)
    {φ ψ : ℂ → ℂ}
    (hφ : IsMapOut (H\Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H\Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ)
    {α β : ℂ → ℝ}
    (hα : Lift (H∩(Sec7.targetChange (A.wall x))⁻¹'
      (H\Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))ᶜ)
      (φ ∘ Sec7.targetChange (A.wall x)) α)
    (hβ : Lift (H∩(Sec7.targetChange (B.wall x))⁻¹'
      (H\Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside))ᶜ)
      (ψ ∘ Sec7.targetChange (B.wall x)) β)
    (hαlim : Tendsto α (𝓝[H] (A.wall L:ℂ)) (𝓝 0))
    (hβlim : Tendsto β (𝓝[H] (B.wall L:ℂ)) (𝓝 0)) :
    EqOn (fun z => α (localCoord A.embed z)+A.arg z)
      (fun z => β (localCoord B.embed z)+B.arg z) (points N.outer.inside) := by
  let U := points N.outer.inside
  let f := localCoord A.embed
  let g := localCoord B.embed
  let a := A.wall x
  let b := B.wall x
  let D₁ := H\Sec7.targetChange a '' (f '' U)
  let D₂ := H\Sec7.targetChange b '' (g '' U)
  let Q₁ := H∩Sec7.targetChange a ⁻¹' D₁ᶜ
  let Q₂ := H∩Sec7.targetChange b ⁻¹' D₂ᶜ
  let F := φ ∘ Sec7.targetChange a ∘ f
  let G := ψ ∘ Sec7.targetChange b ∘ g
  have hUo : IsOpen U := N.outer.inside.isOpen
  have hUconn : IsConnected U := by
    obtain ⟨z,hz,he⟩ := hn.2.2.1.2.2.2.2.2.1
    have hconn : IsConnected (onSphere N.outer.inside) := he.symm ▸ isConnected_connectedComponentIn_iff.mpr hz
    have hno : pole∉onSphere N.outer.inside := fun h => hn.2.2.1.2.2.2.2.2.2.2 (subset_closure h)
    have hpre : pt ⁻¹' onSphere N.outer.inside=U := by
      change pt ⁻¹' (pt '' U)=U
      exact OnePoint.coe_injective.preimage_image U
    exact hpre ▸ isConnected_preimage_pt hconn hno
  have hpa := right_anchor_wall_pos hn ha hx
  have hpb := right_anchor_wall_pos hn hb hx
  have hfd : DifferentiableOn ℂ f U := ha.2.2.2.2.2.2.1
  have hgd : DifferentiableOn ℂ g U := hb.2.2.2.2.2.2.1
  have hFm : MapsTo f U Q₁ := fun z hz => ⟨(embed_pt ha hz).2,fun h => h.2 ⟨f z,⟨z,hz,rfl⟩,rfl⟩⟩
  have hGm : MapsTo g U Q₂ := fun z hz => ⟨(embed_pt hb hz).2,fun h => h.2 ⟨g z,⟨z,hz,rfl⟩,rfl⟩⟩
  have hC₁ : DifferentiableOn ℂ (φ ∘ Sec7.targetChange a) Q₁ :=
    hφ.1.1.comp ((targetChange_conformal hpa).1.mono inter_subset_left)
      (fun z hz => ⟨Sec7.targetChange_mem_H hpa hz.1,hz.2⟩)
  have hC₂ : DifferentiableOn ℂ (ψ ∘ Sec7.targetChange b) Q₂ :=
    hψ.1.1.comp ((targetChange_conformal hpb).1.mono inter_subset_left)
      (fun z hz => ⟨Sec7.targetChange_mem_H hpb hz.1,hz.2⟩)
  have hQ₁e : Q₁=H∩Sec7.targetChange a ⁻¹' (H\D₁) := by
    ext z
    exact ⟨fun h => ⟨h.1,Sec7.targetChange_mem_H hpa h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hQ₂e : Q₂=H∩Sec7.targetChange b ⁻¹' (H\D₂) := by
    ext z
    exact ⟨fun h => ⟨h.1,Sec7.targetChange_mem_H hpb h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hQ₁ : IsOpen Q₁ := by
    rw [hQ₁e]
    exact (targetChange_conformal hpa).1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (launch_target_outer_hull hn ha hx).isOpen
  have hQ₂ : IsOpen Q₂ := by
    rw [hQ₂e]
    exact (targetChange_conformal hpb).1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (launch_target_outer_hull hn hb hx).isOpen
  have hF : DifferentiableOn ℂ F U := hC₁.comp hfd hFm
  have hLift₁ : Lift U F (fun z => α (f z)+A.arg z) := by
    refine ⟨(hα.1.comp hfd.continuousOn hFm).add ha.2.2.2.2.2.2.2.1.1,?_⟩
    intro z hz
    have h₁ := (hC₁.differentiableAt (hQ₁.mem_nhds (hFm hz))).hasDerivAt
    have h₂ := (hfd.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    change ArgOf (α (f z)+A.arg z) (deriv ((φ ∘ Sec7.targetChange a) ∘ f) z)
    rw [(h₁.comp z h₂).deriv]
    exact N4_5X.argOf_mul (hα.2 _ (hFm hz)) (ha.2.2.2.2.2.2.2.1.2 z hz)
  have hLift₂ : Lift U G (fun z => β (g z)+B.arg z) := by
    refine ⟨(hβ.1.comp hgd.continuousOn hGm).add hb.2.2.2.2.2.2.2.1.1,?_⟩
    intro z hz
    have h₁ := (hC₂.differentiableAt (hQ₂.mem_nhds (hGm hz))).hasDerivAt
    have h₂ := (hgd.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    change ArgOf (β (g z)+B.arg z) (deriv ((ψ ∘ Sec7.targetChange b) ∘ g) z)
    rw [(h₁.comp z h₂).deriv]
    exact N4_5X.argOf_mul (hβ.2 _ (hGm hz)) (hb.2.2.2.2.2.2.2.1.2 z hz)
  have hmid : L∈N.middle.flat := ⟨hL.1.le,hL.2.le.trans (hn.1.1.le.trans hn.2.1.2.1.le)⟩
  have hLcl := cap_real_mem_closure hn.2.1 hmid
  have hLout := contact_strict hn hLcl
  have hLc : (L:ℂ)∈closure U := closure_mono (middle_subset_outer hn) hLcl
  -- Continuity of the closed launch chart gives the actual reference anchor limit.
  have hlimA : Tendsto f (𝓝[U] (L:ℂ)) (𝓝[H] (A.wall L:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,(show ∀ᶠ z in 𝓝[U] (L:ℂ), z∈U from self_mem_nhdsWithin).mono fun z hz => (embed_pt ha hz).2⟩
    rw [←localCoord_real ha (Ioo_subset_Icc_self hLout.1)]
    exact ((launch_closed_outer_coordinate ha).1 _ hLc).mono subset_closure
  have hlimB : Tendsto g (𝓝[U] (L:ℂ)) (𝓝[H] (B.wall L:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,(show ∀ᶠ z in 𝓝[U] (L:ℂ), z∈U from self_mem_nhdsWithin).mono fun z hz => (embed_pt hb hz).2⟩
    rw [←localCoord_real hb (Ioo_subset_Icc_self hLout.1)]
    exact ((launch_closed_outer_coordinate hb).1 _ hLc).mono subset_closure
  obtain ⟨_,⟨ℓ,hℓA,hℓB⟩,_⟩ := hm L hLout.1
  have hlim : Tendsto (fun z => (β (g z)+B.arg z)-(α (f z)+A.arg z)) (𝓝[U] (L:ℂ)) (𝓝 0) := by
    simpa only [Function.comp_apply,zero_add,sub_self] using ((hβlim.comp hlimB).add hℓB).sub ((hαlim.comp hlimA).add hℓA)
  obtain ⟨c,hc,d,hEq⟩ := common_target_cap_affine hn ha hb hx hφ hψ
  exact affine_lifts_eq hUo hUconn.isPreconnected hF hc hEq hLift₁ hLift₂ hLc hlim

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.affine_lifts_eq
#print axioms IGBlueprint.Lib.N4_1.common_reference_lift
