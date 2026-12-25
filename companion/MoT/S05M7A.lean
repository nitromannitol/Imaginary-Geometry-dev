import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit
import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# 5.M7, part A: conformal maps of the half-plane into the sphere

* `chart_facts`: the map in finite coordinates, when `∞` is not a value.
* `no_plane`: the image does not contain the whole plane (Liouville).
* `move`: a boundary point can be sent to `∞`.
* `frontier_preconnected`: the boundary of the image is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open QuantumZipper.CA (cayley cayleyInv univalentOPH)

namespace MoT.S05M7

variable {f : SphereMap} {U : Region}

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem pt_half {z : ℂ} (hz : z ∈ H) : pt z ∈ half := mem_image_of_mem pt hz

theorem pt_localCoord {z : ℂ} (h : f (pt z) ≠ pole) : pt (localCoord f z) = f (pt z) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  change pt (value (f (pt z))) = _
  rw [← hw]
  rfl

theorem cont_H (hf : IsUniformization f half U) : ContinuousOn (f ∘ pt) H :=
  hf.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun _ hz => pt_half hz

/-- The map in finite coordinates. -/
theorem chart_facts (hf : IsUniformization f half U) (hU : pole ∉ U) :
    (∀ z ∈ H, pt (localCoord f z) = f (pt z)) ∧ DifferentiableOn ℂ (localCoord f) H ∧
      BijOn (localCoord f) H (pt ⁻¹' U) := by
  have hne : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz h => hU (h ▸ hf.2.2.1.mapsTo (pt_half hz))
  have hl : ∀ z ∈ H, pt (localCoord f z) = f (pt z) := fun z hz => pt_localCoord (hne z hz)
  refine ⟨hl, fun z hz => (hf.2.2.2.2 z (pt_half hz) (hne z hz)).differentiableWithinAt,
    fun z hz => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩
  · show pt _ ∈ U
    rw [hl z hz]; exact hf.2.2.1.mapsTo (pt_half hz)
  · refine pt_injective (hf.2.2.1.injOn (pt_half hz) (pt_half hw) ?_)
    rw [← hl z hz, ← hl w hw, he]
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.2.2.1.surjOn hw
    exact ⟨z, hz, pt_injective ((hl z hz).trans e)⟩

/-- **Liouville.** A conformal image of the half-plane does not contain the plane. -/
theorem no_plane (hf : IsUniformization f half U) (h : ∀ w, pt w ∈ U) : False := by
  let E : Set ℂ := H ∩ (f ∘ pt) ⁻¹' {pole}ᶜ
  have hE : IsOpen E := (cont_H hf).isOpen_inter_preimage isOpen_H isClosed_singleton.isOpen_compl
  have hd : DifferentiableOn ℂ (localCoord f) E := fun z hz =>
    (hf.2.2.2.2 z (pt_half hz.1) hz.2).differentiableWithinAt
  have hi : InjOn (localCoord f) E := fun z hz w hw he => by
    refine pt_injective (hf.2.2.1.injOn (pt_half hz.1) (pt_half hw.1) ?_)
    rw [← pt_localCoord hz.2, ← pt_localCoord hw.2, he]
  have hs : ∀ w, w ∈ localCoord f '' E := fun w => by
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.2.2.1.surjOn (h w)
    have hz' : z ∈ E := ⟨hz, by
      show f (pt z) ≠ pole
      rw [e]; exact pt_ne_pole w⟩
    exact ⟨z, hz', pt_injective ((pt_localCoord hz'.2).trans e)⟩
  let e := univalentOPH hE hd hi
  have heE : ∀ w, e.symm w ∈ E := fun w => e.map_target (hs w)
  have hq : Differentiable ℂ (cayley ∘ e.symm) := fun w => by
    have h1 : DifferentiableAt ℂ e.symm w :=
      (QuantumZipper.CA.hasDerivAt_univalentOPH_symm hE hd hi (hs w)).differentiableAt
    exact (QuantumZipper.CA.differentiableAt_cayley (Lib.HydroBdry.mem_H_ne (heE w).1)).comp w h1
  have hb : Bornology.IsBounded (range (cayley ∘ e.symm)) := isBounded_ball.subset (by
    rintro _ ⟨w, rfl⟩
    exact QuantumZipper.CA.cayley_mem_ball (heE w).1)
  have h01 := hq.apply_eq_apply_of_bounded hb 0 1
  have h2 := QuantumZipper.CA.bijOn_cayley_H.injOn (heE 0).1 (heE 1).1 h01
  have h3 : (0 : ℂ) = 1 := by
    rw [← e.right_inv (hs 0), ← e.right_inv (hs 1), h2]
  exact zero_ne_one h3

theorem holoAt_toPole {b w : ℂ} (h : w ≠ b) : HoloAt (toPole b) w := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => (y - b)⁻¹) w :=
    (differentiableAt_id.sub_const b).inv (sub_ne_zero.2 h)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with y hy
  show value (toPole b (pt y)) = _
  rw [Lib.HydroBdry.toPole_pt (sub_ne_zero.2 hy)]
  rfl

/-- **Sending a point to `∞`.** -/
theorem move (hf : IsUniformization f half U) (x : Sph) :
    ∃ M : Sph ≃ₜ Sph, M x = pole ∧ IsUniformization (M ∘ f) half (M '' U) := by
  induction x using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl, by simpa using hf⟩
  | coe b =>
    refine ⟨toPole b, toPole_self b, hf.1, ⟨(toPole b).isOpenMap _ hf.2.1.1, hf.2.1.2.image _ (toPole b).continuous.continuousOn⟩,
      (toPole b).injective.injOn.bijOn_image.comp hf.2.2.1, (toPole b).continuous.comp_continuousOn hf.2.2.2.1, fun z hz hne => ?_⟩
    have hzH : z ∈ H := by obtain ⟨w, hw, e⟩ := hz; exact pt_injective e ▸ hw
    have hfc : ∀ y ∈ H, ContinuousAt f (pt y) := fun y hy =>
      hf.2.2.2.1.continuousAt (hf.1.1.mem_nhds (pt_half hy))
    -- at a point with a finite value
    have key : ∀ y ∈ H, f (pt y) ≠ pole → toPole b (f (pt y)) ≠ pole → DifferentiableAt ℂ (localCoord (toPole b ∘ f)) y := by
      intro y hy h1 h2
      have h3 := pt_localCoord h1
      refine HoloAt.comp (hf.2.2.2.2 y (pt_half hy) h1) (hfc y hy) h3.symm (holoAt_toPole fun h => h2 ?_)
      rw [← h3, h, toPole_self]
    by_cases h1 : f (pt z) = pole
    · have hMc : ContinuousAt ((toPole b ∘ f) ∘ pt) z :=
        ((toPole b).continuous.continuousAt.comp (hfc z hzH)).comp OnePoint.continuous_coe.continuousAt
      have hc : ContinuousAt (localCoord (toPole b ∘ f)) z := by
        have hv : ContinuousAt value (((toPole b ∘ f) ∘ pt) z) := by
          have : ((toPole b ∘ f) ∘ pt) z = pt 0 := by
            show toPole b (f (pt z)) = _
            rw [h1, toPole_pole]
          rw [this]; exact continuousAt_value 0
        exact hv.comp hMc
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
      have h2 : ∀ᶠ y in 𝓝 z, toPole b (f (pt y)) ≠ pole := hMc.eventually_ne hne
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hzH)] with y h3 h4 h5
      exact key y h5 (fun h => h4 (pt_injective (hf.2.2.1.injOn (pt_half h5) (pt_half hzH) (h.trans h1.symm)))) h3
    · exact key z hzH h1 hne

/-- The boundary of a conformal image of the half-plane is connected. -/
theorem frontier_preconnected (hf : IsUniformization f half U) (hU : pole ∉ U) : IsPreconnected (frontier U) := by
  obtain ⟨-, hd, hb⟩ := chart_facts hf hU
  let ψ : ℂ → ℂ := localCoord f ∘ cayleyInv
  have hm : MapsTo cayleyInv (ball 0 1) H := fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw
  have hi : InjOn cayleyInv (ball 0 1) := fun w hw v hv h => by
    rw [← InteractingSLE.Sec6.cayley_cayleyInv_of_mem_ball hw, h, InteractingSLE.Sec6.cayley_cayleyInv_of_mem_ball hv]
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
    hd.comp (QuantumZipper.CA.differentiableOn_cayleyInv_closedBall.mono fun w hw =>
      ⟨ball_subset_closedBall hw, fun h => by
        rw [mem_singleton_iff] at h
        rw [h, mem_ball, dist_zero_right, norm_one] at hw
        exact lt_irrefl _ hw⟩) hm
  have hψi : InjOn ψ (ball 0 1) := hb.injOn.comp hi hm
  have hψm : ∀ ζ ∈ ball (0 : ℂ) 1, pt (ψ ζ) ∈ U := fun ζ hζ => hb.mapsTo (hm hζ)
  have hψs : ∀ x ∈ U, ∃ ζ ∈ ball (0 : ℂ) 1, pt (ψ ζ) = x := fun x hx => by
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ OnePoint.infty from fun h => by
      subst h; exact hU hx)
    obtain ⟨z, hz, h⟩ := hb.surjOn (show w ∈ pt ⁻¹' U from hx)
    refine ⟨cayley z, QuantumZipper.CA.cayley_mem_ball hz, congrArg pt ?_⟩
    show localCoord f (cayleyInv (cayley z)) = w
    rw [InteractingSLE.cayleyInv_cayley_of_mem_Hbar (QuantumZipper.H_subset_Hbar hz), h]
  let s : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hs0 : ∀ n, 0 ≤ s n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [s]; linarith
  have hs1 : ∀ n, s n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [s]; linarith
  have hsm : Monotone s := fun m n h => sub_le_sub_left (Nat.one_div_le_one_div h) 1
  have hsl : Tendsto s atTop (𝓝 1) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hsub : ∀ n, Lib.N30_1FinKoebe.Ann (s n) 1 ⊆ ball 0 1 := fun n ζ hζ => mem_ball_zero_iff.2 hζ.2
  let V : ℕ → Set Sph := fun n => closure (pt '' (ψ '' Lib.N30_1FinKoebe.Ann (s n) 1))
  have hVa : Antitone V := fun m n h => closure_mono (image_mono (image_mono fun ζ hζ => ⟨(hsm h).trans_lt hζ.1, hζ.2⟩))
  have hVp : ∀ n, IsPreconnected (V n) := fun n =>
    (((Lib.N30_1FinKoebe.bdry_isConnected_ann (hs0 n) (hs1 n)).isPreconnected.image ψ (hψd.continuousOn.mono (hsub n))).image pt
      OnePoint.continuous_coe.continuousOn).closure
  have hV : frontier U = ⋂ n, V n := by
    rw [hf.2.1.1.frontier_eq]
    apply Subset.antisymm
    · rintro x ⟨hx, hxU⟩
      refine mem_iInter.2 fun n => mem_closure_iff.2 fun W hW hxW => ?_
      have hsb : closedBall (0 : ℂ) (s n) ⊆ ball 0 1 := closedBall_subset_ball (hs1 n)
      have hC : IsCompact (pt '' (ψ '' closedBall 0 (s n))) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (hψd.continuousOn.mono hsb)).image OnePoint.continuous_coe
      obtain ⟨y, ⟨hyW, hyC⟩, hyU⟩ := mem_closure_iff.1 hx (W \ pt '' (ψ '' closedBall 0 (s n))) (hW.sdiff hC.isClosed)
        ⟨hxW, by rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩; exact hxU (hψm ζ (hsb hζ))⟩
      obtain ⟨ζ, hζ, rfl⟩ := hψs y hyU
      refine ⟨_, hyW, mem_image_of_mem pt (mem_image_of_mem ψ ⟨not_le.1 fun h => hyC ?_, mem_ball_zero_iff.1 hζ⟩)⟩
      exact mem_image_of_mem pt (mem_image_of_mem ψ (mem_closedBall_zero_iff.2 h))
    · intro x hx
      refine ⟨closure_mono ?_ (mem_iInter.1 hx 0), fun hxU => ?_⟩
      · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
        exact hψm ζ (hsub 0 hζ)
      · obtain ⟨ζ, hζ, rfl⟩ := hψs x hxU
        obtain ⟨n, hn⟩ := (hsl.eventually (lt_mem_nhds (mem_ball_zero_iff.1 hζ))).exists
        have hsb : ball (0 : ℂ) (s n) ⊆ ball 0 1 := ball_subset_ball (hs1 n).le
        have ho : IsOpen (pt '' (ψ '' ball 0 (s n))) := OnePoint.isOpenMap_coe _
          (QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hψd hψi isOpen_ball hsb)
        obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ⟨_, ⟨v, hv, rfl⟩, he⟩⟩ := mem_closure_iff.1 (mem_iInter.1 hx n) _ ho
          (mem_image_of_mem pt (mem_image_of_mem ψ (mem_ball_zero_iff.2 hn)))
        have h1 := hψi (hsub n hv) (hsb hu) (pt_injective he)
        rw [h1] at hv
        exact lt_asymm hv.1 (mem_ball_zero_iff.1 hu)
  rw [hV]
  exact Lib.N30_1FinKoebe.bdry_nested hVa (fun n => isClosed_closure.isCompact) hVp

end MoT.S05M7
