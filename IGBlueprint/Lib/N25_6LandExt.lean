import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N15_3Access

/-!
# Node 25.6, landing: a conformal map of the half-plane with a continuous extension

`extend_chart`: if one uniformization of `U` extends to the closed disc, every conformal map of the half-plane onto
`U` extends to the closed half-plane. `exists_cell`: the component `A` of the half-disc about `x` off a hull which
contains a half-neighbourhood of `x`; it is simply connected and all its charts extend.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt T T_image_half T_pt holoAt_T mem_H_ne extended_comp isRegion_half' toPole_pt)
open QuantumZipper.CA (realMobius)

theorem isOpen_Hp : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem pt_im_half {z : ℂ} : pt z ∈ half ↔ z ∈ H :=
  ⟨by rintro ⟨w, hw, h⟩; rwa [← OnePoint.coe_injective h], fun h => ⟨z, h, rfl⟩⟩

/-- A real Möbius map as a homeomorphism of the sphere. -/
theorem mob_homeo {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ∃ S : Sph ≃ₜ Sph, ∀ z ∈ H, S (pt z) = pt (realMobius a b c d z) := by
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have ha : a ≠ 0 := by rintro rfl; simp at hdet
    have h1 : ((a / d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero ha hd
    refine ⟨(mulH _ h1).trans (shiftH ((b / d : ℝ) : ℂ)), fun z _ => ?_⟩
    show shiftH _ (mulH _ h1 (pt z)) = _
    rw [mulH_pt, shiftH_pt]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    unfold realMobius
    refine congrArg pt ?_
    rw [Complex.ofReal_zero, zero_mul, zero_add, eq_div_iff hd']
    push_cast
    rw [add_mul, div_mul_cancel₀ _ hd', mul_right_comm, div_mul_cancel₀ _ hd']
  · have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have h1 : ((-(a * d - b * c) / c ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast div_ne_zero (neg_ne_zero.2 hdet.ne') (pow_ne_zero 2 hc)
    refine ⟨(toPole ((-(d / c) : ℝ) : ℂ)).trans ((mulH _ h1).trans (shiftH ((a / c : ℝ) : ℂ))), fun z hz => ?_⟩
    have hz' : 0 < z.im := hz
    have h2 : z - ((-(d / c) : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    show shiftH _ (mulH _ h1 (toPole _ (pt z))) = _
    rw [toPole_pt h2, mulH_pt, shiftH_pt]
    have h3 : (c : ℂ) * z + d ≠ 0 := fun h => h2 (by
      push_cast; field_simp; linear_combination h)
    have h4 : (z : ℂ) + d / c ≠ 0 := by
      have := h2; push_cast at this; rwa [sub_neg_eq_add] at this
    unfold realMobius
    push_cast
    congr 1
    rw [sub_neg_eq_add]
    field_simp
    ring

open QuantumZipper.CA in
/-- **All conformal maps onto a region extend if one does.** -/
theorem extend_chart {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) (hU : pole ∉ U) {Φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ H) (hb : BijOn Φ H (pt ⁻¹' U)) :
    ∃ F, Extended F half U ∧ ∀ z ∈ H, F (pt z) = pt (Φ z) := by
  have hh : Extended (f ∘ T) half U := extended_comp hf T_image_half isRegion_half' fun z hz => by
    have := mem_H_ne (pt_im_half.1 hz)
    exact ⟨_, T_pt this, holoAt_T this⟩
  set h := f ∘ T
  obtain ⟨⟨-, -, hbij, -, hhd⟩, -⟩ := id hh
  have hlc : ∀ z ∈ H, h (pt z) = pt (localCoord h z) := fun z hz => by
    have h1 : h (pt z) ≠ pole := fun h1 => hU (h1 ▸ hbij.mapsTo (pt_im_half.2 hz))
    exact (N4_5.pt_value' h1).symm
  have hld : DifferentiableOn ℂ (localCoord h) H := fun z hz =>
    (hhd z (pt_im_half.2 hz) fun h1 => hU (h1 ▸ hbij.mapsTo (pt_im_half.2 hz))).differentiableWithinAt
  have hli : InjOn (localCoord h) H := fun z hz w hw he =>
    OnePoint.coe_injective (hbij.injOn (pt_im_half.2 hz) (pt_im_half.2 hw) ((hlc z hz).trans ((congrArg pt he).trans (hlc w hw).symm)))
  have hls : ∀ p ∈ pt ⁻¹' U, p ∈ localCoord h '' H := fun p hp => by
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hbij.surjOn hp
    exact ⟨z, hz, OnePoint.coe_injective ((hlc z hz).symm.trans he)⟩
  set e := univalentOPH isOpen_Hp hld hli
  have hg : ∀ z ∈ H, e.symm (Φ z) ∈ H ∧ localCoord h (e.symm (Φ z)) = Φ z := fun z hz =>
    ⟨e.map_target (hls _ (hb.mapsTo hz)), univalentOPH_apply_symm_apply isOpen_Hp hld hli (hls _ (hb.mapsTo hz))⟩
  have hgd : DifferentiableOn ℂ (fun z => e.symm (Φ z)) H :=
    (differentiableOn_univalentOPH_symm isOpen_Hp hld hli).comp hd fun z hz => hls _ (hb.mapsTo hz)
  have hgb : BijOn (fun z => e.symm (Φ z)) H H := by
    refine ⟨fun z hz => (hg z hz).1, fun z hz w hw he => hb.injOn hz hw ?_, fun w hw => ?_⟩
    · rw [← (hg z hz).2, ← (hg w hw).2]; exact congrArg _ he
    · have h1 : localCoord h w ∈ pt ⁻¹' U := by
        show pt (localCoord h w) ∈ U
        rw [← hlc w hw]; exact hbij.mapsTo (pt_im_half.2 hw)
      obtain ⟨z, hz, he⟩ := hb.surjOn h1
      refine ⟨z, hz, hli (hg z hz).1 hw ?_⟩
      show localCoord h (e.symm (Φ z)) = _
      rw [(hg z hz).2, he]
  obtain ⟨a, b, c, d, hdet, hM⟩ := exists_realMobius_of_bijOn_H hgd hgb
  obtain ⟨S, hS⟩ := mob_homeo hdet
  have hSg : ∀ z ∈ H, S (pt z) = pt (e.symm (Φ z)) := fun z hz => by rw [hS z hz, ← hM hz]
  refine ⟨h ∘ S, extended_comp hh ?_ isRegion_half' fun z hz => ⟨_, hSg z (pt_im_half.1 hz), ?_⟩, fun z hz => ?_⟩
  · ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hSg z hz]; exact pt_im_half.2 (hg z hz).1
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, he⟩ := hgb.surjOn hw
      exact ⟨pt z, pt_im_half.2 hz, by rw [hSg z hz]; exact congrArg pt he⟩
  · have hz' := pt_im_half.1 hz
    refine (hgd.differentiableAt (isOpen_Hp.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Hp.mem_nhds hz'] with w hw
    show value (S (pt w)) = _
    rw [hSg w hw]; rfl
  · show h (S (pt z)) = _
    rw [hSg z hz, hlc _ (hg z hz).1, (hg z hz).2]

theorem locConn_of_convex {S : Set ℂ} (hS : Convex ℝ S) : LocConn S := by
  intro x hx U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨S ∩ ball x r, inter_subset_inter_right _ hsub,
    (hS.inter (convex_ball _ _)).isPreconnected,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))⟩

theorem image_invert_closed_disk : invertHomeo '' (pt '' closedBall (0 : ℂ) 1) = discᶜ := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change invert (pt z) ∉ disc
    by_cases hn : z = 0
    · rw [hn, invert_pt_zero]
      exact fun ⟨w, _, he⟩ => OnePoint.coe_ne_infty w he
    · rw [invert_pt_of_ne hn]
      rintro ⟨w, hw, he⟩
      have h1 := mem_ball_zero_iff.mp hw
      rw [OnePoint.coe_injective he, norm_inv] at h1
      exact h1.not_ge ((one_le_inv₀ (norm_pos_iff.mpr hn)).mpr (mem_closedBall_zero_iff.mp hz))
  · intro hx
    induction x using OnePoint.rec with
    | infty =>
      exact ⟨pt 0, mem_image_of_mem pt (mem_closedBall_self zero_le_one), invert_pt_zero⟩
    | coe z =>
      have hz : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hx
        (mem_image_of_mem pt (mem_ball_zero_iff.mpr h)))
      have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
      refine ⟨pt z⁻¹, mem_image_of_mem pt ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_inv]
        exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).mpr hz
      · change invert (pt z⁻¹) = pt z
        rw [invert_pt_of_ne (inv_ne_zero hz0), inv_inv]

/-- The complement of a round disc in the sphere. -/
theorem compl_ball {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : IsClosed (pt '' ball x ρ)ᶜ ∧ IsConnected (pt '' ball x ρ)ᶜ ∧
    LocConn (pt '' ball x ρ)ᶜ := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  let S : Sph ≃ₜ Sph := (mulH ρ hρ').trans (shiftH x)
  have h1 : pt '' ball x ρ = S '' disc := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨pt ((w - x) / ρ), ⟨_, ?_, rfl⟩, ?_⟩
      · show (w - x) / ρ ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ,
          ← dist_eq_norm]
        exact hw
      · show pt ((ρ : ℂ) * ((w - x) / ρ) + x) = _
        rw [mul_div_cancel₀ _ hρ', sub_add_cancel]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨ρ * w + x, ?_, rfl⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      nlinarith
  have h2 : (pt '' ball x ρ)ᶜ = S '' (invertHomeo '' (pt '' closedBall 0 1)) := by
    rw [h1, ← image_compl_eq S.bijective]
    exact congrArg _ image_invert_closed_disk.symm
  have h3 : IsConnected (closedBall (0 : ℂ) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall _ _).isPreconnected⟩
  refine ⟨(OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl, ?_, ?_⟩
  · rw [h2]
    exact ((h3.image pt OnePoint.continuous_coe.continuousOn).image _ invertHomeo.continuous.continuousOn).image _
      S.continuous.continuousOn
  · rw [h2]
    exact ((HydroTrack.locConn_pt_image (locConn_of_convex (convex_closedBall 0 1))).image_homeomorph invertHomeo).image_homeomorph S

/-- **The cell at the real point `x`.** -/
theorem exists_cell {K : Set ℂ} (hc : IsCompact K) (hconn : IsConnected K) (hl : LocConn K) (hH : K ⊆ H) {x ρ : ℝ}
    (hρ : 0 < ρ) (hne : ∃ p ∈ K, p ∉ ball (x : ℂ) ρ) :
    ∃ A : Set ℂ, IsOpen A ∧ IsConnected A ∧ IsSimplyConnected A ∧ A ⊆ (ball (x : ℂ) ρ ∩ H) \ K ∧
      (∃ r > 0, ball (x : ℂ) r ∩ H ⊆ A) ∧
      (∀ S, IsPreconnected S → S ⊆ (ball (x : ℂ) ρ ∩ H) \ K → (S ∩ A).Nonempty → S ⊆ A) ∧
      ∃ f, Extended f disc (pt '' A) := by
  obtain ⟨b1, b2, b3⟩ := compl_ball (x := (x : ℂ)) hρ
  have hpi := OnePoint.coe_injective (X := ℂ)
  set Fs : Set Sph := pt '' K ∪ ((pt '' ball (x : ℂ) ρ)ᶜ ∪ halfᶜ) with hFs
  have hHc : IsClosed (halfᶜ : Set Sph) := (OnePoint.isOpenMap_coe _ isOpen_Hp).isClosed_compl
  have hKc : IsClosed (pt '' K) := (hc.image OnePoint.continuous_coe).isClosed
  have hcl : IsClosed Fs := hKc.union (b1.union hHc)
  have hp1 : pole ∈ (pt '' ball (x : ℂ) ρ)ᶜ := by rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
  have hp2 : pole ∈ (halfᶜ : Set Sph) := by rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
  have hFc : IsConnected Fs := by
    obtain ⟨p, hp, hpb⟩ := hne
    refine (hconn.image pt OnePoint.continuous_coe.continuousOn).union ⟨pt p, ⟨p, hp, rfl⟩, Or.inl ?_⟩
      (b2.union ⟨pole, hp1, hp2⟩ N15_3Acc.isConnected_compl_half)
    rintro ⟨w, hw, h⟩; exact hpb (hpi h ▸ hw)
  have hFl : LocConn Fs := HydroTrack.locConn_union hKc (b1.union hHc) (HydroTrack.locConn_pt_image hl)
    (HydroTrack.locConn_union b1 hHc b3 N15_3Acc.locConn_compl_half)
  have hcompl : pt ⁻¹' Fsᶜ = (ball (x : ℂ) ρ ∩ H) \ K := by
    ext w
    simp only [hFs, mem_preimage, mem_compl_iff, mem_union, not_or, not_not]
    rw [pt_im_half, show pt w ∈ pt '' K ↔ w ∈ K from hpi.mem_set_image,
      show pt w ∈ pt '' ball (x : ℂ) ρ ↔ w ∈ ball (x : ℂ) ρ from hpi.mem_set_image]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  -- a half-disc about `x` which does not meet `K`
  have hxK : (x : ℂ) ∉ K := fun h => by have : 0 < (x : ℂ).im := hH h; simp at this
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (hc.isClosed.isOpen_compl.mem_nhds hxK)
  set r := min r₁ ρ with hr
  have hr0 : 0 < r := lt_min hr₁ hρ
  have hhalf : ball (x : ℂ) r ∩ H ⊆ (ball (x : ℂ) ρ ∩ H) \ K := fun w hw =>
    ⟨⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩, hb₁ (ball_subset_ball (min_le_left _ _) hw.1)⟩
  set p₀ : ℂ := x + (r / 2 : ℝ) * Complex.I with hp₀
  have hp₀m : p₀ ∈ ball (x : ℂ) r ∩ H := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · show 0 < ((x : ℂ) + (r / 2 : ℝ) * Complex.I).im
      simp; linarith
  have hp₀F : pt p₀ ∈ Fsᶜ := by rw [← mem_preimage, hcompl]; exact hhalf hp₀m
  set U := connectedComponentIn Fsᶜ (pt p₀) with hU
  have hUc : IsComp Fsᶜ U := ⟨_, hp₀F, rfl⟩
  have hpU : pole ∉ U := fun h => (connectedComponentIn_subset _ _ h) (Or.inr (Or.inl hp1))
  obtain ⟨a1, a2, a3⟩ := isSimplyConnected_preimage_pt' hcl hFc hUc hpU
  have hsub : pt ⁻¹' U ⊆ (ball (x : ℂ) ρ ∩ H) \ K := by
    rw [← hcompl]; exact preimage_mono (connectedComponentIn_subset _ _)
  have hmax : ∀ S : Set ℂ, IsPreconnected S → S ⊆ (ball (x : ℂ) ρ ∩ H) \ K → (S ∩ pt ⁻¹' U).Nonempty →
      S ⊆ pt ⁻¹' U := by
    rintro S hS hSs ⟨q, hq, hqU⟩
    have h1 : pt '' S ⊆ Fsᶜ := by rw [image_subset_iff, hcompl]; exact hSs
    have h2 := (hS.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem pt hq) h1
    rw [← image_subset_iff, hU, connectedComponentIn_eq hqU]
    exact h2
  have hpre : ball (x : ℂ) r ∩ H ⊆ pt ⁻¹' U :=
    hmax _ ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected hhalf
      ⟨p₀, hp₀m, mem_connectedComponentIn hp₀F⟩
  have himg : pt '' (pt ⁻¹' U) = U := by
    refine image_preimage_eq_iff.2 fun p hp => ?_
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (show p ≠ pole from fun h => hpU (h ▸ hp))
    exact ⟨w, hw⟩
  refine ⟨pt ⁻¹' U, a1, a2, a3, hsub, ⟨r, hr0, hpre⟩, hmax, ?_⟩
  rw [himg]
  exact exists_extended hcl.isCompact hFc (⟨pole, Or.inr (Or.inl hp1), pt x, Or.inr (Or.inr fun h => by
    have : 0 < (x : ℂ).im := pt_im_half.1 h
    simp at this), (OnePoint.coe_ne_infty _).symm⟩) (locallyConnectedSpace_of_locConn hFl) hUc

end IGBlueprint.Lib.N25_6Land
