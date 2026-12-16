import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.SphereRiemann

/-!
# Hydrodynamic uniformization up to the boundary

For an `ℍ`-hull `K` whose exterior `pt '' (ℍ \ K)` has locally connected frontier in the sphere,
the hydrodynamically normalized map exists with the `Extended` clause (`exists_isHydro`).

Route: the inverse `F : ℍ → ℍ \ K` of the map out (`Hydro.exists_inv`); the Cayley map sends the
disc to `ℍ`, and `w ↦ (w + i)⁻¹` sends `ℍ \ K` to a bounded domain `O`; Carathéodory's extension
for `O` (`SphereRiemann.extended_of_conformal`) gives a map on the closed disc, and the sphere
Cayley map `T` (`T '' half = disc`) brings it back to the closed half-plane.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Bornology Metric
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.HydroBdry

open IGBlueprint InteractingSLE IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open QuantumZipper.CA (cayley cayleyInv)

local notation "QH" => QuantumZipper.H

/-! ### Sphere Möbius maps -/

/-- Multiplication on the sphere. -/
def mulH (a : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ a ha).onePointCongr

theorem mulH_pt (a : ℂ) (ha : a ≠ 0) (z : ℂ) : mulH a ha (pt z) = pt (a * z) := rfl

theorem two_I_ne : (-2 * Complex.I : ℂ) ≠ 0 := by
  simp [Complex.I_ne_zero]

/-- The sphere Cayley map, `w ↦ (w − i)/(w + i)`. -/
def T : Sph ≃ₜ Sph := (toPole (-Complex.I)).trans ((mulH _ two_I_ne).trans (shiftH 1))

theorem toPole_pt {p w : ℂ} (hw : w - p ≠ 0) : toPole p (pt w) = pt (w - p)⁻¹ := by
  rw [toPole_apply_pt, invert_pt_of_ne hw]

theorem T_pt {w : ℂ} (hw : w + Complex.I ≠ 0) : T (pt w) = pt (cayley w) := by
  have hw' : w - -Complex.I ≠ 0 := by rwa [sub_neg_eq_add]
  show shiftH 1 (mulH _ two_I_ne (toPole (-Complex.I) (pt w))) = _
  rw [toPole_pt hw', mulH_pt, shiftH_pt, sub_neg_eq_add]
  congr 1
  unfold cayley
  field_simp
  ring

theorem T_pole : T pole = pt 1 := by
  show shiftH 1 (mulH _ two_I_ne (toPole (-Complex.I) pole)) = _
  rw [toPole_pole, mulH_pt, mul_zero, shiftH_pt, zero_add]

theorem mem_H_ne {z : ℂ} (hz : z ∈ QH) : z + Complex.I ≠ 0 :=
  QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)

theorem T_image_half : T '' half = disc := by
  rw [half, disc, image_image]
  have : (fun z => T (pt z)) '' H = pt '' (cayley '' QH) := by
    rw [image_image]
    exact image_congr fun z hz => T_pt (mem_H_ne hz)
  rw [this, QuantumZipper.CA.bijOn_cayley_H.image_eq]
  rfl

theorem holoAt_T {z : ℂ} (hz : z + Complex.I ≠ 0) : HoloAt T z := by
  have hd := QuantumZipper.CA.differentiableAt_cayley hz
  refine hd.congr_of_eventuallyEq ?_
  have ho : IsOpen {w : ℂ | w + Complex.I ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [Function.comp_apply, T_pt hw, value_pt]

/-! ### Composition with a sphere homeomorphism -/

theorem extended_comp {g : SphereMap} {S : Sph ≃ₜ Sph} {V W U : Set Sph}
    (hg : Extended g W U) (hS : S '' V = W) (hV : IsRegion V)
    (hSh : ∀ z, pt z ∈ V → ∃ w, S (pt z) = pt w ∧ HoloAt S z) : Extended (g ∘ S) V U := by
  obtain ⟨⟨hW, hU, hbij, hc, hd⟩, hcl⟩ := hg
  have hbS : BijOn S V W := hS ▸ S.injective.injOn.bijOn_image
  have hclS : S '' closure V = closure W := by rw [← hS, S.image_closure]
  refine ⟨⟨hV, hU, hbij.comp hbS, hc.comp S.continuous.continuousOn hbS.mapsTo, ?_⟩,
    hcl.comp S.continuous.continuousOn (fun x hx => hclS ▸ mem_image_of_mem S hx)⟩
  intro z hz hne
  obtain ⟨w, hw, hhol⟩ := hSh z hz
  have hwW : pt w ∈ W := hw ▸ hbS.mapsTo hz
  have hgw : DifferentiableAt ℂ (localCoord g) w := hd w hwW (by rw [← hw]; exact hne)
  -- near `z`, `S ∘ pt` stays finite
  have hev : ∀ᶠ y in 𝓝 z, S (pt y) = pt (value (S (pt y))) := by
    have hcont : ContinuousAt (fun y : ℂ => S (pt y)) z :=
      (S.continuous.comp OnePoint.continuous_coe).continuousAt
    have hmem : range pt ∈ 𝓝 (S (pt z)) := by rw [hw]; exact range_pt_mem_nhds w
    filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
    obtain ⟨u, hu⟩ := hy
    have hu' : S (pt y) = pt u := hu.symm
    rw [hu']
    rfl
  have heq : localCoord (g ∘ S) =ᶠ[𝓝 z] localCoord g ∘ (value ∘ S ∘ pt) := by
    filter_upwards [hev] with y hy
    show value (g (S (pt y))) = value (g (pt (value (S (pt y)))))
    rw [← hy]
  have hval : (value ∘ S ∘ pt) z = w := by simp only [Function.comp_apply, hw, value_pt]
  have hgw' : DifferentiableAt ℂ (localCoord g) ((value ∘ S ∘ pt) z) := by rw [hval]; exact hgw
  exact (hgw'.comp z hhol).congr_of_eventuallyEq heq

theorem isRegion_half' : IsRegion half := by
  have hc : Convex ℝ QH := convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have hI : Complex.I ∈ QH := show 0 < Complex.I.im by simp
  exact ⟨OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H,
    (hc.isConnected ⟨_, hI⟩).image _ OnePoint.continuous_coe.continuousOn⟩

/-! ### The bounded model of the exterior -/

/-- `w ↦ (w + i)⁻¹`. -/
def m (w : ℂ) : ℂ := (w + Complex.I)⁻¹

theorem M_pt {w : ℂ} (hw : w + Complex.I ≠ 0) : toPole (-Complex.I) (pt w) = pt (m w) := by
  rw [toPole_pt (by rwa [sub_neg_eq_add]), sub_neg_eq_add]
  rfl

theorem norm_m_lt {w : ℂ} (hw : w ∈ QH) : ‖m w‖ < 1 := by
  have h1 : 1 < ‖w + Complex.I‖ := by
    have := Complex.abs_im_le_norm (w + Complex.I)
    have hw' : 0 < w.im := hw
    simp only [Complex.add_im, Complex.I_im] at this
    rw [abs_of_pos (by linarith)] at this
    linarith
  rw [m, norm_inv]
  exact inv_lt_one_of_one_lt₀ h1

theorem m_ne_zero (w : ℂ) (hw : w + Complex.I ≠ 0) : m w ≠ 0 := inv_ne_zero hw

theorem Msymm_pt_m {w : ℂ} (hw : w + Complex.I ≠ 0) :
    (toPole (-Complex.I)).symm (pt (m w)) = pt w := by
  rw [← M_pt hw, Homeomorph.symm_apply_apply]

section Model

variable {E : Set ℂ} (hE : E ⊆ QH)
include hE

theorem image_M : toPole (-Complex.I) '' (pt '' E) = pt '' (m '' E) := by
  rw [image_image, image_image]
  exact image_congr fun w hw => M_pt (mem_H_ne (hE hw))

theorem bounded_O : Bornology.IsBounded (m '' E) := by
  refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact mem_ball_zero_iff.2 (norm_m_lt (hE hw))

theorem isOpen_O (ho : IsOpen E) : IsOpen (m '' E) := by
  have h1 : IsOpen (pt '' (m '' E)) := by
    rw [← image_M hE]
    exact (toPole (-Complex.I)).isOpenMap _ (OnePoint.isOpenMap_coe _ ho)
  have h2 : IsOpen (pt ⁻¹' (pt '' (m '' E))) := h1.preimage OnePoint.continuous_coe
  rwa [preimage_image_eq _ pt_injective] at h2

end Model

theorem frontier_pt_image {O : Set ℂ} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) :
    frontier (pt '' O) = pt '' frontier O := by
  have hcl : closure (pt '' O) = pt '' closure O := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_)
      (image_closure_subset_closure_image OnePoint.continuous_coe)
    exact OnePoint.isClosed_image_coe.2 ⟨isClosed_closure, hOb.isCompact_closure⟩
  have hopen : IsOpen (pt '' O) := OnePoint.isOpenMap_coe _ hOo
  rw [frontier, frontier, hcl, hopen.interior_eq, hOo.interior_eq]
  exact (image_sdiff pt_injective _ _).symm

theorem locallyConnected_frontier_O {E : Set ℂ} (hE : E ⊆ QH) (ho : IsOpen E)
    (hl : LocallyConnectedSpace (frontier (pt '' E))) :
    LocallyConnectedSpace (frontier (m '' E)) := by
  have h1 : LocConn (frontier (pt '' E)) := @locConn_of_locallyConnectedSpace _ _ _ hl
  have h2 := h1.image_homeomorph (toPole (-Complex.I))
  rw [(toPole (-Complex.I)).image_frontier, image_M hE,
    frontier_pt_image (isOpen_O hE ho) (bounded_O hE)] at h2
  exact locallyConnectedSpace_of_locConn (locConn_of_pt_image h2)

/-! ### The construction -/

theorem bijOn_cayleyInv : BijOn cayleyInv (ball (0 : ℂ) 1) QH := by
  have h := QuantumZipper.CA.bijOn_cayley_H
  refine ⟨fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw, fun w₁ h₁ w₂ h₂ he => ?_, fun z hz => ?_⟩
  · have hn1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h1 => by
      rw [h1, mem_ball_zero_iff, norm_one] at hw
      exact lt_irrefl _ hw
    rw [← QuantumZipper.CA.cayley_cayleyInv (hn1 w₁ h₁), he,
      QuantumZipper.CA.cayley_cayleyInv (hn1 w₂ h₂)]
  · exact ⟨cayley z, h.mapsTo hz, QuantumZipper.CA.cayleyInv_cayley (mem_H_ne hz)⟩

theorem tendsto_m_cobounded : Tendsto m (cobounded ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun w : ℂ => w + Complex.I) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun w => ?_)
      (tendsto_atTop_add_const_right _ (-‖Complex.I‖) tendsto_norm_cobounded_atTop)
    have := norm_sub_norm_le w (-Complex.I)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  exact tendsto_inv₀_cobounded.comp h1

/-- **Hydrodynamic uniformization with boundary continuity.** For an `ℍ`-hull `K` whose exterior
has locally connected frontier in the sphere, the hydro map exists. -/
theorem exists_isHydro {K : Set ℂ} (hK : IsHPHull K)
    (hl : LocallyConnectedSpace (frontier (pt '' (QH \ K)))) :
    ∃ f : SphereMap, Hydro.IsHydro (QH \ K)
      ⟨Hydro.hcapOf K hK / 2, div_nonneg (Hydro.hcapOf_nonneg K hK) zero_le_two⟩ f := by
  obtain ⟨F, hF, hT, hinv⟩ := Hydro.exists_inv hK
  obtain ⟨g₀, hg₀⟩ := hK.exists_isMapOut
  set E := QH \ K with hEdef
  have hE : E ⊆ QH := sdiff_subset
  have hEo : IsOpen E := hK.isOpen
  set O := m '' E with hOdef
  set φ : ℂ → ℂ := m ∘ F ∘ cayleyInv with hφdef
  have hFne : ∀ z ∈ QH, F z + Complex.I ≠ 0 := fun z hz => mem_H_ne (hE (hF.2.mapsTo hz))
  -- the planar conformal map of the disc onto `O`
  have hmO : BijOn m E O := by
    refine (InjOn.bijOn_image fun w₁ h₁ w₂ h₂ he => ?_)
    have := inv_injective he
    exact add_right_cancel this
  have hφ : IsConformalBijection φ (ball 0 1) O := by
    refine ⟨fun w hw => ?_, hmO.comp (hF.2.comp bijOn_cayleyInv)⟩
    have hw1 : w ≠ 1 := fun h1 => by
      rw [h1, mem_ball_zero_iff, norm_one] at hw
      exact lt_irrefl _ hw
    have hz := bijOn_cayleyInv.mapsTo hw
    have hd1 := QuantumZipper.CA.differentiableAt_cayleyInv hw1
    have hd2 : DifferentiableAt ℂ F (cayleyInv w) :=
      hF.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have hd3 : DifferentiableAt ℂ m (F (cayleyInv w)) :=
      ((differentiableAt_id.add_const _).inv (hFne _ hz))
    exact (hd3.comp w (hd2.comp w hd1)).differentiableWithinAt
  set M := toPole (-Complex.I) with hMdef
  have hMim : M '' (pt '' E) = pt '' O := image_M hE
  have hΦ : BijOn M.symm (pt '' O) (pt '' E) := hMim ▸ bijOn_symm_image M (pt '' E)
  have hU : IsRegion (pt '' E) :=
    ⟨OnePoint.isOpenMap_coe _ hEo, hK.isConnected.image _ OnePoint.continuous_coe.continuousOn⟩
  have hΦh : ∀ w ∈ O, M.symm (pt w) ≠ pole → HoloAt M.symm w := by
    rintro _ ⟨e, he, rfl⟩ -
    exact holoAt_toPole_symm _ (m_ne_zero e (mem_H_ne (hE he)))
  have hg := extended_of_conformal (isOpen_O hE hEo) (bounded_O hE)
    (locallyConnected_frontier_O hE hEo hl) hφ M.symm.continuous hΦ hU hΦh
  set ψ := extendFrom (ball (0 : ℂ) 1) φ with hψdef
  set g : SphereMap := M.symm ∘ pt ∘ ψ ∘ value with hgdef
  have hf := extended_comp hg T_image_half isRegion_half' (fun z hz => by
    have hz' : z ∈ QH := by
      obtain ⟨y, hy, he⟩ := hz
      rwa [← pt_injective he]
    exact ⟨cayley z, T_pt (mem_H_ne hz'), holoAt_T (mem_H_ne hz')⟩)
  refine ⟨g ∘ T, hf, ?_, ?_⟩
  · -- the boundary value at `1` is `0`, i.e. `∞` is fixed
    obtain ⟨heq, hcont, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball
      (isOpen_O hE hEo) (bounded_O hE) (locallyConnected_frontier_O hE hEo hl) hφ
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hnb : (𝓝[ball (0 : ℂ) 1] (1 : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
      exact h1
    have hψ1 : Tendsto ψ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (ψ 1)) :=
      (hcont 1 h1).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
    have hφ1 : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 0) := by
      have hci : Tendsto cayleyInv (𝓝[ball (0 : ℂ) 1] 1) (cobounded ℂ ⊓ 𝓟 QH) := by
        refine tendsto_inf.2 ⟨QuantumZipper.CA.tendsto_cayleyInv_nhdsNE_one.mono_left
          (nhdsWithin_mono _ fun w hw h1 => ?_), tendsto_principal.2
            (eventually_nhdsWithin_of_forall fun w hw => bijOn_cayleyInv.mapsTo hw)⟩
        rw [h1, mem_ball_zero_iff, norm_one] at hw
        exact lt_irrefl _ (hw : (1 : ℝ) < 1)
      obtain ⟨Mb, hMb⟩ := hg₀.exists_norm_sub_le hK
      have hdisp : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QH, ‖F z - z‖ ≤ Mb := by
        filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
        have h := hMb (F z) (hF.2.mapsTo hz)
        rw [hinv g₀ hg₀ z hz] at h
        rwa [norm_sub_rev]
      have hFc := Hydro.tendsto_cobounded_of_disp (fun z hz => hF.2.mapsTo hz) hdisp
      exact tendsto_m_cobounded.comp ((hFc.mono_right inf_le_left).comp hci)
    have hψφ : ψ =ᶠ[𝓝[ball (0 : ℂ) 1] 1] φ := eventually_nhdsWithin_of_forall fun w hw => heq hw
    have h0 : ψ 1 = 0 := tendsto_nhds_unique hψ1 (hφ1.congr' hψφ.symm)
    show M.symm (pt (ψ (value (T pole)))) = pole
    rw [T_pole, value_pt, h0]
    exact toPole_symm_zero _
  · -- the expansion at `∞`
    have hloc : ∀ z ∈ H, localCoord (g ∘ T) z = F z := by
      intro z hz
      have hz' : z ∈ QH := hz
      have hc : cayley z ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hz'
      show value (M.symm (pt (ψ (value (T (pt z)))))) = F z
      rw [T_pt (mem_H_ne hz'), value_pt]
      obtain ⟨heq, -, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball
        (isOpen_O hE hEo) (bounded_O hE) (locallyConnected_frontier_O hE hEo hl) hφ
      rw [show ψ (cayley z) = φ (cayley z) from heq hc]
      simp only [hφdef, Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley (mem_H_ne hz')]
      rw [Msymm_pt_m (hFne z hz'), value_pt]
    have h2 : (2 : ℂ) * ((Hydro.hcapOf K hK / 2 : ℝ) : ℂ) = (Hydro.hcapOf K hK : ℂ) := by
      push_cast
      ring
    show Tendsto _ (cocompact ℂ ⊓ 𝓟 QH) (𝓝 ((2 : ℂ) * ((Hydro.hcapOf K hK / 2 : ℝ) : ℂ)))
    rw [h2, ← Metric.cobounded_eq_cocompact]
    refine hT.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    rw [hloc z hz]

end IGBlueprint.Lib.HydroBdry
