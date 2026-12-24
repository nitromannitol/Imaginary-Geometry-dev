import IGBlueprint.Lib.N78_Mvr
import IGBlueprint.Lib.N62_1FinOut

/-!
# Node 78.1, `RayFarStep`, 2: a univalent map off a landed ray, read in the hydrodynamic chart

`F = hf c`. `lim_ultra`, `im_lim`: if `F ∘ μ` tends to a value `w` outside of the exterior, `μ` tends to the real points over `w`. `maps_ext`: a univalent map off the ray, which is real somewhere
away from the ray, has its image in the exterior, so it is `F ∘ μ` with `μ` univalent.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzv

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N29_8Fin (NearId)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ} {φ μ : ℂ → ℂ}

theorem real_ne (y : ℝ) : (𝓝[H] (y : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real y

/-- **The limit points.** -/
theorem lim_ultra (h : Hyd z γ c x l r) (hm : MapsTo μ H H) (he : ∀ u ∈ H, hf c (μ u) = φ u) {y : ℝ} {w : ℂ} (hl : Tendsto φ (𝓝[H] (y : ℂ)) (𝓝 w))
    (hw : w ∉ ext c) {U : Ultrafilter ℂ} (hU : (U : Filter ℂ) ≤ 𝓝[H] (y : ℂ)) : ∃ v : ℝ, hf c v = w ∧ Tendsto μ U (𝓝 (v : ℂ)) := by
  obtain ⟨C, -, hC⟩ := h.near.near
  have hUH : ∀ᶠ u in (U : Filter ℂ), u ∈ H := hU self_mem_nhdsWithin
  have hlU : Tendsto φ U (𝓝 w) := hl.mono_left hU
  have hK : IsCompact (closedBall (0 : ℂ) (‖w‖ + 1 + C) ∩ {z | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hev : ∀ᶠ u in (U : Filter ℂ), μ u ∈ closedBall (0 : ℂ) (‖w‖ + 1 + C) ∩ {z | 0 ≤ z.im} := by
    filter_upwards [hUH, hlU.norm.eventually (gt_mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith))] with u hu h1
    have h2 : 0 < (μ u).im := hm hu
    refine ⟨mem_closedBall_zero_iff.2 ?_, h2.le⟩
    have h3 := hC (μ u) h2.le
    rw [he u hu, norm_sub_rev] at h3
    have h4 := norm_sub_norm_le (μ u) (φ u)
    linarith
  obtain ⟨v, hv, hv'⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (U.map μ) (le_principal_iff.2 hev)
  have hv1 : Tendsto μ U (𝓝 v) := hv'
  have h1 : Tendsto (fun u => hf c (μ u)) U (𝓝 (hf c v)) :=
    (h.near.cont v hv.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv1, hev.mono fun u hu => hu.2⟩)
  have h2 : hf c v = w := tendsto_nhds_unique (h1.congr' (hUH.mono he)) hlU
  have h3 : v.im = 0 := by
    refine le_antisymm (not_lt.1 fun h4 => hw ?_) hv.2
    rw [← h2]; exact h.bij.mapsTo (show v ∈ H from h4)
  have h4 : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h3])
  exact ⟨v.re, by rw [← h4]; exact h2, by rw [← h4]; exact hv1⟩

theorem im_lim (h : Hyd z γ c x l r) (hm : MapsTo μ H H) (he : ∀ u ∈ H, hf c (μ u) = φ u) {y : ℝ} {w : ℂ} (hl : Tendsto φ (𝓝[H] (y : ℂ)) (𝓝 w))
    (hw : w ∉ ext c) : Tendsto (fun u => (μ u).im) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨v, -, h1⟩ := lim_ultra h hm he hl hw hU
  have := (Complex.continuous_im.tendsto _).comp h1
  rwa [Complex.ofReal_im] at this

/-- The value of `F` at the limit of `μ`. -/
theorem val_lim (h : Hyd z γ c x l r) (hm : MapsTo μ H H) (he : ∀ u ∈ H, hf c (μ u) = φ u) {y : ℝ} {w : ℂ} (hl : Tendsto φ (𝓝[H] (y : ℂ)) (𝓝 w))
    {v : ℝ} (hv : Tendsto μ (𝓝[H] (y : ℂ)) (𝓝 (v : ℂ))) : hf c v = w := by
  have := real_ne y
  have h1 : Tendsto (fun u => hf c (μ u)) (𝓝[H] (y : ℂ)) (𝓝 (hf c v)) :=
    (h.near.cont v (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv, by
      filter_upwards [self_mem_nhdsWithin] with u hu using le_of_lt (show 0 < (μ u).im from hm hu)⟩)
  exact tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using he u hu)) hl

/-- **The image is in the exterior.** -/
theorem maps_ext (h : Hyd z γ c x l r) (hd : DifferentiableOn ℂ φ H) (hm : MapsTo φ H (H \ c.finiteTrace)) {u₀ : ℂ} (hu : u₀ ∈ H) (h0 : φ u₀ ∈ ext c) :
    MapsTo φ H (ext c) := by
  have hP := N62_1Fin.pre_of_wlk h.wlk h.hz
  have hpc : IsPreconnected (φ '' H) := (convex_halfSpace_im_gt 0).isPreconnected.image _ hd.continuousOn
  have hsub : φ '' H ⊆ H \ c.finiteTrace := image_subset_iff.2 hm
  refine mapsTo_iff_image_subset.2 (hpc.subset_of_closure_inter_subset ?_ ⟨φ u₀, mem_image_of_mem φ hu, h0⟩ ?_)
  · rw [← N59_2Fin.ext_eq h.sub]; exact h.at1.hull.isOpen
  · rintro w ⟨hw, hw'⟩
    refine (hP.closed_or hw).resolve_right ?_
    rintro ⟨t, rfl⟩
    exact (hsub hw').2 (hP.real_or t (hsub hw').1)

/-- **The map `μ`.** -/
theorem exists_mu (h : Hyd z γ c x l r) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H (ext c)) :
    ∃ μ : ℂ → ℂ, DifferentiableOn ℂ μ H ∧ InjOn μ H ∧ MapsTo μ H H ∧ ∀ u ∈ H, hf c (μ u) = φ u := by
  have hF : IsConformalBijection (hf c) H (ext c) := ⟨h.near.diff, h.bij⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hF
  exact ⟨fun u => Function.invFunOn (hf c) H (φ u), hinv.1.comp hd hm, hinv.2.injOn.comp hi hm, fun u hu => hinv.2.mapsTo (hm hu),
    fun u hu => h.bij.surjOn.rightInvOn_invFunOn (hm hu)⟩

end IGBlueprint.Lib.N78_Mzv
