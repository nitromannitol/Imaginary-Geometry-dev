import IGBlueprint.Lib.N5_4PreparedCorridor
import IGBlueprint.Lib.N5_4InverseChart

set_option autoImplicit false
noncomputable section

open Set Topology Filter Metric
open InteractingSLE.WangWu (jordanIn)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

/-- Normalize a bounded observation Jordan domain at its actual launch,
with the pole strictly above the real line. -/
theorem observation_chart {V Γ : Set ℂ} {x : ℝ}
    (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ) (hV : V = jordanIn Γ)
    (hVo : IsOpen V) (hVH : V ⊆ H) (hx : 0 < x)
    (h0 : (0 : ℂ) ∈ closure V) (hxcl : (x : ℂ) ∈ closure V)
    (hgap : ((x/2:ℝ):ℂ) ∉ closure V)
    (hVbar : ∀ z ∈ closure V, 0 ≤ z.im)
    (hcol₀ : ∃ ε > 0, ball (0:ℂ) ε ∩ H ⊆ V)
    (hcol₁ : ∃ ε > 0, ball (x:ℂ) ε ∩ H ⊆ V) :
    ∃ G : SphereMap, ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
      G '' closure half = pt '' closure V ∧
      G (pt 0) = pt 0 ∧ IsConformalBijection (localCoord G) H V ∧
      MapsTo G half half ∧ ∃ d > 0, ∃ a : ℂ → ℝ, Lift H (localCoord G) a ∧
        (∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re) ∧
        StrictMonoOn (fun t : ℝ => (localCoord G t).re) (Ioo (-d) d) ∧
        (∀ t ∈ Ioo (-d) d, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) := by
  have hfr : frontier V = Γ := by rw [hV,InteractingSLE.WangWu.frontier_jordanIn hΓ]
  have hfr₀ : (0:ℂ) ∈ Γ := by
    rw [← hfr,hVo.frontier_eq]
    exact ⟨h0,fun h => (lt_irrefl 0) (hVH h)⟩
  have hfr₁ : (x:ℂ) ∈ Γ := by
    rw [← hfr,hVo.frontier_eq]
    refine ⟨hxcl,fun h => ?_⟩
    have hh : 0 < (x:ℂ).im := hVH h
    simpa using hh
  obtain ⟨y,hy,hyim,Ψ,hΨ,hΨc,hΨi,-,hΨ0,hΨx,hΨxi,hlim⟩ :=
    exists_ordered_jordan_chart hΓ hfr₀ hfr₁ hx
      (fun z hz => hVbar z (frontier_subset_closure (hfr.symm ▸ hz)))
      (fun h => hgap (frontier_subset_closure (hfr.symm ▸ h)))
  rw [← hV] at hΨ hΨc hΨi hlim
  have hyfr : y ∈ frontier V := hfr.symm ▸ hy
  have hycl := frontier_subset_closure hyfr
  have hyV : y ∉ V := fun h => hyfr.2 (hVo.interior_eq.symm ▸ h)
  have hK : IsCompact (closure V) := (hV.symm ▸ InteractingSLE.WangWu.isBounded_jordanIn hΓ).isCompact_closure
  obtain ⟨G,hGc,hGi,hGim,hGy,hG,hInv⟩ := exists_inverse_chart hVo hK hycl hyV hΨ hΨc hΨi hlim
  let b := (Ψ (x : ℂ)).re
  have hb : 0 < b := hΨx
  have hΨxb : Ψ (x:ℂ) = (b:ℂ) := Complex.ext (by simp [b]) (by simp [hΨxi])
  have hy0 : (0:ℂ) ≠ y := fun h => hyim.ne' (by rw [← h,Complex.zero_im])
  have hyx : (x:ℂ) ≠ y := fun h => hyim.ne' (by rw [← h,Complex.ofReal_im])
  have hG0 := hInv 0 h0 hy0
  rw [hΨ0] at hG0
  have hGb := hInv (x:ℂ) hxcl hyx
  rw [hΨxb] at hGb
  obtain ⟨ε₀,hε₀,hε₀V⟩ := hcol₀
  obtain ⟨ε₁,hε₁,hε₁V⟩ := hcol₁
  have h₀ : UpperCollar H G 0 := chart_upperCollar hVH hGc hGi hGim hG
    hΨc hΨ.2.mapsTo hInv hyV hyim (a := 0) (b := 0) (by simpa using hΨ0)
    (by simpa using h0) hε₀ hε₀V
  have h₁ : UpperCollar H G b := chart_upperCollar hVH hGc hGi hGim hG
    hΨc hΨ.2.mapsTo hInv hyV hyim hΨxb hxcl hε₁ hε₁V
  obtain ⟨d,hd,-,a,ha,harg,-,hreal,-,hmono,-⟩ :=
    calibrate_ordered_inverse hx hb hVH hGc hGi hGim hG hG0 hGb h₀ h₁
  obtain ⟨hfin,-,-⟩ := coord_on_closed_half hGc hGi hGim
  have hm : MapsTo G half half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hfin z (show 0 < z.im from hz).le]
    exact mem_image_of_mem pt (hVH (hG.2.mapsTo hz))
  exact ⟨G,hGc,hGi,hGim,hG0,hG,hm,d,hd,a,ha,hreal,hmono,harg⟩

end IGBlueprint.Lib.N5_4
