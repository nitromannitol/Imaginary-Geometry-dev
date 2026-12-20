import IGBlueprint.Lib.N5_4PreparedCorridor
import IGBlueprint.Lib.N5_4InverseChart
import IGBlueprint.Lib.N5_4ObservationGeometry

/-! A fixed normalized Jordan chart of the observation gives a common coordinate for the countable launch-cap exhaustion. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter Metric MeasureTheory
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
    refine ⟨h0,fun h => ?_⟩
    have hh : 0 < (0:ℂ).im := hVH h
    simpa using hh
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

/-- A positive reference record supplies a fixed normalized observation
chart containing every point of the record and preserving the launch. -/
theorem chart_for_reference_record {k r b e : ℝ} (hk : flowing k)
    (hb : 0 < b) (he : 0 < e) (heb : e < b/4) (n : ℕ) :
    let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
    let K := realPt '' Icc (b-e/2) (b+e/2)
    Positive (chordal k (.one .right (b/2) r)) {c | CLQ K (pt '' innerRecord I n) ∅ c} →
    ∃ V : Set ℂ, V ⊆ points (observation I n) ∧
      innerRecord I n ∩ H ⊆ V ∧ innerRecord I n ⊆ closure V ∧
      ∃ G : SphereMap, ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
      G '' closure half = pt '' closure V ∧ G (pt 0) = pt 0 ∧
      IsConformalBijection (localCoord G) H V ∧ MapsTo G half half ∧
      ∃ d > 0, ∃ a : ℂ → ℝ, Lift H (localCoord G) a ∧
        (∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re) ∧
        StrictMonoOn (fun t : ℝ => (localCoord G t).re) (Ioo (-d) d) ∧
        (∀ t ∈ Ioo (-d) d, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) := by
  intro I K hpos
  have hI : IsOpen I := isOpen_Ioo.union isOpen_Ioo
  have hIc : Iᶜ.Nonempty := ⟨b+2*e,by rintro (h|h) <;> linarith [h.2]⟩
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKn : K.Nonempty := ⟨realPt b,b,by constructor <;> linarith,rfl⟩
  let μ := chordal k (.one .right (b/2) r)
  have hstart : ∀ᵐ c ∂μ, c.start = pt 0 :=
    N4_3Start.ae_start hk.1 (reference_ready (r := r) (half_pos hb)).1
      (PathMeasurable.aemeasurable_path hk.1 (reference_ready (r := r) (half_pos hb)).1)
  obtain ⟨B,hBm,hB,hBp⟩ := hpos
  have hBne : ∃ c ∈ B, c.start = pt 0 := by
    by_contra hn
    push_neg at hn
    have hnull : ∀ᵐ c ∂μ, c ∉ B := hstart.mono (fun c hc hcB => hn c hcB hc)
    exact hBp.ne' (by simpa using ae_iff.1 hnull)
  obtain ⟨c,hc,hc0⟩ := hBne
  obtain ⟨t,ht,htK,htT,-,-⟩ := confinedLanding_of_clq hKc.isClosed hKn
    (subset_rfl : K ⊆ realPt '' Icc (b-e/2) (b+e/2))
    ((isCompact_innerRecord I n).image OnePoint.continuous_coe).isClosed
    (subset_rfl : pt '' innerRecord I n ⊆ pt '' innerRecord I n) isOpen_empty subset_rfl (hB hc)
  obtain ⟨x,hx,hxt⟩ := htK
  have hxpos : 0 < x := by linarith [hx.1]
  have h0rec : (0:ℂ) ∈ innerRecord I n := by
    have hh := htT ⟨0,⟨le_rfl,ht.1.le⟩,rfl⟩
    rw [show c.run 0 = pt 0 from hc0] at hh
    obtain ⟨z,hz,hze⟩ := hh
    exact OnePoint.coe_injective hze ▸ hz
  have hxrec : (x:ℂ) ∈ innerRecord I n := by
    have hh := htT ⟨t,⟨ht.1.le,le_rfl⟩,rfl⟩
    rw [← hxt] at hh
    obtain ⟨z,hz,hze⟩ := hh
    exact OnePoint.coe_injective hze ▸ hz
  obtain ⟨V,Γ,hΓ,hV,hVo,hVobs,hin,hcl,hcol,hbar,hgap⟩ :=
    buffered_halfDisk_domain hI hIc n
  have hgap' : x/2 ∉ I := by rintro (h|h) <;> linarith [hx.1,hx.2,h.1,h.2]
  exact ⟨V,hVobs,hin,hcl,observation_chart hΓ hV hVo
    (hVobs.trans (observation_contacts I n).1) hxpos (hcl h0rec) (hcl hxrec)
    (hgap _ hgap') hbar (hcol 0 (by simpa using h0rec)) (hcol x hxrec)⟩

end IGBlueprint.Lib.N5_4
