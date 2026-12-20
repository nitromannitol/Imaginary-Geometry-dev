import IGBlueprint.Lib.N62_4Sector
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N4_6PositiveReal
import QuantumZipper.Proofs.Complex.BasicsReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open N6_3Nest N7_1C QuantumZipper.CA

/-- At a terminal pole the exchanged spherical coordinate extends to an
ordinary reflection-symmetric analytic germ with positive derivative. -/
theorem pole_reflect {F : SphereMap} {r : ℝ} (hr : 0<r)
    (hF0 : F (pt 0)=pole) (hFc : ContinuousOn F (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r)))
    (hFd : DifferentiableOn ℂ (localCoord F) (halfDisk r))
    (hFm : MapsTo F (pt '' halfDisk r) half)
    (hFreal : ∀ x : ℝ, |x|<r → x≠0 → ∃ y : ℝ,y≠0 ∧ F (realPt x)=realPt y) :
    ∃ G : ℂ → ℂ,DifferentiableOn ℂ G (ball 0 r) ∧ G 0=0 ∧
      EqOn G (localCoord (exchange ∘ F)) (QuantumZipper.Hbar ∩ ball 0 r) ∧
      (∀ z∈ball 0 r,G (conj z)=conj (G z)) ∧ ∃ d : ℝ,0<d ∧ deriv G 0=(d:ℂ) := by
  let g := localCoord (exchange ∘ F)
  have hnorm (z : ℂ) (hz : z∈ball (0:ℂ) r) : ‖z‖<r := by simpa [mem_ball,dist_zero_right] using hz
  have hbar {z : ℂ} (hz : z∈QuantumZipper.H) : z∈QuantumZipper.Hbar := QuantumZipper.H_subset_Hbar hz
  have hdom : QuantumZipper.Hbar ∩ ball (0:ℂ) r⊆closure (halfDisk r) := by
    intro z hz
    exact cdisk_sub_closure hr ⟨hz.1,(hnorm z hz.2).le⟩
  have hfin (z : ℂ) (hz : z∈QuantumZipper.Hbar ∩ ball 0 r) : exchange (F (pt z))≠pole := by
    have hi : 0≤z.im := hz.1
    rcases hi.eq_or_lt with hreal|hupper
    · have he : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hreal.symm])
      by_cases h0 : z.re=0
      · rw [he,h0,Complex.ofReal_zero,hF0,exchange_pole]
        exact OnePoint.coe_ne_infty _
      · obtain ⟨y,hy,heq⟩ := hFreal z.re (by rw [←Real.norm_eq_abs,←Complex.norm_real,←he]; exact hnorm z hz.2) h0
        rw [he,show pt (z.re:ℂ)=realPt z.re from rfl,heq]
        change exchange (pt (y:ℂ))≠pole
        rw [N17_2Raw.exchange_pt (by exact_mod_cast hy)]
        exact OnePoint.coe_ne_infty _
    · exact fun he=>N17_2Comp.pole_not_mem_half (he ▸ N17_2Raw.mapsTo_exchange_half (hFm ⟨z,⟨hupper,hz.2⟩,rfl⟩))
  have hgc : ContinuousOn g (QuantumZipper.Hbar ∩ ball 0 r) := by
    have hm : MapsTo pt (QuantumZipper.Hbar ∩ ball 0 r) (pt '' closure (halfDisk r)) := fun z hz=>⟨z,hdom hz,rfl⟩
    have hφ : ContinuousOn (exchange ∘ F ∘ pt) (QuantumZipper.Hbar ∩ ball 0 r) :=
      N17_2Rev.continuous_exchange.comp_continuousOn (hFc.comp OnePoint.continuous_coe.continuousOn hm)
    change ContinuousOn (value ∘ (exchange ∘ F ∘ pt)) (QuantumZipper.Hbar ∩ ball 0 r)
    exact fun z hz=>ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin z hz)) (hφ z hz)
  have hM (z : ℂ) (hz : z∈halfDisk r) : F (pt z)=pt (localCoord F z) ∧ localCoord F z∈H := by
    obtain ⟨u,hu,he⟩ := hFm ⟨z,hz,rfl⟩
    have he' : localCoord F z=u := by rw [localCoord,Function.comp_apply,Function.comp_apply,←he,N4_1.value_pt]
    exact ⟨by rw [he']; exact he.symm,he' ▸ hu⟩
  have hExpr : EqOn g (fun z=>-1 * (localCoord F z)⁻¹) (halfDisk r) := by
    intro z hz
    have h := hM z hz
    have hn : localCoord F z≠0 := by intro he; rw [he] at h; exact (lt_irrefl (0:ℝ)) h.2
    change value (exchange (F (pt z)))=_
    rw [h.1,N17_2Raw.exchange_pt hn]
    simp [N4_1.value_pt]
  have hgd : DifferentiableOn ℂ g (halfDisk r) :=
    (((differentiableOn_const (-1:ℂ) : DifferentiableOn ℂ (fun _ : ℂ=> (-1:ℂ)) (halfDisk r)).mul (hFd.inv fun z hz=>by intro he; have h := (hM z hz).2; rw [he] at h; exact (lt_irrefl (0:ℝ)) h))).congr hExpr
  have hgreal : ∀ z∈ball (0:ℂ) r,z.im=0 → (g z).im=0 := by
    intro z hz him
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [him])
    by_cases h0 : z.re=0
    · rw [he,h0,Complex.ofReal_zero]
      change (value (exchange (F (pt 0)))).im=0
      rw [hF0,exchange_pole,N4_1.value_pt]
      rfl
    · obtain ⟨y,hy,hF⟩ := hFreal z.re (by rw [←Real.norm_eq_abs,←Complex.norm_real,←he]; exact hnorm z hz) h0
      rw [he]
      change (value (exchange (F (realPt z.re)))).im=0
      rw [hF]
      change (value (exchange (pt (y:ℂ)))).im=0
      rw [N17_2Raw.exchange_pt (by exact_mod_cast hy),N4_1.value_pt]
      simp
  obtain ⟨G,hG,hGe,hSym⟩ := exists_reflection_extension (x:=0) (by change DifferentiableOn ℂ g (halfDisk r); exact hgd) (by simpa using hgc) (by simpa using hgreal)
  have he : EqOn G g (QuantumZipper.Hbar ∩ ball 0 r) := by simpa using hGe
  have hG0 : G 0=0 := by
    rw [he ⟨by simp [QuantumZipper.Hbar],mem_ball_self hr⟩]
    change value (exchange (F (pt 0)))=0
    rw [hF0,exchange_pole,N4_1.value_pt]
  have hGm : MapsTo G (ball (0:ℂ) r ∩ QuantumZipper.H) QuantumZipper.H := by
    intro z hz
    rw [he ⟨hbar hz.2,hz.1⟩]
    have hh := N17_2Raw.mapsTo_exchange_half (hFm ⟨z,⟨hz.2,hz.1⟩,rfl⟩)
    obtain ⟨u,hu,heu⟩ := hh
    change value (exchange (F (pt z)))∈QuantumZipper.H
    rw [←heu,N4_1.value_pt]
    exact hu
  have hGi : InjOn G (ball (0:ℂ) r ∩ QuantumZipper.H) := by
    intro z hz w hw hEq
    rw [he ⟨hbar hz.2,hz.1⟩,he ⟨hbar hw.2,hw.1⟩] at hEq
    apply OnePoint.coe_injective
    apply hFi (mem_image_of_mem _ (hdom ⟨hbar hz.2,hz.1⟩)) (mem_image_of_mem _ (hdom ⟨hbar hw.2,hw.1⟩))
    apply exchange_injective
    exact ((N4_5.pt_value' (hfin z ⟨hbar hz.2,hz.1⟩)).symm.trans (congrArg pt hEq)).trans (N4_5.pt_value' (hfin w ⟨hbar hw.2,hw.1⟩))
  have hGr : ∀ z∈ball (0:ℂ) r,z.im=0 → (G z).im=0 := fun z hz hreal=>by
    rw [he ⟨hreal.ge,hz⟩]; exact hgreal z hz hreal
  refine ⟨G,by simpa using hG,hG0,he,by simpa using hSym,?_⟩
  exact N4_6PositiveReal.reflected_deriv_positive (x:=0) (by simpa using hr) (by simpa using hG)
    (by simpa using hGr) (by simpa using hGm) (by simpa using hGi)

end IGBlueprint.Lib.N62_4
