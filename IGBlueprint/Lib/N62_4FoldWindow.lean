import IGBlueprint.Lib.N62_4ZipComplex
import IGBlueprint.Lib.N62_4SymmetricDisk

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- Fold the plane into the closed upper half-plane. Continuity of the
actual inverse on the closed half-plane then gives a symmetric open
window above and below any retained symmetric compact set. -/
def foldUpper (z : ℂ) : ℂ := ⟨z.re,|z.im|⟩

theorem continuous_foldUpper : Continuous foldUpper := by
  have he : foldUpper=(fun z : ℂ=>(z.re:ℂ)+(|z.im|:ℝ)*I) := by
    funext z
    apply Complex.ext <;> simp [foldUpper]
  rw [he]
  exact (continuous_ofReal.comp continuous_re).add ((continuous_ofReal.comp continuous_im.abs).mul continuous_const)

theorem foldUpper_mem (z : ℂ) : foldUpper z∈Hbar := by
  change 0≤|z.im|
  exact abs_nonneg _
theorem foldUpper_eq {z : ℂ} (hz : z∈Hbar) : foldUpper z=z := by
  exact Complex.ext rfl (abs_of_nonneg hz)
theorem foldUpper_conj (z : ℂ) : foldUpper (conj z)=foldUpper z := by
  exact Complex.ext (by simp [foldUpper]) (by simp [foldUpper,abs_neg])

theorem exists_symmetric_zip_window {Z : ℂ→ℂ} (hc : ContinuousOn Z Hbar)
    {K O : Set ℂ} (hKs : MapsTo conj K K) (hO : IsOpen O)
    (hKO : MapsTo Z (K∩Hbar) O) :
    ∃ V : Set ℂ,IsOpen V ∧ MapsTo conj V V ∧ K⊆V ∧ MapsTo Z (V∩Hbar) O := by
  let V := (Z∘foldUpper)⁻¹' O
  have hZ : Continuous (Z∘foldUpper) := continuousOn_univ.mp
    (hc.comp continuous_foldUpper.continuousOn (fun z _=>foldUpper_mem z))
  refine ⟨V,hO.preimage hZ,?_,?_,?_⟩
  · intro z hz
    change Z (foldUpper (conj z))∈O
    rwa [foldUpper_conj]
  · intro z hz
    change Z (foldUpper z)∈O
    by_cases h : z∈Hbar
    · rw [foldUpper_eq h]
      exact hKO ⟨hz,h⟩
    · have hc : conj z∈Hbar := by
        change 0≤(conj z).im
        rw [conj_im]
        exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))
      rw [←foldUpper_conj z,foldUpper_eq hc]
      exact hKO ⟨hKs hz,hc⟩
  · intro z hz
    have h := hz.1
    change Z (foldUpper z)∈O at h
    rwa [foldUpper_eq hz.2] at h

/-- The upper part of a normalized symmetric disk image is connected.
Every upper point has its actual disk preimage in the upper half disk. -/
theorem symmetric_disk_upper_image {U : Set ℂ} {L : ℂ→ℂ}
    (hb : BijOn L (ball 0 1) U) (hd : DifferentiableOn ℂ L (ball 0 1))
    (hp : 0<deriv L 0) (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    L '' (ball (0:ℂ) 1∩H)=U∩H ∧ IsPreconnected (U∩H) := by
  have h := symmetric_disk_upper hd hb.2.1 hp hs
  have he : L '' (ball (0:ℂ) 1∩H)=U∩H := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hb.1 hz.1,h hz⟩
    · intro z hz
      obtain ⟨w,hw,he⟩ := hb.2.2 hz.1
      have hwH : w∈H := by
        rcases lt_trichotomy w.im 0 with hneg|hzero|hpos
        · have hwB : conj w∈ball (0:ℂ) 1 := by rwa [mem_ball_zero_iff,norm_conj,←mem_ball_zero_iff]
          have hwc : conj w∈H := by change 0<(conj w).im; rw [conj_im]; exact neg_pos.mpr hneg
          have hh := h ⟨hwB,hwc⟩
          rw [hs w hw,he] at hh
          change 0<(conj z).im at hh
          rw [conj_im] at hh
          exact False.elim ((not_lt_of_ge (show 0≤z.im from (show 0<z.im from hz.2).le)) (neg_pos.mp hh))
        · have hh := hs w hw
          rw [conj_eq_iff_im.mpr hzero,he] at hh
          exact ((ne_of_gt (show 0<z.im from hz.2)) (conj_eq_iff_im.mp hh.symm)).elim
        · exact hpos
      exact ⟨w,⟨hw,hwH⟩,he⟩
  refine ⟨he,?_⟩
  rw [←he]
  exact (((convex_ball (0:ℂ) 1).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _
    (hd.continuousOn.mono inter_subset_left)

end IGBlueprint.Lib.N62_4
