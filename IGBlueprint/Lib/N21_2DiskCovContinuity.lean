import IGBlueprint.Lib.N21_1DiskCovLinear
import IGBlueprint.Lib.N21_1DiskTestCont
import InteractingSLE.GFF.LocalSets.Projection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets
open IGBlueprint.Lib.N2_2Integrand (covL)

theorem disk_greenCov_mono {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ : DiskTest) :
    greenCov O φ φ≤greenCov D φ φ := by
  let V := (fun z : ℂ=>z-2*Complex.I) ⁻¹' O
  let W := (fun z : ℂ=>z-2*Complex.I) ⁻¹' D
  have hV : IsOpen V := hO.preimage (continuous_sub_right _)
  have hW : IsOpen W := RadGen.isOpen_D.preimage (continuous_sub_right _)
  have hVW : V⊆W := preimage_mono hOD
  have hVH := disk_translate_subset_halfPlane hOD
  have hWH := disk_translate_subset_halfPlane (O:=D) subset_rfl
  rw [disk_greenCov_eq_inner_shift hO hOD,disk_greenCov_eq_inner_shift RadGen.isOpen_D subset_rfl,
    ← N2_2Integrand.greenCov_eq_inner,← N2_2Integrand.greenCov_eq_inner]
  change zeroGFFTestCov V (diskTestShift φ) (diskTestShift φ)≤zeroGFFTestCov W (diskTestShift φ) (diskTestShift φ)
  rw [← ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hW hWH _),
    ofReal_zeroGFFTestCov_eq_iSup hV hVH,ofReal_zeroGFFTestCov_eq_iSup hW hWH]
  refine iSup₂_le fun f hf=>?_
  exact le_iSup₂ (f:=fun g (_ : g∈{g|g∈zeroSpace W ∧ 0<energyC g})=>ENNReal.ofReal ((∫ z,diskTestShift φ z*g z)^2/energyC g)) f
    ⟨⟨hf.1.1,hf.1.2.1,hf.1.2.2.trans hVW⟩,hf.2⟩

theorem tendsto_disk_residual_covariance {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    {φ : DiskTest} {ψ : ℕ→DiskTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k=>greenCov O (ψ k) (ψ k)) atTop (𝓝 (greenCov O φ φ)) := by
  let L := (covL (hO.preimage (continuous_sub_right (2*Complex.I))) (disk_translate_subset_halfPlane hOD)).comp diskTestShift
  have hL (f g : DiskTest) : greenCov O f g=⟪L f,L g⟫ := disk_greenCov_eq_inner_shift hO hOD f g
  have h0 : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
    rw [disk_greenCov_eq_inner_shift RadGen.isOpen_D subset_rfl,map_zero,map_zero]
    simp
  have hd := tendsto_disk_greenCov (hψ.sub_const φ)
  rw [sub_self,h0] at hd
  have hnorm : Tendsto (fun n=>‖L (ψ n-φ)‖) atTop (𝓝 0) := by
    have hbound (n : ℕ) : ‖L (ψ n-φ)‖≤Real.sqrt (greenCov D (ψ n-φ : DiskTest) (ψ n-φ : DiskTest)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [← real_inner_self_eq_norm_sq,← hL]
      exact disk_greenCov_mono hO hOD _
    exact squeeze_zero (fun _=>norm_nonneg _) hbound (by simpa using hd.sqrt)
  have hl : Tendsto (fun n=>L (ψ n)) atTop (𝓝 (L φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [map_sub] using hnorm
  simpa only [hL] using hl.inner hl

end IGBlueprint.Lib.N21_2
