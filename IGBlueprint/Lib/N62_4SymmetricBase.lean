import IGBlueprint.Lib.N62_4SymmetricDisk

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4

/-- The real section of a symmetric simply connected disk image is one
interval, obtained as the image of the actual diameter. -/
theorem symmetric_disk_real_section {U : Set ℂ} {L : ℂ → ℂ}
    (hb : BijOn L (ball 0 1) U) (hc : ContinuousOn L (ball 0 1))
    (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    Convex ℝ (Complex.ofReal ⁻¹' U) := by
  have hbar : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp hz
  have hMem (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) : (y:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
    exact hy
  have hreal (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) : L y=((L y).re:ℂ) := by
    have h := hs y (hMem y hy)
    rw [conj_ofReal] at h
    exact Complex.ext rfl (by simp [conj_eq_iff_im.mp h.symm])
  have he : (Complex.ofReal ⁻¹' U)=(fun y : ℝ=>(L y).re) '' Ioo (-1:ℝ) 1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,hzy⟩ := hb.2.2 hy
      have h : conj z=z := hb.2.1 (hbar hz) hz (by rw [hs z hz,hzy,conj_ofReal])
      have hzi := conj_eq_iff_im.mp h
      have hzR : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzi])
      have hz' : z.re∈Ioo (-1:ℝ) 1 := by
        have h : ‖((z.re:ℂ))‖<1 := by rw [←hzR]; exact mem_ball_zero_iff.mp hz
        rw [norm_real,Real.norm_eq_abs] at h
        exact abs_lt.mp h
      exact ⟨z.re,hz',by change (L (z.re:ℂ)).re=y; rw [←hzR,hzy,ofReal_re]⟩
    · rintro ⟨z,hz,rfl⟩
      change ((L z).re:ℂ)∈U
      rw [←hreal z hz]
      exact hb.1 (hMem z hz)
  rw [he]
  exact (isPreconnected_Ioo.image _ (continuous_re.comp_continuousOn (hc.comp continuous_ofReal.continuousOn hMem))).convex

end IGBlueprint.Lib.N62_4
