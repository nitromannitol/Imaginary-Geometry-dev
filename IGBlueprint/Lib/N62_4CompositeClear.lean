import IGBlueprint.Lib.N62_4DiskCodeCarrier

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4

/-- If a deterministic launch diameter has no separated mark, the same
is true of a smaller symmetric embedded disk inside it. -/
theorem composite_disk_clear {w : Word} {L R P : ℂ → ℂ} {c : ℝ}
    (hc0 : 0≤c) (hc1 : c<1)
    (hLc : ContinuousOn L (ball 0 1)) (hRc : ContinuousOn R (ball 0 1))
    (hR : MapsTo R (ball 0 1) (ball 0 1))
    (hRs : ∀ z∈ball (0:ℂ) 1,R (conj z)=conj (R z))
    (hP : EqOn P (L ∘ R) (ball 0 1))
    (hclear : ∀ s,∀ y∈w.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L u).re → y=0) :
    ∀ s,∀ y∈w.sites s,y∈Icc (P (-c:ℝ)).re (P (c:ℝ)).re → y=0 := by
  have hball (z : ℝ) (hz : z∈Icc (-c) c) : (z:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hz).trans_lt hc1
  have hPcont : ContinuousOn P (ball 0 1) := (hLc.comp hRc hR).congr hP
  have hm : ContinuousOn (fun u : ℝ=>(P u).re) (Icc (-c) c) :=
    continuous_re.comp_continuousOn (hPcont.comp continuous_ofReal.continuousOn hball)
  intro s y hy hInt
  obtain ⟨z,hz,he⟩ := isPreconnected_Icc.intermediate_value
    (show -c∈Icc (-c) c from ⟨le_rfl,by linarith⟩)
    (show c∈Icc (-c) c from ⟨by linarith,le_rfl⟩) hm hInt
  have hzB := hball z hz
  have hRz := hRs z hzB
  rw [conj_ofReal] at hRz
  have hreal : (R z).im=0 := conj_eq_iff_im.mp hRz.symm
  have heR : R z=((R z).re:ℂ) := Complex.ext rfl (by simp [hreal])
  have hRb := hR hzB
  rw [heR,mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt] at hRb
  apply hclear s y hy (R z).re hRb
  have hEq := hP hzB
  change P z=L (R z) at hEq
  change (P z).re=y at he
  rw [hEq,heR] at he
  exact he.symm

end IGBlueprint.Lib.N62_4
