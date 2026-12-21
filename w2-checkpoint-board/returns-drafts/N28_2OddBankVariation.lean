import IGBlueprint.Lib.N28_2ScaledBankVariation
import IGBlueprint.Lib.N25_5BankHyp
import InteractingSLE.GFF.LocalSets.Prop32

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped N25Bank

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper N4_1

/-- A fixed smooth cutoff equal to one on radius three and
supported inside radius four, with a finite global derivative bound. -/
theorem exists_bank_cutoff : ∃ (ψ : ℂ→ℝ) (B : ℝ), 0≤B ∧
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ) ψ ∧ (∀ z,|ψ z|≤1 ∧ ‖fderiv ℝ ψ z‖≤B) ∧
    tsupport ψ⊆closedBall (0:ℂ) 4 ∧ (∀ z∈ball (0:ℂ) 3,ψ z=1) := by
  obtain ⟨ψ,hψ,hψ01,hψc,hψK,hψOne⟩ := InteractingSLE.GFF.exists_cutoff_of_isCompact
    (isCompact_closedBall (0:ℂ) 3) isOpen_ball (closedBall_subset_ball (by norm_num : (3:ℝ)<4))
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨B₀,hB₀⟩ := (isCompact_closedBall (0:ℂ) 4).exists_bound_of_continuousOn hfc.continuousOn
  let B := max B₀ 0
  have hB : 0≤B := le_max_right _ _
  have hψB (z : ℂ) : |ψ z|≤1 ∧ ‖fderiv ℝ ψ z‖≤B := by
    refine ⟨abs_le.2 ⟨by linarith [(hψ01 z).1],(hψ01 z).2⟩,?_⟩
    by_cases hz : z∈closedBall (0:ℂ) 4
    · exact (hB₀ z hz).trans (le_max_left _ _)
    · have hnot : z∉support (fderiv ℝ ψ) := fun h=>hz (ball_subset_closedBall (hψK ((support_fderiv_subset ℝ) h)))
      rw [notMem_support] at hnot
      rw [hnot,norm_zero]
      exact hB
  have hOne (z : ℂ) (hz : z∈ball (0:ℂ) 3) : ψ z=1 := by
    have hnot : z∉tsupport (fun z=>1-ψ z) := fun h=>hψOne h (ball_subset_closedBall hz)
    have h := image_eq_zero_of_notMem_tsupport hnot
    linarith
  exact ⟨ψ,B,hB,hψ,hψB,hψK.trans ball_subset_closedBall,hOne⟩

/-- A genuine reflected harmonic remainder at an interior real bank
point supplies the quantitative small-energy wall shift on every
shrinking affine cap. The cutoff equals the actual remainder on
radius three and the global variation tends to zero. -/
theorem odd_bank_variation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld hWin} (hh : IsZeroBoundaryGFF hWin h P)
    {r x : ℝ} {g : ℂ→ℝ} (hg : OddAcrossHyp[r,g]) (hx : x∈Ioo (-r) r)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0)) :
    ∃ G : ℕ→ℂ→ℝ,
      (∀ᶠ n in atTop,∀ z∈halfDisk 3,G n z=g ((a n:ℂ)+y n•z)) ∧
      Tendsto (fun n=>tv ((P.map h).map (·+regular hWin (G n))) (P.map h)) atTop (𝓝 0) := by
  obtain ⟨V,hV,hEq,hOdd⟩ := hg
  let ρ := r-|x|
  have hρ : 0<ρ := sub_pos.2 (abs_lt.2 hx)
  have hsub : ball (x:ℂ) ρ⊆ball (0:ℂ) r := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h := norm_add_le (z-(x:ℂ)) (x:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
    have hz' : ‖z-(x:ℂ)‖<ρ := by simpa [Metric.mem_ball,Complex.dist_eq] using hz
    dsimp [ρ] at hz'
    linarith
  have hzero (z : ℂ) (hz : z∈ball (x:ℂ) ρ) (him : z.im=0) : V z=0 := by
    have hz' := hOdd z (hsub hz)
    have he : star z=z := by apply Complex.ext <;> simp [him]
    rw [he] at hz'
    linarith
  obtain ⟨L,hL,hBound⟩ := exists_local_bound hρ (hV.mono hsub) hzero
  obtain ⟨ψ,B,hB,hψ,hψB,hψK,hOne⟩ := exists_bank_cutoff
  let G := fun (n : ℕ) (z : ℂ)=>ψ z*V ((a n:ℂ)+y n•z)
  have hSmall : ∀ᶠ n in atTop,|a n-x|+4*y n<ρ/2 := by
    have ht := ((continuous_abs.tendsto (x-x)).comp (ha.sub_const x)).add (hyLim.const_mul 4)
    simpa using ht.eventually (eventually_lt_nhds (half_pos hρ))
  refine ⟨G,?_,?_⟩
  · filter_upwards [hSmall] with n hn z hz
    have hA : (a n:ℂ)+y n•z∈ball (x:ℂ) ρ := by
      have hz' := mem_ball_zero_iff.1 hz.2
      rw [mem_ball,Complex.dist_eq,show (a n:ℂ)+y n•z-(x:ℂ)=((a n:ℂ)-(x:ℂ))+y n•z by ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos (hy n)]
      nlinarith [hy n]
    have hIm : 0<((a n:ℂ)+y n•z).im := by simpa [Complex.real_smul] using mul_pos (hy n) hz.1
    rw [G,hOne z hz.2,one_mul,hEq ⟨hIm,hsub hA⟩]
  · exact scaled_bank_variation hh (half_pos hρ) hL hB
      ((contDiffOn_of_harmonic isOpen_ball (hV.mono hsub)).mono (ball_subset_ball (by linarith))) hBound hψ hψB
      hψK hOne a y hy ha hyLim

end IGBlueprint.Lib.N28_2
