import IGBlueprint.Lib.N28_2HalfCutEnergy
import IGBlueprint.Lib.N4_1CorrCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper N4_1

/-- A fixed smooth radius-four cutoff applied to an affine zoom of
a reflected wall correction gives a zero-trace half-plane shift.
The derivative bound is linear in the zoom scale. -/
theorem scaled_wall_cut {V ψ : ℂ→ℝ} {x r L B : ℝ}
    (hr : 0<r) (hL : 0≤L) (hB : 0≤B)
    (hV : ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ) V (ball (x:ℂ) r))
    (hBound : ∀ z∈ball (x:ℂ) r,|V z|≤L*|z.im| ∧ ‖fderiv ℝ V z‖≤L)
    (hψ : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ) ψ) (hψB : ∀ z,|ψ z|≤1 ∧ ‖fderiv ℝ ψ z‖≤B)
    (hψK : tsupport ψ⊆closedBall (0:ℂ) 4)
    (hψOne : ∀ z∈ball (0:ℂ) 3,ψ z=1)
    {a y : ℝ} (hy : 0<y) (hSmall : |a-x|+4*y<r) :
    let G := fun z : ℂ=>ψ z*V ((a:ℂ)+y•z)
    let M := L*y*(1+4*B)
    HalfCut hWin G ∧
      (∀ z∈QuantumZipper.H,‖fderiv ℝ G z‖≤M) ∧
      (∀ z∈ball (0:ℂ) 3,G z=V ((a:ℂ)+y•z)) ∧
      dirichletEnergyOn (points hWin) G≤(2*Real.pi)⁻¹*((volume (closedBall (0:ℂ) 4)).toReal*M^2) := by
  intro G M
  let K := closedBall (0:ℂ) 4
  let A := fun z : ℂ=>(a:ℂ)+y•z
  have hK : IsCompact K := isCompact_closedBall _ _
  have hM : 0≤M := by dsimp [M]; positivity
  have hA (z : ℂ) (hz : z∈K) : A z∈ball (x:ℂ) r := by
    rw [mem_ball,dist_eq_norm]
    have hz' : ‖z‖≤4 := mem_closedBall_zero_iff.1 hz
    calc
      ‖A z-(x:ℂ)‖ = ‖((a-x:ℝ):ℂ)+y•z‖ := by ring_nf; rfl
      _ ≤ ‖((a-x:ℝ):ℂ)‖+‖y•z‖ := norm_add_le _ _
      _ ≤ |a-x|+4*y := by rw [Complex.norm_real,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos hy]; nlinarith
      _ < r := hSmall
  have hAc : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ) A := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hGzero (z : ℂ) (hz : z∉K) : G=ᶠ[𝓝 z] fun _=>0 := by
    have hn : z∉tsupport ψ := fun h=>hz (hψK h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hn] with w hw
    simp [G,hw]
  have hSm : ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ) G QuantumZipper.H := by
    intro z hz
    by_cases h : z∈K
    · have hVd := hV.contDiffAt (isOpen_ball.mem_nhds (hA z h))
      exact ((hψ.contDiffAt.mul (hVd.comp z hAc.contDiffAt))).contDiffWithinAt
    · exact ((contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (hGzero z h).symm).contDiffWithinAt
  have hValue (z : ℂ) (hz : z∈QuantumZipper.H) : |G z|≤M*z.im := by
    by_cases hzK : z∈K
    · have h := (hBound (A z) (hA z hzK)).1
      have hIm : (A z).im=y*z.im := by simp [A,Complex.real_smul]
      rw [hIm,abs_of_pos (mul_pos hy hz)] at h
      calc
        |G z|=|ψ z|*|V (A z)| := abs_mul _ _
        _ ≤ 1*(L*(y*z.im)) := mul_le_mul (hψB z).1 h (abs_nonneg _) zero_le_one
        _ ≤ M*z.im := by dsimp [M]; nlinarith [show 0≤L*y*z.im*B from by positivity]
    · rw [(hGzero z hzK).eq_of_nhds,abs_zero]; exact mul_nonneg hM hz.le
  have hGrad (z : ℂ) (hz : z∈QuantumZipper.H) : ‖fderiv ℝ G z‖≤M := by
    by_cases hzK : z∈K
    · have hVd := (hV.contDiffAt (isOpen_ball.mem_nhds (hA z hzK))).differentiableAt (by simp)
      have hgD := hVd.comp z (hAc.differentiable (by simp) z)
      have hDA : fderiv ℝ A z=y•ContinuousLinearMap.id ℝ ℂ := by
        dsimp [A]; rw [fderiv_const_add,fderiv_const_smul differentiableAt_id,fderiv_id]
      have hDg : ‖fderiv ℝ (V ∘ A) z‖≤L*y := by
        rw [fderiv_comp z hVd (hAc.differentiable (by simp) z),hDA]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hy,ContinuousLinearMap.norm_id,mul_one]
        exact mul_le_mul_of_nonneg_right (hBound (A z) (hA z hzK)).2 hy.le
      have hz' : ‖z‖≤4 := mem_closedBall_zero_iff.1 hzK
      have him : z.im≤4 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hz')
      have hVB : |V (A z)|≤L*(4*y) := by
        have h := (hBound (A z) (hA z hzK)).1
        have he : (A z).im=y*z.im := by simp [A,Complex.real_smul]
        rw [he,abs_of_pos (mul_pos hy hz)] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) hL)
      change ‖fderiv ℝ (ψ*(V ∘ A)) z‖≤M
      rw [fderiv_mul ((hψ.differentiable (by simp) z)) hgD]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have ha := mul_le_mul hVB (hψB z).2 (norm_nonneg _) (by positivity : 0≤L*(4*y))
      have hb := mul_le_mul (hψB z).1 hDg (norm_nonneg _) zero_le_one
      dsimp [M]; nlinarith
    · rw [(hGzero z hzK).fderiv_eq,fderiv_const_apply,norm_zero]; exact hM
  have hSupp (z : ℂ) (hz : z∈QuantumZipper.H) (hn : G z≠0) : z∈K := by
    by_contra h
    exact hn (hGzero z h).eq_of_nhds
  have hCut : HalfCut hWin G := ⟨hSm,⟨M,hM,fun z hz=>⟨hValue z hz,hGrad z hz⟩⟩,
    ⟨K,hK,inter_subset_right,hSupp⟩⟩
  exact ⟨hCut,hGrad,fun z hz=>by simp [G,hψOne z hz],halfCut_energy_bound hCut subset_rfl hK hSupp hM hGrad⟩

end IGBlueprint.Lib.N28_2
