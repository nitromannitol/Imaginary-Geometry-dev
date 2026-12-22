import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N21_1DiskLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_1

/-- A generated infinite-time radial continuation cannot stay in a
closed set avoiding the target. This uses conformal radius alone,
without any stronger assertion of path convergence to the target. -/
theorem radial_escapes_closed {W : Angle} (hW : Continuous W)
    (hGen : ∀ t : ℝ≥0,diskGenerated W t) {K : Set ℂ} (hK : IsClosed K)
    (h0 : (0:ℂ)∉K) : ∃ t : ℝ≥0,radialTip W t∉K := by
  by_contra! h
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
  let ε := min r 1/2
  have hε : 0<ε := by positivity
  have hεr : ε<r := by dsimp [ε];linarith [min_le_left r 1]
  have hε1 : ε<1 := by dsimp [ε];linarith [min_le_right r 1]
  let t : ℝ≥0 := (1-Real.log ε).toNNReal
  have htk : (t:ℝ)=1-Real.log ε := by
    dsimp [t]
    exact max_eq_left (by linarith [Real.log_neg hε hε1])
  have hB : ball (0:ℂ) ε⊆D\radialTip W '' Icc (0:ℝ≥0) t := by
    intro z hz
    refine ⟨ball_subset_ball hε1.le hz,?_⟩
    rintro ⟨u,hu,rfl⟩
    exact hball (ball_subset_ball hεr.le hz) (h u)
  have hdom : ball (0:ℂ) ε⊆radialDomain W t := by
    rw [(hGen t).2.2.2.2.2]
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hε) hB
  have hw := RadSew.contW hW t
  let f := radialMap W t
  have hf : DifferentiableOn ℂ f (radialDomain W t) := fun z hz=>
    (N21_1Pair.radialMap_deriv_inverse hw hz).differentiableAt.differentiableWithinAt
  let S := fun z : ℂ=>(ε:ℂ)*z
  have hS : MapsTo S (ball 0 1) (ball 0 ε) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)
  have hfd : DifferentiableOn ℂ (f∘S) (ball 0 1) :=
    hf.comp ((differentiable_const _).mul differentiable_id).differentiableOn (hS.mono_right hdom)
  have hf0 : (f∘S) 0=0 := by simp [S,f,RadGen.radialMap_zero hw]
  have hfmap : MapsTo (f∘S) (ball 0 1) (closedBall ((f∘S) 0) 1) := by
    rw [hf0]
    exact fun z hz=>ball_subset_closedBall (radialMap_mem (hdom (hS hz)))
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hfd hfmap zero_lt_one
  have hder : deriv (f∘S) 0=(Real.exp (t:ℝ):ℂ)*(ε:ℂ) := by
    have hd := (hf.differentiableAt ((RadGen.isOpen_radialDomain hw).mem_nhds (hdom (mem_ball_self hε)))).hasDerivAt
    have hS' : HasDerivAt S (ε:ℂ) 0 := by simpa [S] using (hasDerivAt_id (0:ℂ)).const_mul (ε:ℂ)
    have h := (show HasDerivAt f (deriv f 0) (S 0) by simpa [S] using hd).comp 0 hS'
    simpa [S,f,RadGen.deriv_radialMap_zero hw] using h.deriv
  rw [hder,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos hε,htk,Real.exp_sub,Real.exp_log hε,div_mul_cancel₀ _ hε.ne'] at hbound
  exact (not_le_of_gt (Real.one_lt_exp_iff.2 zero_lt_one)) hbound

end IGBlueprint.Lib.N25_6
