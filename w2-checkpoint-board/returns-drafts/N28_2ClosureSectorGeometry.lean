import IGBlueprint.Lib.N28_2ClosureExteriorExtended
import IGBlueprint.Lib.N28_2ExpTurnDiagonal
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N27_2Lift

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5AccessSecantLimit

/-- The actual reciprocal chart at the Jordan return gives a
conformal, closed-injective half-disk sector in angular coordinates.
Its canonical logarithm extends on the closed sector and can be
confined to an arbitrarily small log ball. -/
theorem closure_sector_geometry {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) {ε : ℝ} (hε : 0<ε) :
    let G := extendFrom RightHalf (Psi a s)
    let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
    let P := G∘W
    let F := Complex.exp∘P
    ∃ r>0,r<1 ∧
      ContinuousOn P (closure (halfDisk r)) ∧
      DifferentiableOn ℂ P (halfDisk r) ∧
      ContinuousOn F (closure (halfDisk r)) ∧
      DifferentiableOn ℂ F (halfDisk r) ∧
      InjOn F (closure (halfDisk r)) ∧
      (∀ z∈closure (halfDisk r),pt (F z)=a.inv s (pt (Complex.exp (-W z)))) ∧
      (∀ z∈closure (halfDisk r),‖P z-P 0‖<ε) := by
  let G := extendFrom RightHalf (Psi a s)
  let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
  let P := G∘W
  let F := Complex.exp∘P
  obtain ⟨hGc,hG,hBoundary,hRead⟩ := closure_exterior_extended hg hc
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  have hWc : Continuous W := (continuous_const.add continuous_id).neg.mul continuous_const
  have hWre (z : ℂ) : (W z).re=z.im := by simp [W,Complex.mul_re]
  have hWmap : MapsTo W {z : ℂ|0≤z.im} (closure RightHalf) := by
    intro z hz
    rcases hz.eq_or_lt with he|hp
    · apply right_boundary_mem_closure
      rw [hWre,←he]
    · apply subset_closure
      change 0<(W z).re
      rwa [hWre]
  have hPc := hGc.comp hWc.continuousOn hWmap
  have hsmall : ∀ᶠ z in 𝓝[{z : ℂ|0≤z.im}] 0,‖P z-P 0‖<ε := by
    have h := Metric.tendsto_nhds.1 (hPc 0 (by simp)).tendsto ε hε
    simpa only [dist_eq_norm] using h
  obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsmall)
  let r := min (δ/2) (1/2)
  have hr : 0<r := lt_min (half_pos hδ) (by norm_num)
  have hrδ : r<δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr1 : r<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hK : closure (halfDisk r)⊆{z : ℂ|0≤z.im} :=
    closure_minimal (fun _ hz=>hz.1.le) (isClosed_le continuous_const Complex.continuous_im)
  have hNorm : closure (halfDisk r)⊆closedBall 0 r :=
    closure_minimal (fun z hz=>ball_subset_closedBall hz.2) isClosed_closedBall
  have hMap : MapsTo W (halfDisk r) RightHalf := by
    intro z hz
    change 0<(W z).re
    rw [hWre]
    exact hz.1
  have hPd : DifferentiableOn ℂ P (halfDisk r) := by
    have hD : DifferentiableOn ℂ W (halfDisk r) :=
      (differentiable_const.add differentiable_id).neg.mul_const _ |>.differentiableOn
    refine ((differentiableOn_Psi hf).comp hD hMap).congr ?_
    intro z hz
    exact hG (hMap hz)
  have hFK (z : ℂ) (hz : z∈closure (halfDisk r)) :
      pt (F z)=a.inv s (pt (Complex.exp (-W z))) := hRead _ (hWmap (hK hz))
  have hDisc (z : ℂ) (hz : z∈closure (halfDisk r)) :
      pt (Complex.exp (-W z))∈closure disc := by
    rw [N20_0.closure_disc_eq_image]
    refine mem_image_of_mem _ ?_
    rw [closure_D_eq,mem_closedBall,dist_zero_right,Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re,hWre]
    exact neg_nonpos.2 (hK hz)
  have hFi : InjOn F (closure (halfDisk r)) := by
    intro z hz w hw he
    have hp := congrArg pt he
    rw [hFK _ hz,hFK _ hw] at hp
    have hE := OnePoint.coe_injective (closure_chart_injective hg hc (hDisc _ hz) (hDisc _ hw) hp)
    have hWnorm (v : ℂ) (hv : v∈closure (halfDisk r)) :
        -W v∈ball ((a.w s:ℂ)*Complex.I) 1 := by
      rw [mem_ball,dist_eq_norm,show -W v-(a.w s:ℂ)*Complex.I=v*Complex.I by simp [W];ring,norm_mul,Complex.norm_I,mul_one]
      exact (mem_closedBall_zero_iff.1 (hNorm hv)).trans_lt hr1
    have he' := exp_injOn_ball _ (hWnorm _ hz) (hWnorm _ hw) hE
    have hmul : (z-w)*Complex.I=0 := by
      dsimp [W] at he'
      linear_combination he'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right Complex.I_ne_zero)
  refine ⟨r,hr,hr1,hPc.mono hK,hPd,Complex.continuous_exp.comp_continuousOn (hPc.mono hK),
    Complex.differentiable_exp.comp_differentiableOn hPd,hFi,hFK,?_⟩
  intro z hz
  apply hB z
  · rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.1 (hNorm hz)).trans_lt hrδ
  · exact hK hz

end IGBlueprint.Lib.N28_2
