import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N23_1AccessAtCut

/-! At the antipodal separator the short chordal window has its
charged ray beyond a strictly separated force. Continuity near the
launch and the strict contact order give an initial simple interior
slit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1InitialSlit

open IGBlueprint IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.RadSew

/-- On a short window whose pole is between the launch and the
antipodal force, no original circle point can be hit sufficiently
close to the launch. -/
theorem exists_initial_slit {W : Angle} {pole y T : ℝ}
    (hW : Continuous W) (hT : 0<T) (hy : y=pole-W 0)
    (hyI : y∈Ioo (0:ℝ) Real.pi)
    (hgeom : RadialWindowGeometry W pole y Real.pi T)
    (hc : ContinuousOn (radialTip W) {r : ℝ≥0 | (r:ℝ)≤T}) :
    ∃ ε : ℝ≥0,0<ε ∧ (ε:ℝ)≤T ∧
      InjOn (radialTip W) (Icc 0 ε) ∧
      MapsTo (radialTip W) (Ioc 0 ε) D := by
  have h0 : (radialTip W) 0=cis (W 0) := radialTip_at_zero (hgeom.1 0 (by simpa using hT.le))
  have hsiny : 0<Real.sin (y/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hyI.1]) (by linarith [hyI.2,Real.pi_pos])
  have hcosy : 0<Real.cos (y/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hyI.1,Real.pi_pos],by linarith [hyI.2]⟩
  have hsinN : Real.sin ((y-Real.pi)/2)<0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hyI.2]) (by linarith [hyI.1,Real.pi_pos])
  have hcosN : 0<Real.cos ((y-Real.pi)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hyI.1],by linarith [hyI.2,Real.pi_pos]⟩
  have hcot0 : 0<Real.cot (y/2) := by rw [Real.cot_eq_cos_div_sin];exact div_pos hcosy hsiny
  have hcotN : Real.cot ((y-Real.pi)/2)<0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_neg_of_pos_of_neg hcosN hsinN
  have hcay0 : (cay (cis pole) (radialTip W 0)).re=Real.cot (y/2) := by
    rw [h0,cay_cis (by rw [←hy];exact hsiny.ne'),←hy,Complex.ofReal_re]
  have hden : cis pole-cis (W 0)≠0 := cis_sub_ne (by rw [←hy];exact hsiny.ne')
  have hC : ContinuousAt (fun z=>cay (cis pole) z) (radialTip W 0) := by
    rw [h0]
    unfold cay
    exact (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt hden
  have hct : ContinuousWithinAt (fun r=>(cay (cis pole) (radialTip W r)).re)
      {r : ℝ≥0 | (r:ℝ)≤T} 0 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (hC.comp_continuousWithinAt (hc 0 (by simpa using hT.le)))
  have hnear : {r : ℝ≥0 | 0<(cay (cis pole) (radialTip W r)).re} ∈
      𝓝[{r : ℝ≥0 | (r:ℝ)≤T}] 0 :=
    hct (Ioi_mem_nhds (by change 0<(cay (cis pole) (radialTip W 0)).re;rw [hcay0];exact hcot0))
  obtain ⟨δ,hδ,hδnear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let ε : ℝ≥0 := (min (δ/2) (T/2)).toNNReal
  have hεr : (ε:ℝ)=min (δ/2) (T/2) := Real.coe_toNNReal _ (by positivity)
  have hε : 0<ε := by rw [← NNReal.coe_pos,hεr];positivity
  have hεT : (ε:ℝ)≤T := by rw [hεr];linarith [min_le_right (δ/2) (T/2)]
  obtain ⟨side,hside,horder⟩ := hgeom.2.2.2
  have hs : side=Side.left := by
    cases side
    · rfl
    · simp [Side.sign] at hside
      linarith
  refine ⟨ε,hε,hεT,hgeom.2.1.mono (fun r hr=>(NNReal.coe_le_coe.2 hr.2).trans hεT),?_⟩
  intro r hr
  have hrT : (r:ℝ)≤T := (NNReal.coe_le_coe.2 hr.2).trans hεT
  have hdist : dist r 0<δ := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg r.coe_nonneg]
    have hle := (NNReal.coe_le_coe.2 hr.2).trans_eq hεr
    linarith [hle.trans (min_le_left (δ/2) (T/2))]
  have hpos : 0<(cay (cis pole) (radialTip W r)).re := hδnear ⟨hdist,hrT⟩
  have hnc : radialTip W r∉circle := by
    intro hcircle
    have ho := (horder r hr.1 hrT hcircle).1
    rw [hs] at ho
    simp [Side.sign] at ho
    linarith
  have hcl := RadSew.tip_mem_closure (W:=W) hW (hgeom.1 r hrT)
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
  apply mem_ball_zero_iff.2
  exact lt_of_le_of_ne hcl (fun he=>hnc (mem_sphere_zero_iff_norm.2 he))

end IGBlueprint.Lib.N28_1InitialSlit

#print axioms IGBlueprint.Lib.N28_1InitialSlit.exists_initial_slit
