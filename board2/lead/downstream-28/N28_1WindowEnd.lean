import IGBlueprint.Lib.N23_1DyadicFrontier

/-! Q011 B,C. The interior-end implication on a sufficiently short
actual window also holds at a closed starting force gap. The same
small-cap estimates provide the exact 23.1 local chart premises. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1WindowEnd

open N23_1 RadSew

theorem small_window_end_interior {W g : Angle} {t : ℝ≥0} {pole y T : ℝ} {k : ℤ}
    (hW : Continuous W) (ht : 0<t) (htT : (t:ℝ)<T)
    (hgeom : RadialWindowGeometry W pole y (g 0) T)
    (hread : RadialWindowForceRead W g T)
    (hc : ContinuousOn (radialTip W) {r : ℝ≥0 | (r:ℝ)≤T})
    (hy : y∈Icc (Real.pi/2) (3*Real.pi/2)) (hpole : pole=W 0+y+2*Real.pi*k)
    (hgap : g 0∈Icc (0:ℝ) (2*Real.pi)) (hendgap : g t∈Ioo (0:ℝ) (2*Real.pi))
    (htsmall : (t:ℝ)≤(1/100:ℝ)^2) (hosc : ∀ r≤t,|W r-W 0|≤1/100) :
    radialTip W t∈D := by
  have hgen (r : ℝ≥0) (hr : r≤t) : diskGenerated W r := hgeom.1 r ((NNReal.coe_le_coe.2 hr).trans htT.le)
  have hc' : ContinuousOn (radialTip W) (Icc 0 t) := hc.mono (fun r hr=>(NNReal.coe_le_coe.2 hr.2).trans htT.le)
  have hcap (r : ℝ≥0) (hr : r≤t) : |(radialCoverTip W r).re-W 0|<Real.pi/4 := by
    have h := radialCoverTip_small hW (hgen r hr) (κ:=1/100) (by norm_num) (by norm_num)
      ((NNReal.coe_le_coe.2 hr).trans htsmall) (fun a ha=>hosc a (ha.trans hr))
    have h' := (Complex.abs_re_le_norm (radialCoverTip W r-(W 0:ℂ))).trans h
    rw [Complex.sub_re,Complex.ofReal_re] at h'
    linarith [Real.pi_gt_three]
  have hphys (r : ℝ≥0) (hr : r≤t) : dist (radialTip W r) (cis (W 0))<1/2 := by
    apply radialTip_small_cap (hgen r hr) (by norm_num)
    · exact ((NNReal.coe_le_coe.2 hr).trans htsmall).trans_lt (by norm_num)
    · intro a ha
      rw [dist_eq_norm]
      exact (N20_1T.norm_cis_sub_le _ _).trans ((hosc a.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ha.2).trans hr)).trans (by norm_num))
  have hEnd := short_window_end_interior hW ht htT hgeom hread hy hpole hgap hendgap hc' hcap hphys
  rw [←radialCoverTip_exp hW (hgen t le_rfl)]
  apply mem_ball_zero_iff.2
  rw [Complex.norm_exp]
  have hre : (Complex.I*radialCoverTip W t).re=-(radialCoverTip W t).im := by simp [Complex.mul_re]
  rw [hre,Real.exp_lt_one_iff]
  linarith


/-- The deterministic start-of-cut test on the actual relative chart.
A slightly longer bounded window gives the force read at the chosen
end, even when the initial gap is a collision. -/
theorem local_end_interior {W g : Angle} (hW : Continuous W) (hlocal : LocalWindowFull W g)
    {t : ℝ≥0} (ht : 0<t) (htsmall : (t:ℝ)≤(1/100:ℝ)^2)
    (hTc : Real.cot (1/8)*(2*(t:ℝ))≤1/4)
    (hosc : ∀ r≤2*t,|W r-W 0|≤1/100)
    (hgap : g 0∈Icc (0:ℝ) (2*Real.pi)) (hendgap : g t∈Ioo (0:ℝ) (2*Real.pi)) :
    radialTip W t∈D := by
  let T : ℝ := 2*(t:ℝ)
  have hT : 0<T := by dsimp [T]; positivity
  have hT1 : T<1 := by dsimp [T]; nlinarith
  have htT : (t:ℝ)<T := by dsimp [T];linarith [show (0:ℝ)<t from NNReal.coe_pos.2 ht]
  have hW0 : shiftW W 0=W := by funext r;simp [shiftW]
  have hg0 : shiftW g 0=g := by funext r;simp [shiftW]
  have hlocal0 := hlocal 0 le_rfl
  simp only [Rat.cast_zero,Real.toNNReal_zero,zero_add,hW0,hg0] at hlocal0
  obtain ⟨pole,y,hy,hpole,hgeom,hread,hc⟩ := hlocal0 T hT hT1 hTc
    (fun a ha=> (hosc a.toNNReal ((Real.toNNReal_le_iff_le_coe).2 (by simpa [T] using ha.2))).trans (by norm_num))
  have hpole' : pole=W 0+y+2*Real.pi*(0:ℤ) := by simpa using hpole
  exact small_window_end_interior hW ht htT hgeom hread hc hy hpole' hgap hendgap htsmall
    (fun r hr=>hosc r (hr.trans (by simpa [two_mul] using le_self_add (a:=t))))

end IGBlueprint.Lib.N28_1WindowEnd

#print axioms IGBlueprint.Lib.N28_1WindowEnd.small_window_end_interior

#print axioms IGBlueprint.Lib.N28_1WindowEnd.local_end_interior
