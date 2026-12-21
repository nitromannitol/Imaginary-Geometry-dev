import IGBlueprint.Lib.N28_2OpeningShrink
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N29_1U

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On every compact marked capacity band, the actual restarted
radial tip has a uniform small-cap duration, including at collisions
of the force with the driver. -/
theorem uniform_inward_tip {a : PlaneRay} {l r T : ℝ} (hg : a.geometricTo T)
    (hU : Continuous a.U) (hr : r<T) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0,∀ s∈Icc l r,∀ t : ℝ≥0,(t:ℝ)≤δ →
      dist ((a.inward s).tip t) (cis (-a.U s))<ε := by
  let f := fun s : ℝ=>cis (-a.U s)
  have hfc : Continuous f := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hU.neg).mul continuous_const)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc l T) hfc.continuousOn
  obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.1 huc (ε/4) (by positivity)
  let δ := min (min ((T-r)/2) (η/2)) (ε^2/128)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδT : δ<T-r := by dsimp [δ];linarith [min_le_left (min ((T-r)/2) (η/2)) (ε^2/128),min_le_left ((T-r)/2) (η/2)]
  have hδη : δ<η := by dsimp [δ];linarith [min_le_left (min ((T-r)/2) (η/2)) (ε^2/128),min_le_right ((T-r)/2) (η/2)]
  have hδε : δ<ε^2/64 := by dsimp [δ];nlinarith [min_le_right (min ((T-r)/2) (η/2)) (ε^2/128)]
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht
  have hsT : s≤T := hs.2.trans hr.le
  have hstep := (hg.2.2.2 s hsT).2.2.2 t (by linarith [hs.2])
  have hdrive (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) :
      dist (cis ((a.inward s).W u.toNNReal)) (cis ((a.inward s).W 0))≤ε/4 := by
    rw [N29_1.cis_inward_W,N29_1.cis_inward_W,NNReal.coe_zero,add_zero,Real.coe_toNNReal _ hu.1]
    exact (hmod (show s+u∈Icc l T from ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩)
      (show s∈Icc l T from ⟨hs.1,hsT⟩) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hu.1];linarith [hu.2])).le
  have hTip := N23_1.radialTip_small_cap hstep.1 hε (ht.trans_lt hδε) hdrive
  change dist ((a.inward s).tip t) (cis ((a.inward s).W 0))<ε at hTip
  simpa only [N29_1.cis_inward_W,NNReal.coe_zero,add_zero] using hTip

/-- The inverse of an opening stays strictly in its unit cap near
its initial driver whenever the target is bounded and the pole has
a positive separation. The estimate is uniform in the lift. -/
theorem opening_inverse_inside {o : Opening} {M d : ℝ} (hM : 0≤M) (hd : 0<d)
    (hz : o.z≠0) (hTarget : ‖o.z‖≤M) (hPole : d≤dist o.poleImage (cis o.a.w))
    {y : ℂ} (hy : dist y (cis o.a.w)<d/(2*(M+1))) : ‖o.inv y‖<1 := by
  have hP : o.poleImage*o.z=cis o.a.w*star o.z := by
    unfold Opening.poleImage
    exact div_mul_cancel₀ _ hz
  have hnum : y*star o.z-o.poleImage*o.z=(y-cis o.a.w)*star o.z := by rw [hP,sub_mul]
  have hden : d/2<dist y o.poleImage := by
    have h := dist_triangle o.poleImage y (cis o.a.w)
    rw [dist_comm o.poleImage y] at h
    have hz' : d/(2*(M+1))≤d/2 := by
      apply div_le_div₀ hd.le le_rfl (by norm_num) (by linarith)
    linarith [hy.trans_le hz']
  have hDen : 0<‖y-o.poleImage‖ := by rw [←dist_eq_norm];linarith
  unfold Opening.inv
  rw [hnum,norm_div,norm_mul,norm_star,←dist_eq_norm,div_lt_one hDen]
  have hProd : dist y (cis o.a.w)*M<d/2 := by
    have h1 := (div_lt_iff₀ (show 0<2*(M+1) by positivity)).1 hy
    nlinarith [dist_nonneg (x:=y) (y:=cis o.a.w)]
  exact (mul_le_mul_of_nonneg_left hTarget dist_nonneg).trans_lt (hProd.trans (by simpa [dist_eq_norm] using hden))

/-- All the normalized record windows whose targets lie in a fixed
finite bounded separated list last a common strictly positive
capacity duration. If the graph law guarantees a radius-one hit,
its actual first-exit time is bounded below by that duration. -/
theorem uniform_record_duration {a : PlaneRay} {l r T : ℝ} (hg : a.geometricTo T)
    (hU : Continuous a.U) (hr : r<T) {M d : ℝ} (hM : 0≤M) (hd : 0<d) :
    ∃ δ>0,∀ s∈Icc l r,∀ o : Opening,
      o.R=1 → cis o.a.w=cis (-a.U s) → o.z≠0 → ‖o.z‖≤M →
      d≤dist o.poleImage (cis o.a.w) →
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 →
      δ<(o.time (a.inward s):ℝ) := by
  let ε := d/(2*(M+1))
  have hε : 0<ε := by dsimp [ε];positivity
  obtain ⟨δ,hδ,hTip⟩ := uniform_inward_tip hg hU hr hε
  refine ⟨δ,hδ,?_⟩
  intro s hs o hR hw hz hTarget hPole hhit
  by_contra! hn
  have ht := hTip s hs (o.time (a.inward s)) hn
  rw [←hw] at ht
  have h := opening_inverse_inside hM hd hz hTarget hPole ht
  rw [hhit] at h
  exact (lt_irrefl 1) h

end IGBlueprint.Lib.N28_2
