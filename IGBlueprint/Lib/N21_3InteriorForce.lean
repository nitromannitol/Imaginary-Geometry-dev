import IGBlueprint.Lib.N21_3CoherentContinuity
import IGBlueprint.Lib.N21_3Rec

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib GapPath

theorem coherent_cut_short_window {e : PlaneRay} (hU : Continuous e.U) (hco : ∀ T,e.coherentTo T)
    (s : ℝ) {T ε : ℝ} (hT : 0≤T) (hε : 0<ε) (hεπ : ε<π)
    (hx : e.cut s∈Icc (4*ε) (2*π-4*ε))
    (hw : ∀ v∈Icc 0 T,|e.U (s+v)-e.U s|≤ε)
    (hM : (Real.cot (ε/2)+π)*T≤ε) :
    ∀ v∈Icc 0 T,e.cut (s+v)=pathSol (sDrift ε 0) (e.cut s) (fun v=>e.U (s+v)-e.U s) v := by
  let b := sDrift ε 0
  let w (v : ℝ) := e.U (s+v)-e.U s
  let x := e.cut s
  let M := Real.cot (ε/2)+π
  have hM' (y : ℝ) : |b y|≤M := by simpa [b,M] using abs_sDrift_le (L:=0) le_rfl hε hεπ y
  have hM0 := (abs_nonneg _).trans (hM' 0)
  have hb : Admissible b := ⟨lipschitzWith_sDrift hε hεπ,⟨M,hM'⟩⟩
  have hwc : Continuous w := (hU.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsol (z v : ℝ) (hv : v∈Icc 0 T) : |pathSol b z w v-z|≤2*ε := by
    have hI := (hb.1.choose_spec.continuous.comp_continuousOn (continuousOn_pathSol (x:=z) hb hwc hT)).intervalIntegrable_of_Icc (μ:=volume) hT
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=v) (C:=M) (f:=fun u=>b (pathSol b z w u)) (fun u hu=>by simpa [Real.norm_eq_abs] using hM' (pathSol b z w u))
    have hI' := hI.mono_set (by rw [uIcc_of_le hv.1,uIcc_of_le hT];exact Icc_subset_Icc_right hv.2)
    have hbound' : |∫ u in (0:ℝ)..v,b (pathSol b z w u)|≤M*v := by
      simpa [Real.norm_eq_abs,abs_of_nonneg hv.1] using hbound
    rw [pathSol_eq hb hwc hv.1,show z+w v+(∫ u in (0:ℝ)..v,b (pathSol b z w u))-z = w v+∫ u in (0:ℝ)..v,b (pathSol b z w u) by ring]
    have h1 := (mul_le_mul_of_nonneg_left hv.2 hM0).trans hM
    exact (abs_add_le _ _).trans (by linarith [hw v hv,hbound'])
  have hinside (z : ℝ) (hz : |z-x|<ε) (v : ℝ) (hv : v∈Icc 0 T) : pathSol b z w v∈Icc ε (2*π-ε) := by
    have hh := abs_le.1 (hsol z v hv)
    have hzz := abs_lt.1 hz
    exact ⟨by linarith [hx.1,hh.1,hzz.1],by linarith [hx.2,hh.2,hzz.2]⟩
  have hold (z : ℝ) (hz : |z-x|<ε) (v : ℝ) (hv : v∈Icc 0 T) : e.oldPoint s (s+v) z (pathSol b z w v) := by
    let g (u : ℝ) := uncSol b z w (u-s)-e.U s
    have he (u : ℝ) : g u+e.U u=pathSol b z w (u-s) := by unfold g pathSol w;rw [show s+(u-s)=u by ring];ring
    refine ⟨g,?_,?_,?_⟩
    · rw [he,sub_self,pathSol,uncSol_zero hb hwc];simp [w]
    · rw [he,show s+v-s=v by ring]
    · intro u hu
      have hu' : u-s∈Icc 0 T := ⟨by linarith [hu.1],by linarith [hu.2,hv.2]⟩
      have hi := hinside z hz (u-s) hu'
      have hde := uncSol_hasDerivWithinAt (x:=z) hb hwc hT (u-s) hu'
      have hsub : MapsTo (fun r : ℝ=>r-s) (Icc s (s+v)) (Icc 0 T) := fun r hr=>⟨by linarith [hr.1],by linarith [hr.2,hv.2]⟩
      have hder := (hde.comp u ((hasDerivAt_id u).sub_const s).hasDerivWithinAt hsub).sub_const (e.U s)
      refine ⟨?_,?_⟩
      · rw [he];exact ⟨hε.trans_le hi.1,by unfold fullTurn;linarith [hi.2]⟩
      · rw [he]
        simpa [Function.comp_def,g,b,sDrift_of_mem (L:=0) le_rfl hε hi] using hder
  have hcontract (z v : ℝ) (hv : v∈Icc 0 T) : |pathSol b z w v-pathSol b x w v|≤|z-x| := by
    have h := abs_sub_le_exp (b:=b) (w:=w) hb.1.choose_spec.continuous (κ:=0) le_rfl
      (continuousOn_pathSol (x:=z) hb hwc hT) (continuousOn_pathSol (x:=x) hb hwc hT)
      (fun t ht=>pathSol_eq hb hwc ht.1) (fun t ht=>pathSol_eq hb hwc ht.1)
      (fun t ht=>by
        rw [neg_zero,zero_mul]
        by_cases hle:pathSol b z w t≤pathSol b x w t
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (antitone_sDrift hε hεπ.le hle)) (sub_nonpos.2 hle)
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (antitone_sDrift hε hεπ.le (le_of_not_ge hle))) (sub_nonneg.2 (le_of_not_ge hle))) v hv
    simpa using h
  intro v hv
  rcases eq_or_lt_of_le hv.1 with heq|hpos
  · rw [← heq,add_zero,pathSol,uncSol_zero hb hwc];simp [w,x]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let η := min (ε/2) (δ/2)
    have hη : 0<η := by unfold η;positivity
    have hηε : η<ε := by unfold η;linarith [min_le_left (ε/2) (δ/2)]
    have hz : |(x+η)-x|<ε := by rw [show x+η-x=η by ring,abs_of_pos hη];exact hηε
    have hcut := (hco (s+v) s (s+v) (by linarith) le_rfl _ _ (hold (x+η) hz v hv)).2 (by dsimp [x];linarith)
    have hh := abs_le.1 (hcontract (x+η) v hv)
    rw [show x+η-x=η by ring,abs_of_pos hη] at hh
    have hηδ : η≤δ := by unfold η;linarith [min_le_right (ε/2) (δ/2)]
    linarith [hh.2]
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let η := min (ε/2) (δ/2)
    have hη : 0<η := by unfold η;positivity
    have hηε : η<ε := by unfold η;linarith [min_le_left (ε/2) (δ/2)]
    have hz : |(x-η)-x|<ε := by rw [show x-η-x= -η by ring,abs_neg,abs_of_pos hη];exact hηε
    have hcut := (hco (s+v) s (s+v) (by linarith) le_rfl _ _ (hold (x-η) hz v hv)).1 (by dsimp [x];linarith)
    have hh := abs_le.1 (hcontract (x-η) v hv)
    rw [show x-η-x= -η by ring,abs_neg,abs_of_pos hη] at hh
    have hηδ : η≤δ := by unfold η;linarith [min_le_right (ε/2) (δ/2)]
    linarith [hh.1]

end IGBlueprint.Lib.N21_3
