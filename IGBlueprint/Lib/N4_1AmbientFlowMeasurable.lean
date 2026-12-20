import IGBlueprint.Lib.N4_1AmbientNormalizedActive

/-! Joint Borel forward readings at live spatial points, with zero
after swallowing, for a continuously driven sample path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}

def ambientLiveForward (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (z : ℂ) (u : ℝ) : ℂ :=
  if z∈H\fwdHull (Ito.rpath (W · ω)) (max u 0) then fwdMap (Ito.rpath (W · ω)) (max u 0) z else 0

theorem ambient_live_forward_fixed (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (t : ℝ≥0) : Measurable (fun p : ℂ × Ω => ambientLiveForward W p.2 p.1 t) := by
  let F := Filtration.const ℝ≥0 mΩ le_rfl
  have hWa : AdaptedBefore F (fun _ => ⊤) W := by
    intro u A hA
    have h : MeasurableSet {ω : Ω | (u:ℝ≥0∞)<⊤} := by simp
    exact h.inter (hWm u hA)
  have hGc : ∀ ω∈(univ:Set Ω), ContinuousOn (W · ω) {s | (s:ℝ≥0∞)<⊤} :=
    fun ω _ => (hWc ω).continuousOn
  letI : MeasurableSpace C(Icc (0:ℝ) (t:ℝ),ℝ) := borel _
  haveI : BorelSpace C(Icc (0:ℝ) (t:ℝ),ℝ) := ⟨rfl⟩
  let path (ω : Ω) := Ito.drvPathMap W (fun _ => ⊤) univ hGc t ω
  have hp := WangWu.measurable_pair_drvPathMap hWa hGc MeasurableSet.univ t
  have hm := (WangWu.measurable_fwdMap_alivePath t.coe_nonneg).comp hp
  have he : (fun p : ℂ × Ω => ambientLiveForward W p.2 p.1 t) =
      fun p => (WangWu.alivePath t.coe_nonneg).indicator
        (fun q => fwdMap (extIccPath t.coe_nonneg q.2) t q.1) (p.1,path p.2) := by
    funext q
    let U := extIccPath t.coe_nonneg (path q.2)
    let w := Ito.rpath (W · q.2)
    have hU : Continuous U := continuous_extIccPath _ _
    have hw : Continuous w := (hWc q.2).comp continuous_real_toNNReal
    have hprefix : EqOn U w (Icc 0 (t:ℝ)) :=
      Ito.extIccPath_drvPathMap_eqOn hGc ⟨mem_univ _,ENNReal.coe_lt_top⟩
    have hAlive : q.1∈H\fwdHull w t ↔ (q.1,path q.2)∈WangWu.alivePath t.coe_nonneg := by
      change q.1∈H\fwdHull w t ↔ q.1∈H\fwdHull U t
      by_cases hz : q.1∈H
      · rw [←ambient_pk_neg_iff_active hw t.coe_nonneg hz,←ambient_pk_neg_iff_active hU t.coe_nonneg hz,
          ambient_pk_closed_congr hU hw hz t.coe_nonneg le_rfl hprefix]
      · simp [hz]
    unfold ambientLiveForward
    rw [max_eq_left t.coe_nonneg]
    by_cases hz : q.1∈H\fwdHull w t
    · rw [if_pos hz,indicator_of_mem (hAlive.1 hz)]
      exact (Ito.fwdMap_congr_of_eqOn_of_le hprefix le_rfl).symm
    · rw [if_neg hz,indicator_of_notMem (fun h => hz (hAlive.2 h))]
  rw [he]
  exact hm

theorem ambient_live_forward_rightCont (hWc : ∀ ω, Continuous (W · ω)) (ω : Ω) (z : ℂ) (u : ℝ) :
    ContinuousWithinAt (ambientLiveForward W ω z) (Ici u) u := by
  let w := Ito.rpath (W · ω)
  have hw : Continuous w := (hWc ω).comp continuous_real_toNNReal
  by_cases hz : z∈H
  swap
  · have he : ambientLiveForward W ω z = fun _ => 0 := by
      funext t
      simp [ambientLiveForward,hz]
    rw [he]
    exact continuousWithinAt_const
  rcases lt_or_ge u 0 with hu|hu
  · have hev : ambientLiveForward W ω z =ᶠ[𝓝[Ici u] u] fun _ => ambientLiveForward W ω z u := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with t ht
      simp only [ambientLiveForward,max_eq_right (show t<0 from ht).le,max_eq_right hu.le]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  by_cases hlt : ENNReal.ofReal u<swallowTime w z
  · obtain ⟨t,hut,ht⟩ := exists_time_between hu hlt
    have ht0 : 0≤t := hu.trans hut.le
    have hLive := mem_compl_hull hz ht
    have hc := Ito.continuousOn_fwdMap_time' hw ht0 hLive
    have hc' : ContinuousOn (ambientLiveForward W ω z) (Icc 0 t) := by
      refine hc.congr fun s hs => ?_
      have hlt' := (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht
      have hlive : z∈H\fwdHull w s := mem_compl_hull hz hlt'
      change (if z∈H\fwdHull w (max s 0) then fwdMap w (max s 0) z else 0)=_
      rw [max_eq_left hs.1,if_pos hlive]
    have hnhds : Icc 0 t∈𝓝[Ici u] u :=
      mem_of_superset (Ico_mem_nhdsGE hut) fun r hr => ⟨hu.trans hr.1,hr.2.le⟩
    exact (hc'.continuousWithinAt ⟨hu,hut.le⟩).mono_of_mem_nhdsWithin hnhds
  · have hzero (s : ℝ) (hs : u ≤ s) : ambientLiveForward W ω z s=0 := by
      unfold ambientLiveForward
      rw [max_eq_left (hu.trans hs),if_neg]
      intro h
      exact h.2 ⟨hz,(not_lt.1 hlt).trans (ENNReal.ofReal_le_ofReal hs)⟩
    exact continuousWithinAt_const.congr (fun s hs => hzero s hs) (hzero u le_rfl)

theorem ambient_live_forward_joint (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) :
    Measurable (fun p : ℝ × (ℂ × Ω) => ambientLiveForward W p.2.2 p.2.1 p.1) := by
  have hm (u : ℝ) : Measurable (fun p : ℂ × Ω => ambientLiveForward W p.2 p.1 u) := by
    have he : (fun p : ℂ × Ω => ambientLiveForward W p.2 p.1 u)=
        fun p => ambientLiveForward W p.2 p.1 u.toNNReal := by
      funext p
      have hmax : (u.toNNReal:ℝ)=max u 0 := by
        by_cases h : 0≤u
        · rw [Real.coe_toNNReal _ h,max_eq_left h]
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge h),NNReal.coe_zero,max_eq_right (le_of_not_ge h)]
      simp only [ambientLiveForward,hmax,max_self, max_eq_left (le_max_right u 0)]
    rw [he]
    exact ambient_live_forward_fixed hWm hWc _
  have hre : Measurable (fun p : ℝ × (ℂ × Ω) => (ambientLiveForward W p.2.2 p.2.1 p.1).re) :=
    measurable_uncurry_of_rightCont (fun u => Complex.measurable_re.comp (hm u))
      (fun p u => Complex.continuous_re.continuousAt.comp_continuousWithinAt (ambient_live_forward_rightCont hWc p.2 p.1 u))
  have him : Measurable (fun p : ℝ × (ℂ × Ω) => (ambientLiveForward W p.2.2 p.2.1 p.1).im) :=
    measurable_uncurry_of_rightCont (fun u => Complex.measurable_im.comp (hm u))
      (fun p u => Complex.continuous_im.continuousAt.comp_continuousWithinAt (ambient_live_forward_rightCont hWc p.2 p.1 u))
  have he : (fun p : ℝ × (ℂ × Ω) => ambientLiveForward W p.2.2 p.2.1 p.1)=
      fun p => ((ambientLiveForward W p.2.2 p.2.1 p.1).re:ℂ)+((ambientLiveForward W p.2.2 p.2.1 p.1).im:ℂ)*I := by
    funext p
    exact (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.measurable_ofReal.comp hre).add ((Complex.measurable_ofReal.comp him).mul_const I)

end IGBlueprint.Lib.N4_1
