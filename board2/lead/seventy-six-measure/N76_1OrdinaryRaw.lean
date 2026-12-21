import IGBlueprint.Lib.N76_1CommonReadings
import IGBlueprint.Lib.N76_1ChartIndex
import IGBlueprint.Lib.N76_1SourceMixture
import IGBlueprint.Lib.N76_1CirclePatch

/-! On the common analytic event the physical Euclidean circle readings
are exactly the original guarded limits, continuously in center and
positive radius on every available ball of the bounded domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper
open scoped Classical

namespace IGBlueprint.Lib.N76_1OrdinaryRaw

open N76_1CircleIndex N76_1CommonReadings N76_1ZeroWidth N76_1ChartIndex
  N76_1SourceMixture N76_1CircleRead N76_1CirclePatch

/-- The full uniform circle is represented with its original source
angle, with no auxiliary randomness. -/
def ordinaryCurve (z : ℂ) (r : ℝ) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u=>z+r • u.val,by fun_prop⟩

theorem ordinaryCurve_apply (z : ℂ) (r : ℝ) (u : UnitCircle) : ordinaryCurve z r u=z+r • u.val := rfl

theorem continuous_ordinaryCurve : Continuous (fun p : ℂ×ℝ=>ordinaryCurve p.1 p.2) := by
  apply Metric.continuous_iff.2
  intro p ε hε
  refine ⟨ε/4,by positivity,fun q hq=>?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : 0≤ε/2)).2 fun u=>?_) (half_lt_self hε)
  have hu : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  have hp1 : dist q.1 p.1<ε/4 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
  have hp2 : dist q.2 p.2<ε/4 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
  rw [dist_eq_norm] at hp1
  rw [Real.dist_eq] at hp2
  rw [dist_eq_norm,ordinaryCurve_apply,ordinaryCurve_apply,
    show q.1+q.2 • u.val-(p.1+p.2 • u.val)=(q.1-p.1)+(q.2-p.2) • u.val by rw [sub_smul];abel]
  exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs,hu,mul_one];linarith)

/-- The Borel extension of the parametrized ordinary curve pushes the
unit circle to the actual physical circle. -/
theorem ordinary_circle_law (z : ℂ) (r s : ℝ) :
    (circleUnif 0 1).map (circleEval (ordinaryCurve z r,s))=circleUnif z r := by
  rw [←circle_map z r]
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ u∂circleUnif 0 1,‖u‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with u hu
  let v : UnitCircle := ⟨u,by simpa [mem_sphere,dist_zero_right] using hu⟩
  change circleEval (ordinaryCurve z r,s) v.val=z+r • v.val
  rw [circleEval_coe]
  rfl

theorem ordinary_smooth_read {U : Window} (g : Fld U) (z : ℂ) (r : ℝ) (n : ℕ) :
    smoothRead g (ordinaryCurve z r) ((n:ℝ)+1)⁻¹=g (circleTest (U:=U) z r n) := by
  unfold smoothRead
  rw [ordinary_circle_law,←circle_map z r,literal_kernel]
  rfl

/-- The ordinary local parameter region has a strict geographic buffer,
a strict lower radius, and a uniform upper bound of the entire extension. -/
def ordinaryRegion (U : Window) (p : Parameters) : Set (ℂ×ℝ) :=
  {q | chordBound p<q.2 ∧ ‖q.1‖+q.2*(extensionRadius p:ℝ)<imageBound p ∧
    q.2+2*bufferWidth p<infDist q.1 (points U)ᶜ}

theorem isOpen_ordinaryRegion (U : Window) (p : Parameters) : IsOpen (ordinaryRegion U p) := by
  unfold ordinaryRegion
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt (continuous_fst.norm.add (continuous_snd.mul continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_snd.add continuous_const) ((continuous_infDist_pt _).comp continuous_fst)))

theorem ordinaryRegion_good {U : Window} {p : Parameters} {q : ℂ×ℝ} (hq : q∈ordinaryRegion U p)
    {s : ℝ} (hs : 0 < s) (hsa : s≤bufferWidth p) :
    (ordinaryCurve q.1 q.2,s)∈analyticClass U p 0 := by
  have hm : 0<chordBound p := by unfold chordBound comparisonFactor;positivity
  have hr : 0<q.2 := hm.trans hq.1
  have hR : 1≤(extensionRadius p:ℝ) := by
    unfold extensionRadius
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hbound : q.2≤q.2*(extensionRadius p:ℝ) := le_mul_of_one_le_right hr.le hR
  have hu (u : UnitCircle) : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  refine ⟨⟨hs,hsa⟩,fun u=>?_,fun u v=>?_,fun w=>q.1+q.2 • w,by fun_prop,?_,fun _=>rfl⟩
  · change q.1+q.2 • u.val∈buffer U (imageBound p) (bufferWidth p)
    refine ⟨?_,mem_iInter.2 fun w=>?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one];linarith [hq.2.1])
    · change 2*bufferWidth p≤dist (q.1+q.2 • u.val) w.val
      have hd := (infDist_le_dist_of_mem w.property : infDist q.1 (points U)ᶜ≤dist q.1 w.val)
      have htri := dist_triangle q.1 (q.1+q.2 • u.val) w.val
      have he : dist q.1 (q.1+q.2 • u.val)=q.2 := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
      rw [he] at htri
      linarith [hq.2.2]
  · simp only [pow_zero,mul_one,ordinaryCurve_apply]
    rw [show q.1+q.2 • u.val-(q.1+q.2 • v.val)=q.2 • (u.val-v.val) by rw [smul_sub];abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hq.1.le (norm_nonneg _)
  · intro w hw
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      have hh : ‖w‖≤(extensionRadius p:ℝ) := by simpa [mem_closedBall,dist_zero_right] using hw
      linarith [mul_le_mul_of_nonneg_left hh hr.le,hq.2.1])

/-- Every available positive-radius physical circle belongs to one of the
countable open ordinary regions. The bounded-domain complement is nonempty. -/
theorem exists_ordinaryRegion {U : Window} (hUc : (points U)ᶜ.Nonempty)
    {q : ℂ×ℝ} (hq : q∈circleDomain U) : ∃ p : Parameters,q∈ordinaryRegion U p := by
  obtain ⟨w,hw,he⟩ := U.isOpen.isClosed_compl.exists_infDist_eq_dist hUc q.1
  have hgap : q.2<infDist q.1 (points U)ᶜ := by
    by_contra hn
    have hd : dist w q.1≤q.2 := by
      rw [dist_comm,←he]
      exact le_of_not_gt hn
    exact hw (hq.2 (mem_closedBall.2 hd))
  obtain ⟨B,hB⟩ := exists_nat_gt (‖q.1‖+2*q.2)
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt (show 0<(infDist q.1 (points U)ᶜ-q.2)/2 by linarith)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hq.1
  let p : Parameters := ![0,B,a,0,m]
  refine ⟨p,?_⟩
  have ha' : ((a:ℝ)+1)⁻¹<(infDist q.1 (points U)ᶜ-q.2)/2 := by simpa [one_div] using ha
  have hm' : ((m:ℝ)+1)⁻¹<q.2 := by simpa [one_div] using hm
  have hm'' : (2*4*((m:ℝ)+1))⁻¹≤((m:ℝ)+1)⁻¹ := by
    apply inv_le_inv_of_le₀ (by positivity)
    nlinarith [show 0≤(m:ℝ) by positivity]
  change chordBound p<q.2 ∧ ‖q.1‖+q.2*(extensionRadius p:ℝ)<imageBound p ∧ _
  refine ⟨?_,?_,?_⟩
  · exact (show chordBound p≤((m:ℝ)+1)⁻¹ by simpa [p,chordBound,comparisonFactor] using hm'').trans_lt hm'
  · simp [p,extensionRadius,imageBound]
    linarith
  · simp [p,bufferWidth]
    linarith

/-- On an entire open ordinary region the canonical raw value is a
continuous reading of a single extension, including the literal
source-smoothed sequence and the guarded choice in the frozen statement. -/
theorem ordinaryRegion_read {U : Window} {g : Fld U} (hg : Common U g) (p : Parameters) :
    ContinuousOn (fun q : ℂ×ℝ=>quantumCircle g q.1 q.2) (ordinaryRegion U p) ∧
    ∀ q∈ordinaryRegion U p,Tendsto (fun n=>g (circleTest (U:=U) q.1 q.2 n)) atTop
      (𝓝 (quantumCircle g q.1 q.2)) := by
  obtain ⟨M,hM,hall⟩ := hg p
  obtain ⟨G,hG,he,hmod⟩ := hall 0
  have ha : 0<bufferWidth p := by unfold bufferWidth;positivity
  let C := ordinaryRegion U p
  let A (q : C) : closure (analyticClass U p 0) :=
    ⟨(ordinaryCurve q.1.1 q.1.2,0),zero_mem_closure ha (ordinaryRegion_good q.2 ha le_rfl)⟩
  have hAc : Continuous A := ((continuous_ordinaryCurve.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
  have hlim (q : C) : Tendsto (fun n=>g (circleTest (U:=U) q.1.1 q.1.2 n)) atTop (𝓝 (G (A q))) := by
    have hgood := ordinaryRegion_good q.2 ha le_rfl
    have hUniform := uniform_reading_limit ha g G hG he
    have hGread : rawRead g (ordinaryCurve q.1.1 q.1.2)=G (A q) := rawRead_eq_extension ha g G hG.continuous he hgood
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hUniform ε hε
    filter_upwards [scales_limit.eventually (Iio_mem_nhds (lt_min hδ ha))] with n hn
    rw [←ordinary_smooth_read,←hGread]
    exact hd _ _ (ordinaryRegion_good q.2 (by positivity) ((lt_min_iff.1 hn).2.le)) (lt_min_iff.1 hn).1
  have hEq (q : C) : quantumCircle g q.1.1 q.1.2=G (A q) := by
    have hm : 0<chordBound p := by unfold chordBound comparisonFactor;positivity
    have hr : 0<q.1.2 := hm.trans q.2.1
    have hguard : circleTerm g q.1.1 q.1.2=ᶠ[atTop] fun n=>g (circleTest (U:=U) q.1.1 q.1.2 n) := by
      filter_upwards [scales_limit.eventually (Iio_mem_nhds ha)] with n hn
      unfold circleTerm
      refine if_pos ⟨hr,fun w hw=>?_⟩
      by_contra hwu
      have hh := infDist_le_dist_of_mem (x:=q.1.1) hwu
      rw [dist_comm] at hh
      linarith [mem_closedBall.1 hw,q.2.2.2]
    exact scalarLimit_eq ((hlim q).congr' hguard.symm)
  refine ⟨?_,fun q hq=>?_⟩
  · apply continuousOn_iff_continuous_restrict.2
    exact (hG.continuous.comp hAc).congr fun q=>(hEq q).symm
  · rw [hEq (⟨q,hq⟩:C)]
    exact hlim ⟨q,hq⟩

/-- One event supplies raw limits and joint continuity of all physical
ordinary circles, even when their centers and radii are sample selected. -/
theorem common_ordinary_raw {U : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty) (hg : Common U g) :
    ContinuousOn (fun q : ℂ×ℝ=>quantumCircle g q.1 q.2) (circleDomain U) ∧
    ∀ z r,(z,r)∈circleDomain U→Tendsto (fun n=>g (circleTest (U:=U) z r n)) atTop (𝓝 (quantumCircle g z r)) := by
  refine ⟨?_,fun z r hzr=>?_⟩
  · intro q hq
    obtain ⟨p,hp⟩ := exists_ordinaryRegion hUc hq
    exact (((ordinaryRegion_read hg p).1 q hp).continuousAt ((isOpen_ordinaryRegion U p).mem_nhds hp)).continuousWithinAt
  · obtain ⟨p,hp⟩ := exists_ordinaryRegion hUc hzr
    exact (ordinaryRegion_read hg p).2 (z,r) hp

end IGBlueprint.Lib.N76_1OrdinaryRaw

#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinaryCurve
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinaryCurve_apply
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.continuous_ordinaryCurve
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinary_circle_law
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinary_smooth_read
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinaryRegion
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.isOpen_ordinaryRegion
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinaryRegion_good
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.exists_ordinaryRegion
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.ordinaryRegion_read
#print axioms IGBlueprint.Lib.N76_1OrdinaryRaw.common_ordinary_raw
