import IGBlueprint.Lib.N76_1ChartBuffer
import IGBlueprint.Lib.N76_1ClassMixture

/-! A local chart circle together with all nearby centers and radii
belongs to a single analytic class, with a genuine compact source
buffer. This supplies continuity of the common zero-width reader
without a separate event for each chart or radius. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1ChartLocal
open N76_1CircleIndex N76_1CommonReadings N76_1ChartIndex N76_1ChartBuffer
open N76_1ChartGeometry N76_1ZeroWidth N76_1ClassMixture N76_1CirclePatch

def chartAt {V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    (q : ℂ×ℝ) : CurveIndex :=
  if h : q∈circleDomain V then chartCurve hF h.1.le h.2 else 0

theorem chartAt_eq {V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z r⊆points V) :
    chartAt hF (z,r)=chartCurve hF hr.le hB := by simp [chartAt,circleDomain,hr,hB]

/-- A fixed small source disk has one analytic class with a buffer for
all the neighboring circles and their whole source disks. -/
theorem local_class {U V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z (4*r)⊆points V) :
    ∃ p : Parameters,∀ w∈closedBall z (r/4),∀ s∈Icc (r/2) (3*r/2),
      closedBall w (s+ r/4)⊆closedBall z (4*r) ∧
      MapsTo F (closedBall w (s+r/4)) (buffer U (imageBound p) (bufferWidth p)) ∧
      (chartAt hF (w,s),bufferWidth p)∈analyticClass U p 0 := by
  let K := closedBall z (4*r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hBound⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hB)
  obtain ⟨m,hm0,hChord⟩ := lower_chord V.isOpen hK hB hF hi
  have hImage : IsCompact (F '' K) := hK.image_of_continuousOn (hF.continuousOn.mono hB)
  obtain ⟨τ,hτ,hτU⟩ := hImage.exists_thickening_subset_open U.isOpen (image_subset_iff.2 (hm.mono_left hB))
  obtain ⟨p,hRad,hBnd,ha,hLow,_⟩ := choose_chart_parameters B 0 (a:=τ/2) (ℓ:=m*r) (half_pos hτ) (mul_pos hm0 hr)
  have hBuf : MapsTo F K (buffer U (imageBound p) (bufferWidth p)) := by
    intro v hv
    refine ⟨?_,mem_iInter.2 fun y=>?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (hBound v hv).trans hBnd
    · change 2*bufferWidth p≤dist (F v) y.val
      have hh : τ≤dist (F v) y.val := by
        by_contra hn
        apply y.property
        apply hτU
        exact mem_thickening_iff.2 ⟨F v,mem_image_of_mem F hv,by rw [dist_comm];exact lt_of_not_ge hn⟩
      linarith
  refine ⟨p,fun w hw s hs=>?_⟩
  have hs0 : 0 < s := (half_pos hr).trans_le hs.1
  have hSub : closedBall w (s+r/4)⊆K := by
    intro y hy
    change dist y z≤4*r
    exact (dist_triangle y w z).trans (by linarith [mem_closedBall.1 hy,mem_closedBall.1 hw,hs.2])
  have hExt : closedBall w (s*(extensionRadius p:ℝ))⊆K := by
    rw [hRad]
    intro y hy
    change dist y z≤4*r
    exact (dist_triangle y w z).trans (by linarith [mem_closedBall.1 hy,mem_closedBall.1 hw,hs.2])
  have hSmall : closedBall w s⊆K := (closedBall_subset_closedBall (by linarith)).trans hSub
  have hW : closedBall w s⊆points V := hSmall.trans hB
  refine ⟨hSub,hBuf.mono_left hSub,?_⟩
  rw [chartAt_eq hF hs0 hW]
  have hSec : ∀ y∈closedBall w s,∀ y'∈closedBall w s,
      chordBound p*(1/2:ℝ)^0/s*‖y-y'‖≤‖F y-F y'‖ := by
    intro y hy y' hy'
    have hp : chordBound p/s ≤ m := (div_le_iff₀ hs0).2 (hLow.trans (by nlinarith [mul_nonneg hm0.le (sub_nonneg.2 hs.1)]))
    simp only [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (hChord y (hSmall hy) y' (hSmall hy'))
  exact chartCurve_good hF hs0 (by rw [hRad];norm_num) (hExt.trans hB)
    (fun y hy=>(hBound y (hExt hy)).trans hBnd) (hBuf.mono_left hSmall) hSec
    (by unfold bufferWidth;positivity) le_rfl

/-- Continuity of the actual image-circle indices on the same buffered rectangle. -/
theorem continuous_local_index {V : Window} {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r : ℝ} (hr : 0<r)
    (hB : closedBall z (4*r)⊆points V) :
    ContinuousOn (chartAt hF) (closedBall z (r/4)×ˢIcc (r/2) (3*r/2)) := by
  let K := closedBall z (4*r)
  let A := closedBall z (r/4)×ˢIcc (r/2) (3*r/2)
  have hSmall (q : ℂ×ℝ) (hq : q∈A) : closedBall q.1 q.2⊆K := by
    intro y hy
    change dist y z≤4*r
    exact (dist_triangle y q.1 z).trans (by linarith [mem_closedBall.1 hy,mem_closedBall.1 hq.1,hq.2.2])
  intro q hq
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := chartCurve_modulus hF (isCompact_closedBall _ _) hB ε hε
  refine ⟨δ/2,half_pos hδ,fun q' hq' hd=>?_⟩
  rw [chartAt_eq hF ((half_pos hr).trans_le hq'.2.1) ((hSmall q' hq').trans hB),
    chartAt_eq hF ((half_pos hr).trans_le hq.2.1) ((hSmall q hq).trans hB)]
  apply hMod _ _ _ _ ((half_pos hr).trans_le hq'.2.1).le ((half_pos hr).trans_le hq.2.1).le
    (hSmall q' hq') (hSmall q hq)
  have h₁ : dist q'.1 q.1≤dist q' q := dist_fst_le _ _
  have h₂ : dist q'.2 q.2≤dist q' q := dist_snd_le _ _
  rw [dist_eq_norm] at h₁
  rw [Real.dist_eq] at h₂
  linarith

/-- Chart indices, and hence the literal zero-width readings, vary
continuously on the local rectangular neighborhood from local_class. -/
theorem continuous_local_raw {U V : Window} {g : Fld U} (hg : Common U g)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r : ℝ} (hr : 0<r)
    (hB : closedBall z (4*r)⊆points V) (p : Parameters)
    (hClass : ∀ w∈closedBall z (r/4),∀ s∈Icc (r/2) (3*r/2),
      (chartAt hF (w,s),bufferWidth p)∈analyticClass U p 0) :
    ContinuousOn (fun q : ℂ×ℝ=>rawRead g (chartAt hF q)) (closedBall z (r/4)×ˢIcc (r/2) (3*r/2)) := by
  let A := closedBall z (r/4)×ˢIcc (r/2) (3*r/2)
  have hIndex := continuous_local_index hF hr hB
  obtain ⟨_,_,hExt⟩ := hg p
  obtain ⟨G,hG,hEq,_⟩ := hExt 0
  let T (a : A) : closure (analyticClass U p 0) :=
    ⟨(chartAt hF a.val,0),zero_mem_closure (by unfold bufferWidth;positivity) (hClass _ a.2.1 _ a.2.2)⟩
  have hT : Continuous T := ((continuousOn_iff_continuous_restrict.1 hIndex).prodMk continuous_const).subtype_mk _
  rw [continuousOn_iff_continuous_restrict]
  exact (hG.continuous.comp hT).congr fun a=>(rawRead_eq_extension (by unfold bufferWidth;positivity) g G hG.continuous hEq (hClass _ a.2.1 _ a.2.2)).symm

end IGBlueprint.Lib.N76_1ChartLocal

#print axioms IGBlueprint.Lib.N76_1ChartLocal.chartAt
#print axioms IGBlueprint.Lib.N76_1ChartLocal.local_class
#print axioms IGBlueprint.Lib.N76_1ChartLocal.continuous_local_raw
