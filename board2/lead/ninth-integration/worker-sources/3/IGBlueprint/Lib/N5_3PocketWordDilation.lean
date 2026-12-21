import IGBlueprint.Lib.N5_3PocketChartLaw
import IGBlueprint.Lib.N61_1K

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- The threshold read is equivariant under a positive rescaling of the
positive coordinate, including root increments and omitted thresholds. -/
theorem pullThreshold_dilation {a : ℝ} (ha : 0 < a) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    (hG : ContinuousOn G (Ioi 0)) (mG : StrictMonoOn G (Ioi 0))
    (he : ∀ r > 0, F r = G (a*r)) (x : ℝ) :
    pullThreshold G x = (pullThreshold F x).map (fun r => a*r) := by
  rcases pullThreshold_spec hF mF x with ⟨r,hr,hx,hr'⟩ | ⟨hr',hx⟩ | ⟨hr',hx⟩
  · have hg : G (a*r) = x := (he r hr).symm.trans hx
    rw [hr']
    rcases pullThreshold_spec hG mG x with ⟨t,ht,htx,ht'⟩ | ⟨ht',htx⟩ | ⟨ht',htx⟩
    · have e := mG.injOn ht (mul_pos ha hr) (htx.trans hg.symm)
      rw [ht',e]
      rfl
    · exact ((htx (a*r) (mul_pos ha hr)).ne hg.symm).elim
    · exact ((htx (a*r) (mul_pos ha hr)).ne hg).elim
  · have h' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : x < G t := by
      have h := hx (t/a) (div_pos ht ha)
      rw [he _ (div_pos ht ha),mul_div_cancel₀ _ ha.ne'] at h
      exact h
    rw [hr']
    rcases pullThreshold_spec hG mG x with ⟨t,ht,htx,ht'⟩ | ⟨ht',htx⟩ | ⟨ht',htx⟩
    · exact ((h' t ht).ne htx.symm).elim
    · rw [ht',Option.map_some,mul_zero]
    · exact ((htx 1 (by norm_num)).not_gt (h' 1 (by norm_num))).elim
  · have h' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : G t < x := by
      have h := hx (t/a) (div_pos ht ha)
      rw [he _ (div_pos ht ha),mul_div_cancel₀ _ ha.ne'] at h
      exact h
    rw [hr']
    rcases pullThreshold_spec hG mG x with ⟨t,ht,htx,ht'⟩ | ⟨ht',htx⟩ | ⟨ht',htx⟩
    · exact ((h' t ht).ne htx).elim
    · exact ((htx 1 (by norm_num)).not_gt (h' 1 (by norm_num))).elim
    · rw [ht']
      rfl

theorem sortedPullMarks_dilation {a : ℝ} (ha : 0 < a) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    (hG : ContinuousOn G (Ioi 0)) (mG : StrictMonoOn G (Ioi 0))
    (he : ∀ r > 0, F r = G (a*r)) (l : Marks) :
    sortedPullMarks G l = (sortedPullMarks F l).map (fun m => (a*m.1,m.2)) := by
  have h (l : Marks) : pullMarks G l = (pullMarks F l).map (fun m => (a*m.1,m.2)) := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      unfold pullMarks at ih ⊢
      simp only [List.filterMap_cons]
      rw [pullThreshold_dilation ha hF mF hG mG he]
      cases h : pullThreshold F |m.1| <;> simp [h,ih]
  unfold sortedPullMarks
  rw [h, List.map_mergeSort]
  intro x _ y _
  simp [mul_le_mul_iff_of_pos_left ha]

/-- The concrete pocket words in two coordinate charts are exactly
related by the rescaling, including repeated coordinates. -/
theorem pocketWord_dilation {p q : Pocket} {c : Curve} (hp : p.ofChord c) (hq : q.ofChord c)
    {a : ℝ} (ha : 0 < a) (hs : p.side = q.side)
    (hchart : EqOn p.chart (q.chart ∘ dilation a) (closure half))
    (w : Word) (b : ℝ) : pocketWord q w b = N61_1.wdil a (pocketWord p w b) := by
  have he (r : ℝ) (hr : 0 < r) : pocketRadius p r = pocketRadius q (a*r) := by
    have h := hchart (N9_8.realPt_mem_closure_half (p.side.sign*r))
    rw [Function.comp_apply,N61_1.dilation_realPt,hs,show a*(q.side.sign*r) = q.side.sign*(a*r) by ring] at h
    unfold pocketRadius Pocket.atReal
    rw [hs,h]
  have h := sortedPullMarks_dilation ha (continuousOn_pocketRadius hp)
    (strictMonoOn_pocketRadius hp (pocket_atReal_strictMono hp)) (continuousOn_pocketRadius hq)
    (strictMonoOn_pocketRadius hq (pocket_atReal_strictMono hq)) he (w.atSide p.side)
  unfold pocketWord N61_1.wdil
  rw [←hs,h]
  cases p.side <;> simp [Side.select,Word.atSide,List.map_map,Function.comp_def,mul_neg]

end IGBlueprint.Lib.N5_3
