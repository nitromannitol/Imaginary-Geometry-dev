import IGBlueprint.Lib.N42_1SampleGeometry
import IGBlueprint.Lib.N42_1RawRecords
import IGBlueprint.Lib.N42_1InfiniteGeometry
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N4_6PrefixGeom

/-! Every actual finite closed flow piece is simple when its duration
is positive, has the correct directed chronology at real contacts,
and maps through the preceding live chart with fresh noninitial
points. The infinite completion has the same physical freshness. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SegmentGeometry

open N42_1SampleGeometry N42_1LiveChart N42_1RawRecords N42_1RayProfile
open N42_1InfiniteGeometry

/-- The actual rescaled finite trace reads chronological real records,
including its finite terminal contact. -/
theorem finite_piece_of_core {a : Stage} (hg : a.generated)
    (hI : InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞)≤a.life})
    (hRead : ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→(a.η t).im=0→∃ s,N2_8.NewRecord a s t)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    (a.segment T).start=realPt 0 ∧ (a.segment T).finish=pt (a.η T) ∧
    (a.segment T).trace⊆closure half ∧ pole∉(a.segment T).trace ∧
    (a.segment T).Simple ∧ Outward.recordsOnly (a.segment T) := by
  have hη := N4_3Start.eta_continuous hg
  let R : RawCurve := ⟨fun u=>pt (a.η ((T:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment T=Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q:=R) fun _=>rfl
  let t (u : unitInterval) := ((T:ℝ)*(u:ℝ)).toNNReal
  have ht (u : unitInterval) : (t u:ℝ)=(T:ℝ)*(u:ℝ) :=
    Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg u.2.1)
  have htl (u : unitInterval) : (t u:ℝ≥0∞)≤a.life := by
    have hle : t u≤T := by
      rw [←NNReal.coe_le_coe,ht]
      exact mul_le_of_le_one_right T.coe_nonneg u.2.2
    exact (ENNReal.coe_le_coe.2 hle).trans hTl
  have htlt {u v : unitInterval} (h : u<v) : t u<t v := by
    rw [←NNReal.coe_lt_coe,ht,ht]
    exact mul_lt_mul_of_pos_left h (NNReal.coe_pos.2 hT)
  have hRaw : Function.Injective R := by
    intro u v huv
    have he : t u=t v := hI (htl u) (htl v) (OnePoint.coe_injective huv)
    exact (show StrictMono t from fun _ _ h=>htlt h).injective he
  have hStart : (a.segment T).start=realPt 0 := by
    rw [hseg,N4_3Rep.start_ofRaw]
    change pt (a.η ((T:ℝ)*0).toNNReal)=_
    rw [mul_zero,Real.toNNReal_zero,hg.1.1]
    rfl
  have hFinish : (a.segment T).finish=pt (a.η T) := by
    rw [hseg,N4_3Rep.finish_ofRaw]
    change pt (a.η ((T:ℝ)*1).toNNReal)=_
    rw [mul_one,Real.toNNReal_coe]
  have hTrace : (a.segment T).trace⊆closure half := by
    rw [hseg,N19_2.trace_ofRaw]
    rintro _ ⟨u,rfl⟩
    exact N1_1.pt_mem_cl (hg.2.1 (t u) (htl u))
  have hpole : pole∉(a.segment T).trace := by
    rw [hseg,N19_2.trace_ofRaw]
    rintro ⟨u,he⟩
    exact OnePoint.coe_ne_infty _ he
  refine ⟨hStart,hFinish,hTrace,hpole,by rw [hseg];exact N4_5B.simple_ofRaw hRaw,?_⟩
  rw [hseg]
  apply records_ofRaw hRaw
  intro s u v huv x hx y hy hxu hyv
  have hX : a.η (t u)=(x:ℂ) := OnePoint.coe_injective hxu
  have hY : a.η (t v)=(y:ℂ) := OnePoint.coe_injective hyv
  have huv' := htlt huv
  obtain ⟨e,he⟩ := hRead (t v) (lt_of_le_of_lt bot_le huv')
    (htl v) (by rw [hY];simp)
  have hy' : y∈e.ray := by simpa [hY] using he.2.1
  have hOrder := he.2.2 (t u) huv' (by rw [hX];simp)
  rw [hX,hY,Complex.ofReal_re,Complex.ofReal_re] at hOrder
  cases s <;> cases e <;> simp [Side.ray,Side.sign] at hx hy hy' hOrder ⊢ <;>
    first | linarith | simp [abs_of_neg,abs_of_pos,hx,hy] <;> linarith

theorem finite_piece {k θ : ℝ} {c : SwitchState} {a : Stage} (ha : FlowGood k c θ a)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    (a.segment T).start=realPt 0 ∧ (a.segment T).finish=pt (a.η T) ∧
    (a.segment T).trace⊆closure half ∧ pole∉(a.segment T).trace ∧
    (a.segment T).Simple ∧ Outward.recordsOnly (a.segment T) := by
  obtain ⟨hr,hpos,hβ,hs,hI,hRead,hMarks,hFresh⟩ := ha
  exact finite_piece_of_core hr.2.1 hI hRead hT hTl

/-- The physical old trace is avoided by each noninitial point of a
finite actual piece. -/
theorem finite_fresh {k θ : ℝ} {c : SwitchState} {a : Stage} (ha : FlowGood k c θ a)
    (hc : LiveChart c.toCursor) {T : ℝ≥0} (hTl : (T:ℝ≥0∞)≤a.life) :
    ∀ z∈(a.segment T).trace,z≠realPt 0→c.chart z∉c.past.trace := by
  obtain ⟨hr,hpos,hβ,hs,hI,hRead,hMarks,hFresh⟩ := ha
  intro z hz hn
  rw [N4_6PrefixGeom.trace_segment_generated hr.2.1,Stage.track] at hz
  obtain ⟨v,⟨t,ht,rfl⟩,rfl⟩ := hz
  have htl := (ENNReal.coe_le_coe.2 ht.2).trans hTl
  have hpos' : 0<t := by
    refine pos_iff_ne_zero.2 fun he=>hn ?_
    rw [he,hr.2.1.1.1]
    rfl
  by_cases hH : a.η t∈H
  · exact hc.free _ ⟨_,hH,rfl⟩
  · have hm : (a.η t).im=0 := le_antisymm (le_of_not_gt hH) (hr.2.1.2.1 t htl)
    have he : a.η t=((a.η t).re:ℂ) := Complex.ext (by simp) (by simpa using hm)
    change c.chart (pt (a.η t))∉c.past.trace
    rw [he]
    exact hFresh t hpos' htl _ he

/-- The pole of an infinite completion is untouched by the finite old
trace. Every finite point is checked on the same actual stage. -/
theorem infinite_fresh {k θ : ℝ} {c : SwitchState} {a : Stage} (ha : FlowGood k c θ a)
    (hc : LiveChart c.toCursor) (hL : a.life=⊤) :
    ∀ z∈a.path.trace,z≠realPt 0→c.chart z∉c.past.trace := by
  obtain ⟨hr,hpos,hβ,hs,hI,hRead,hMarks,hFresh⟩ := ha
  let p := N1_1.rawOf (N4_3Start.fromTime_continuousOn hr.2.1)
  have hp : a.path=Curve.ofRaw p := N1_1.ofFun_eq_rawOf _
  intro z hz hn
  rw [hp,N19_2.trace_ofRaw] at hz
  obtain ⟨u,rfl⟩ := hz
  change c.chart (a.fromTime u)∉c.past.trace
  by_cases hu : (u:ℝ)=1
  · rw [hu,N4_5I.fromTime_one hL,hc.infinity]
    exact hc.finitePast
  · have hul : (u:ℝ)<1 := lt_of_le_of_ne u.2.2 hu
    rw [N4_5I.fromTime_lt hL hul]
    let t := ((u:ℝ)/(1-u)).toNNReal
    have htl : (t:ℝ≥0∞)≤a.life := by rw [hL];exact le_top
    have ht : 0<t := by
      refine pos_iff_ne_zero.2 fun he=>hn ?_
      change a.fromTime u=realPt 0
      rw [N4_5I.fromTime_lt hL hul,show ((u:ℝ)/(1-u)).toNNReal=0 from he,hr.2.1.1.1]
      rfl
    by_cases hH : a.η t∈H
    · exact hc.free _ ⟨_,hH,rfl⟩
    · have hm : (a.η t).im=0 := le_antisymm (le_of_not_gt hH) (hr.2.1.2.1 t htl)
      have he : a.η t=((a.η t).re:ℂ) := Complex.ext (by simp) (by simpa using hm)
      change c.chart (pt (a.η t))∉c.past.trace
      rw [he]
      exact hFresh t ht htl _ he

end IGBlueprint.Lib.N42_1SegmentGeometry

#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.finite_piece
#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.finite_fresh

#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.infinite_fresh

#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.finite_piece_of_core
