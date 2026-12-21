import IGBlueprint.Lib.N42_1RawRecords
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6PathTip

/-! The actual closed finite segment retains the ordinary-strand
simplicity and chronological real record property, including when the
cut is its natural lifetime. Its zero-length case is a pause. -/

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SegmentGeometry

open N4_3Rep N4_5B N42_1RawRecords

/-- The continuous finite segment has its literal rooted endpoints,
without relying on an alive prefix at a strictly earlier horizon. -/
theorem segment_endpoints {a : Stage} (hg : a.generated) (T : ℝ≥0) :
    (a.segment T).start=realPt 0 ∧ (a.segment T).finish=pt (a.η T) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  let p : RawCurve := ⟨fun u=>pt (a.η ((T:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have he : a.segment T=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q:=p) fun _=>rfl
  rw [he,start_ofRaw,finish_ofRaw]
  constructor
  · change pt (a.η ((T:ℝ)*0).toNNReal)=realPt 0
    simp [hg.1.1,realPt]
  · change pt (a.η ((T:ℝ)*1).toNNReal)=pt (a.η T)
    simp

/-- At the closed horizon every actual finite trace is finite and lies
in the closed half-plane. If positive, its raw traversal is injective;
the canonical normalization preserves strict real-record order. -/
theorem segment_geometry {a : Stage} (hg : a.generated) {T : ℝ≥0} (hTl : (T:ℝ≥0∞)≤a.life)
    (hI : InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞)≤a.life})
    (hrec : ∀ t : ℝ≥0,0<t → (t:ℝ≥0∞)≤a.life → (a.η t).im=0 → ∃ s, NewRecord a s t) :
    (a.segment T).trace⊆closure half ∧ pole∉(a.segment T).trace ∧
      ((a.segment T).Nontrivial→(a.segment T).Simple) ∧ Outward.recordsOnly (a.segment T) := by
  have htrace := N4_6PrefixGeom.trace_segment_generated hg T
  refine ⟨?_,?_,?_⟩
  · rw [htrace]
    rintro _ ⟨z,⟨t,ht,rfl⟩,rfl⟩
    exact N1_1.pt_mem_cl (N4_6PathTip.eta_mem_Hbar hg t)
  · rw [htrace]
    rintro ⟨z,hz,he⟩
    exact OnePoint.coe_ne_infty z he
  by_cases hT : T=0
  · subst T
    have ht : (a.segment 0).trace={realPt 0} := by
      rw [N4_6PrefixGeom.trace_segment_generated hg,Stage.track,Icc_self,image_singleton,hg.1.1,image_singleton]
      rfl
    constructor
    · intro h
      rcases h with ⟨x,hx,y,hy,hne⟩
      exact False.elim (hne ((mem_singleton_iff.1 (ht ▸ hx)).trans (mem_singleton_iff.1 (ht ▸ hy)).symm))
    · intro s u hu v hv huv x hx y hy hxu hyv
      have hxmem : realPt x∈(a.segment 0).trace := ⟨u,hu,hxu⟩
      rw [ht,mem_singleton_iff] at hxmem
      have he := N61_1.realPt_injective hxmem
      exact False.elim (by simp [he,Side.ray] at hx)
  · have hTpos : 0<T := pos_iff_ne_zero.2 hT
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
    let time (u : unitInterval) := ((T:ℝ)*(u:ℝ)).toNNReal
    let p : RawCurve := ⟨fun u=>pt (a.η (time u)),
      OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_subtype_val)))⟩
    have he : a.segment T=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q:=p) fun _=>rfl
    have htime (u : unitInterval) : (time u:ℝ≥0∞)≤a.life := by
      apply le_trans _ hTl
      apply ENNReal.coe_le_coe.2
      exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg u.2.2)
    have hmono : StrictMono time := by
      intro u v huv
      apply (Real.toNNReal_lt_toNNReal_iff_of_nonneg (mul_nonneg T.coe_nonneg u.2.1)).2
      exact mul_lt_mul_of_pos_left huv (NNReal.coe_pos.2 hTpos)
    have hp : Function.Injective p := by
      intro u v h
      exact hmono.injective (hI (htime u) (htime v) (OnePoint.coe_injective h))
    rw [he]
    refine ⟨fun _=>simple_ofRaw hp,records_ofRaw hp ?_⟩
    intro s u v huv x hx y hy hxu hyv
    have htime_lt : time u<time v := hmono huv
    have hpos : 0<time v := bot_le.trans_lt htime_lt
    have hxη : a.η (time u)=(x:ℂ) := OnePoint.coe_injective hxu
    have hyη : a.η (time v)=(y:ℂ) := OnePoint.coe_injective hyv
    obtain ⟨r,hr⟩ := hrec (time v) hpos (htime v) (by rw [hyη];simp)
    have hyr : y∈r.ray := by simpa [hyη] using hr.2.1
    have hsr : r=s := by cases r <;> cases s <;> simp [Side.ray,Side.sign] at hyr hy ⊢ <;> linarith
    have hlt := hr.2.2 (time u) htime_lt (by rw [hxη];simp)
    rw [hxη,hyη,hsr,Complex.ofReal_re,Complex.ofReal_re] at hlt
    cases s <;> simp [Side.ray,Side.sign] at hx hy hlt <;>
      simp [abs_of_neg,abs_of_pos,hx,hy] <;> linarith

end IGBlueprint.Lib.N42_1SegmentGeometry

#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.segment_endpoints
#print axioms IGBlueprint.Lib.N42_1SegmentGeometry.segment_geometry
