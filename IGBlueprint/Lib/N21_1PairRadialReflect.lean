import IGBlueprint.Lib.N21_1PairBoundedSegment
import IGBlueprint.Lib.N21_1PairOrientedGaps

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Reverse the angular cut, including each original turn index. -/
def reflectedWord (a : CircleWord) : CircleWord :=
  ⟨-a.w,List.ofFn fun i : a.Idx => (-a.v i.rev,a.ρ i.rev,1-a.turns i.rev)⟩

@[simp] theorem reflectedWord_length (a : CircleWord) :
    (reflectedWord a).data.length=a.data.length := by simp [reflectedWord]

def reflectedLabel (a : CircleWord) : a.Idx ≃ (reflectedWord a).Idx :=
  Fin.revPerm.trans (finCongr (reflectedWord_length a).symm)

theorem reflectedLabel_val (a : CircleWord) (i : a.Idx) :
    (reflectedLabel a i).val=i.rev.val := rfl

theorem reflectedLabel_order (a : CircleWord) {i j : a.Idx} :
    reflectedLabel a i≤ reflectedLabel a j ↔ j≤ i := Fin.rev_le_rev

theorem reflectedLabel_data (a : CircleWord) (i : a.Idx) :
    (reflectedWord a).data.get (reflectedLabel a i)=(-a.v i,a.ρ i,1-a.turns i) := by
  change (List.ofFn fun j : a.Idx => (-a.v j.rev,a.ρ j.rev,1-a.turns j.rev))[i.rev.val]=_
  simp only [List.getElem_ofFn]
  change (-a.v i.rev.rev,a.ρ i.rev.rev,1-a.turns i.rev.rev)=_
  simp

@[simp] theorem reflectedLabel_ρ (a : CircleWord) (i : a.Idx) :
    (reflectedWord a).ρ (reflectedLabel a i)=a.ρ i := by
  have h := congrArg (fun p : ℝ × ℝ × ℤ => p.2.1) (reflectedLabel_data a i)
  exact h

@[simp] theorem reflectedLabel_offset (a : CircleWord) (i : a.Idx) :
    (reflectedWord a).offset (reflectedLabel a i)=2*π-a.offset i := by
  have h := congrArg (fun p : ℝ × ℝ × ℤ => p.2.2) (reflectedLabel_data a i)
  unfold CircleWord.offset
  change 2*π*(((reflectedWord a).data.get (reflectedLabel a i)).2.2:ℝ)=
    2*π-2*π*(a.turns i:ℝ)
  rw [h,Int.cast_sub,Int.cast_one]
  ring

theorem reflectedWord_total (a : CircleWord) : (reflectedWord a).total=a.total := by
  unfold CircleWord.total
  rw [← Equiv.sum_comp (reflectedLabel a)]
  simp

def reflectedRawState (a : CircleWord) (z : RawState a) : RawState (reflectedWord a) :=
  (-z.1,fun j => -z.2 ((reflectedLabel a).symm j))

def reflectedRadial (a : CircleWord) (R : Radial) : Radial :=
  ⟨fun t => -R.W t,fun n t => if h : n<(reflectedWord a).data.length then
    -R.V ((reflectedLabel a).symm ⟨n,h⟩).val t else 0,⊤⟩

@[simp] theorem reflectedRadial_W (a : CircleWord) (R : Radial) (t : ℝ≥0) :
    (reflectedRadial a R).W t= -R.W t := rfl

@[simp] theorem reflectedRadial_V (a : CircleWord) (R : Radial) (i : a.Idx) (t : ℝ≥0) :
    (reflectedRadial a R).V (reflectedLabel a i).val t= -R.V i.val t := by
  simp only [reflectedRadial,dif_pos (reflectedLabel a i).isLt]
  change -R.V ((reflectedLabel a).symm (reflectedLabel a i)).val t=_
  simp

theorem reflectedRadial_gap (a : CircleWord) (R : Radial) (i : a.Idx) :
    (reflectedRadial a R).gap (reflectedWord a) (reflectedLabel a i)=
      fun t => 2*π-R.gap a i t := by
  funext t
  simp only [Radial.gap,reflectedRadial_W,reflectedRadial_V,reflectedLabel_offset]
  ring

theorem reflectedRadial_frozen {a : CircleWord} {R : Radial} (h : R.frozen a) :
    (reflectedRadial a R).frozen (reflectedWord a) := by
  refine ⟨h.1.neg,fun n => ?_,fun n hn => ?_,fun t ht => ?_⟩
  · by_cases hn : n<(reflectedWord a).data.length
    · have hh := (h.2.1 ((reflectedLabel a).symm ⟨n,hn⟩).val).neg
      change Continuous (fun t => -R.V ((reflectedLabel a).symm ⟨n,hn⟩).val t) at hh
      simpa only [reflectedRadial,dif_pos hn] using hh
    · simp only [reflectedRadial,dif_neg hn]
      exact continuous_const
  · funext t
    simp only [reflectedRadial,dif_neg (not_lt.2 hn)]
  · exact (ENNReal.coe_ne_top (top_unique ht)).elim

theorem reflectedRadial_ordered {a : CircleWord} {R : Radial} {t : ℝ≥0}
    (h : (R.atCut a t).ordered) : ((reflectedRadial a R).atCut (reflectedWord a) t).ordered := by
  rw [ordered_cut_iff] at h ⊢
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · obtain ⟨i,rfl⟩ := (reflectedLabel a).surjective i
    obtain ⟨j,rfl⟩ := (reflectedLabel a).surjective j
    simp only [reflectedRadial_gap]
    exact sub_le_sub_left (h.1 ((reflectedLabel_order a).1 hij)) _
  · obtain ⟨i,rfl⟩ := (reflectedLabel a).surjective i
    simp only [reflectedRadial_gap]
    exact ⟨by linarith [(h.2 i).2],by linarith [(h.2 i).1]⟩

theorem reflectedRadial_atGap (a : CircleWord) (R : Radial) (t : ℝ≥0) (e : ℝ) :
    ((reflectedRadial a R).atCut (reflectedWord a) t).atGap e=(R.atCut a t).atGap (2*π-e) := by
  rw [cut_atGap_sum,cut_atGap_sum,← Equiv.sum_comp (reflectedLabel a)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [reflectedLabel_ρ,reflectedRadial_gap]
  have he : 2*π-R.gap a i t=e ↔ R.gap a i t=2*π-e := by constructor <;> intro h <;> linarith
  simp only [he]

theorem reflectedRadial_killed (a : CircleWord) (R : Radial) (t : ℝ≥0) :
    ((reflectedRadial a R).atCut (reflectedWord a) t).killed ↔ (R.atCut a t).killed := by
  simp only [CircleWord.killed,reflectedRadial_atGap,sub_zero,sub_self,or_comm]

theorem cotInt_reflect (X : Angle) (t : ℝ≥0) : cotInt (fun u => 2*π-X u) t= -cotInt X t := by
  unfold cotInt
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun r _ => cot_half_turn_sub _

theorem RawThrough.reflect {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) :
    RawThrough q (-μ) (reflectedWord a) (fun t => -B t) (reflectedRawState a z)
      (reflectedRadial a R) T := by
  intro t ht
  obtain ⟨ho,hk,hf,hw⟩ := h t ht
  refine ⟨reflectedRadial_ordered ho,fun hlt => ?_,fun i => ?_,?_⟩
  · exact fun hbad => hk hlt ((reflectedRadial_killed a R t).1 hbad)
  · obtain ⟨i,rfl⟩ := (reflectedLabel a).surjective i
    refine ⟨?_,?_⟩
    · rw [reflectedRadial_gap]
      exact noCollisionTime_orient (hf i).1 true
    · rw [reflectedRadial_V,reflectedRadial_gap,cotInt_reflect]
      change -R.V i.val t= -z.2 ((reflectedLabel a).symm (reflectedLabel a i))+-cotInt (R.gap a i) t
      rw [Equiv.symm_apply_apply,(hf i).2]
      ring
  · change -R.W t= -z.1+Real.sqrt q*(-B t)+q*(-μ)*t-
      (∑ i : (reflectedWord a).Idx,(reflectedWord a).ρ i*cotInt ((reflectedRadial a R).gap (reflectedWord a) i) t)/2
    rw [← Equiv.sum_comp (reflectedLabel a)]
    simp only [reflectedLabel_ρ,reflectedRadial_gap,cotInt_reflect,mul_neg,Finset.sum_neg_distrib]
    rw [hw]
    ring

theorem adapted_reflectedRadial {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    (a : CircleWord) {X : Ω → Radial} (hX : Adapted F (fun t ω => (X ω).past t)) :
    Adapted F (fun t ω => (reflectedRadial a (X ω)).past t) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hX
  apply adapted_radial_of_coordinates
  · intro t
    exact (hW t).neg
  · intro n t
    by_cases hn : n<(reflectedWord a).data.length
    · have hm := (hV ((reflectedLabel a).symm ⟨n,hn⟩).val t).neg
      change Measurable[F t] (fun ω => -(X ω).V ((reflectedLabel a).symm ⟨n,hn⟩).val t) at hm
      simpa only [reflectedRadial,dif_pos hn] using hm
    · simp only [reflectedRadial,dif_neg hn]; exact measurable_const
  · intro t
    change Measurable[F t] (fun _ : Ω => if (⊤:ℝ≥0∞)≤(t:ℝ≥0∞) then ⊤ else ⊤)
    simp

end IGBlueprint.Lib.N21_1Pair
