import IGBlueprint.Lib.N5_2WeightRead
import InteractingSLE.Spec.Supplement.GB7aB

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- With both sides of a seed admissible and a constant minus-lambda
bank beyond the origin, the recentered right word has its only illegal
prefix at the origin of the original chart. -/
theorem right_profile_of_heights {q x : ℝ} (hq : 0<q) (hx : x<0) {b : Steps} (hb : b.valid)
    (hleft : ∀ y<x,y∉b.changes → b.value y<lam q)
    (hright : ∀ y∈Ioo x 0,y∉b.changes → -lam q<b.value y)
    (hbank : ∀ y>0,y∉b.changes → b.value y= -lam q) :
    let w := b.word q x 0
    (∀ i : Fin w.right.length,w.xR i≤ -x) ∧ w.cum .right (-x)= -2 ∧
    (∀ r,0≤r → r< -x → -2<w.cum .right r) ∧ (∀ r,0≤r → -2<w.cum .left r) := by
  intro w
  have hlam := Sec4.sleLambda_pos hq
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    by_contra hn
    have hmark : w.xR i∈w.marks := Or.inr (Or.inr ⟨i,rfl⟩)
    have hy : 0<w.xR i+x := by linarith
    have hJ := (marks_flowWord b q x 0 _).1 hmark
    rcases hJ with hzero|hJ
    · linarith
    · exact (Supp8.notMem_jumpSet_of_eq hb (a := 0) (a' := w.xR i+x+1)
        (v := -lam q) (fun y hy hyJ=>hbank y hy.1 hyJ) ⟨hy,by linarith⟩).1 hJ
  · have hlim : rightLim b.value 0= -lam q :=
      Sec4.rightLim_eq_of_forall_notMem b.changes (show 0<(1:ℝ) by norm_num) (fun y hy hyJ=>hbank y hy.1 hyJ)
    rw [right_cum_height hq hb x 0 (neg_nonneg.2 hx.le),add_neg_cancel,hlim,zero_mul,add_zero]
    unfold Sec4.cumWeightRight
    rw [neg_div,div_self hlam.ne']
    norm_num
  · intro r hr hR
    have hz : x+r<0 := by linarith
    obtain ⟨δ,hδ,hlim⟩ := Supp7.exists_pos_eq_lims hb (x+r)
    let ε := min (δ/2) (-(x+r)/2)
    have hε : 0<ε := lt_min (by linarith) (by linarith)
    have hεδ : ε<δ := (min_le_left _ _).trans_lt (by linarith)
    have hεz : ε≤ -(x+r)/2 := min_le_right _ _
    obtain ⟨hJ,_,he,_⟩ := hlim ε hε hεδ
    have hh := hright (x+r+ε) ⟨by linarith,by linarith⟩ hJ
    rw [he] at hh
    rw [right_cum_height hq hb x 0 hr,zero_mul,add_zero]
    unfold Sec4.cumWeightRight
    have hh' : -1<rightLim b.value (x+r)/lam q := (lt_div_iff₀ hlam).2 (by simpa using hh)
    linarith
  · intro r hr
    obtain ⟨δ,hδ,hlim⟩ := Supp7.exists_pos_eq_lims hb (x-r)
    obtain ⟨_,hJ,_,he⟩ := hlim (δ/2) (by linarith) (by linarith)
    have hh := hleft (x-r-δ/2) (by linarith) hJ
    rw [he] at hh
    rw [left_cum_height hq hb x 0 hr,zero_mul,add_zero]
    unfold Sec4.cumWeightLeft
    have hh' : -1< -leftLim b.value (x-r)/lam q := (lt_div_iff₀ hlam).2 (by linarith)
    linarith

/-- The reflected height conditions give the unique left threshold. -/
theorem left_profile_of_heights {q x : ℝ} (hq : 0<q) (hx : 0<x) {b : Steps} (hb : b.valid)
    (hright : ∀ y>x,y∉b.changes → -lam q<b.value y)
    (hleft : ∀ y∈Ioo 0 x,y∉b.changes → b.value y<lam q)
    (hbank : ∀ y<0,y∉b.changes → b.value y=lam q) :
    let w := b.word q x 0
    (∀ i : Fin w.left.length,-w.xL i≤x) ∧ w.cum .left x= -2 ∧
    (∀ r,0≤r → r<x → -2<w.cum .left r) ∧ (∀ r,0≤r → -2<w.cum .right r) := by
  intro w
  have hlam := Sec4.sleLambda_pos hq
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    by_contra hn
    have hmark : w.xL i∈w.marks := Or.inr (Or.inl ⟨i,rfl⟩)
    have hy : w.xL i+x<0 := by linarith
    have hJ := (marks_flowWord b q x 0 _).1 hmark
    rcases hJ with hzero|hJ
    · linarith
    · exact (Supp8.notMem_jumpSet_of_eq hb (a := w.xL i+x-1) (a' := 0)
        (v := lam q) (fun y hy hyJ=>hbank y hy.2 hyJ) ⟨by linarith,hy⟩).1 hJ
  · have hlim : leftLim b.value 0=lam q :=
      Sec4.leftLim_eq_of_forall_notMem b.changes (show (-1:ℝ)<0 by norm_num) (fun y hy hyJ=>hbank y hy.2 hyJ)
    rw [left_cum_height hq hb x 0 hx.le,sub_self,hlim,zero_mul,add_zero]
    unfold Sec4.cumWeightLeft
    rw [neg_div,div_self hlam.ne']
    norm_num
  · intro r hr hR
    have hz : 0<x-r := by linarith
    obtain ⟨δ,hδ,hlim⟩ := Supp7.exists_pos_eq_lims hb (x-r)
    let ε := min (δ/2) ((x-r)/2)
    have hε : 0<ε := lt_min (by linarith) (by linarith)
    have hεδ : ε<δ := (min_le_left _ _).trans_lt (by linarith)
    have hεz : ε≤ (x-r)/2 := min_le_right _ _
    obtain ⟨_,hJ,_,he⟩ := hlim ε hε hεδ
    have hh := hleft (x-r-ε) ⟨by linarith,by linarith⟩ hJ
    rw [he] at hh
    rw [left_cum_height hq hb x 0 hr,zero_mul,add_zero]
    unfold Sec4.cumWeightLeft
    have hh' : -1< -leftLim b.value (x-r)/lam q := (lt_div_iff₀ hlam).2 (by linarith)
    linarith
  · intro r hr
    obtain ⟨δ,hδ,hlim⟩ := Supp7.exists_pos_eq_lims hb (x+r)
    obtain ⟨hJ,_,he,_⟩ := hlim (δ/2) (by linarith) (by linarith)
    have hh := hright (x+r+δ/2) (by linarith) hJ
    rw [he] at hh
    rw [right_cum_height hq hb x 0 hr,zero_mul,add_zero]
    unfold Sec4.cumWeightRight
    have hh' : -1<rightLim b.value (x+r)/lam q := (lt_div_iff₀ hlam).2 (by simpa using hh)
    linarith

end IGBlueprint.Lib.N5_2
