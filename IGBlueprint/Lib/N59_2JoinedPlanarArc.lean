import IGBlueprint.Lib.N59_2StraightenedSplit
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_5

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N59_2

/-- Two finite simple pieces meeting only at the common tip give a
simple planar arc whose incoming portion has an ambient straightening. -/
theorem joined_planar_arc {A Y : Curve} (hA : A.Simple) (hY : Y.Simple)
    (hfinA : pole∉A.trace) (hfinY : pole∉Y.trace)
    (hjoin : A.finish=Y.start) (hdis : A.trace∩Y.trace={A.finish}) :
    ∃ F : ℂ ≃ₜ ℂ, F 0=value A.finish ∧
      F '' (Complex.ofReal '' Ioc (-1:ℝ) 0)=value '' (A.trace\{A.start}) ∧
      F '' (Complex.ofReal '' Ioo (0:ℝ) 1)=value '' (Y.trace\{Y.start,Y.finish}) := by
  let j := N1_1J.joinF A Y
  let w := value ∘ j
  have hjc := N1_1J.continuous_joinF hjoin
  have hJtrace (t : ℝ) (ht : t∈Icc 0 1) : j t∈A.trace∪Y.trace := by
    by_cases h : t≤1/2
    · left
      change (if t≤1/2 then A.run (2*t) else Y.run (2*t-1))∈A.trace
      rw [if_pos h]
      exact ⟨2*t,⟨by linarith [ht.1],by linarith⟩,rfl⟩
    · right
      change (if t≤1/2 then A.run (2*t) else Y.run (2*t-1))∈Y.trace
      rw [if_neg h]
      exact ⟨2*t-1,⟨by linarith,by linarith [ht.2]⟩,rfl⟩
  have hJfin (t : ℝ) (ht : t∈Icc 0 1) : j t≠pole := by
    intro he
    have hm := hJtrace t ht
    rw [he] at hm
    exact hm.elim hfinA hfinY
  have hwc : ContinuousOn w (Icc 0 1) := fun t ht =>
    ((N4_5.continuousAt_value (hJfin t ht)).comp hjc.continuousAt).continuousWithinAt
  have hcross {s t : ℝ} (hs : s∈Icc 0 1) (ht : t∈Icc 0 1)
      (hs' : s≤1/2) (ht' : 1/2<t) (he : A.run (2*s)=Y.run (2*t-1)) : False := by
    have hsA : 2*s∈Icc 0 1 := ⟨by linarith [hs.1],by linarith⟩
    have htY : 2*t-1∈Icc 0 1 := ⟨by linarith,by linarith [ht.2]⟩
    have hh : A.run (2*s)∈A.trace∩Y.trace := ⟨⟨_,hsA,rfl⟩,⟨_,htY,he.symm⟩⟩
    rw [hdis] at hh
    have he' : A.run (2*s)=A.finish := hh
    have hy : Y.run (2*t-1)=Y.start := he.symm.trans (he'.trans hjoin)
    have h0 := hY htY unitInterval.zero_mem hy
    linarith
  have hwi : InjOn w (Icc 0 1) := by
    intro s hs t ht he
    have hEq : j s=j t := by
      rw [←N4_5.pt_value' (hJfin s hs),←N4_5.pt_value' (hJfin t ht)]
      exact congrArg pt he
    change (if s≤1/2 then A.run (2*s) else Y.run (2*s-1))=
      (if t≤1/2 then A.run (2*t) else Y.run (2*t-1)) at hEq
    by_cases hs' : s≤1/2
    · by_cases ht' : t≤1/2
      · rw [if_pos hs',if_pos ht'] at hEq
        have he := hA ⟨by linarith [hs.1],by linarith⟩ ⟨by linarith [ht.1],by linarith⟩ hEq
        linarith
      · rw [if_pos hs',if_neg ht'] at hEq
        exact (hcross hs ht hs' (lt_of_not_ge ht') hEq).elim
    · by_cases ht' : t≤1/2
      · rw [if_neg hs',if_pos ht'] at hEq
        exact (hcross ht hs ht' (lt_of_not_ge hs') hEq.symm).elim
      · rw [if_neg hs',if_neg ht'] at hEq
        have he := hY ⟨by linarith,by linarith [hs.2]⟩ ⟨by linarith,by linarith [ht.2]⟩ hEq
        linarith
  obtain ⟨F,hF,hfull,hleft⟩ := exists_straightened_incoming hwc hwi (τ:=1/2) (by norm_num)
  have hyMid : w (1/2)=value A.finish := by simp [w,j,N1_1J.joinF,Curve.finish]
  refine ⟨F,hF.trans hyMid,?_,?_⟩
  · rw [hleft]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have htA : 2*t∈Icc 0 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hEq : w t=value (A.run (2*t)) := by
        change value (if t≤1/2 then A.run (2*t) else Y.run (2*t-1))=value (A.run (2*t))
        rw [if_pos ht.2]
      rw [hEq]
      refine ⟨_,⟨⟨_,htA,rfl⟩,?_⟩,rfl⟩
      intro hz
      have he := hA htA unitInterval.zero_mem hz
      linarith [ht.1]
    · rintro ⟨_,⟨⟨r,hr,rfl⟩,hne⟩,rfl⟩
      have hr0 : 0<r := by
        rcases eq_or_lt_of_le hr.1 with h|h
        · exact (hne (by rw [←h]; rfl)).elim
        · exact h
      refine ⟨r/2,⟨by positivity,by linarith [hr.2]⟩,?_⟩
      have hh : 2*(r/2)=r := by ring
      have hr' : r/2≤1/2 := by linarith [hr.2]
      change value (if r/2≤1/2 then A.run (2*(r/2)) else Y.run (2*(r/2)-1))=value (A.run r)
      rw [if_pos hr',hh]
  · have hright : F '' (Complex.ofReal '' Ioo (0:ℝ) 1)=w '' Ioo (1/2:ℝ) 1 := by
      rw [show Ioo (0:ℝ) 1=Ioo (-1) 1\Ioc (-1) 0 by
        ext t
        constructor
        · intro h
          exact ⟨⟨by linarith [h.1],h.2⟩,fun ht => (not_le_of_gt h.1) ht.2⟩
        · rintro ⟨h,hn⟩
          exact ⟨lt_of_not_ge (fun ht => hn ⟨h.1,ht⟩),h.2⟩]
      rw [image_sdiff Complex.ofReal_injective,image_sdiff F.injective,hfull,hleft]
      have hs : Ioc (0:ℝ) (1/2) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1,ht.2.trans_lt (by norm_num)⟩
      rw [←(hwi.mono Ioo_subset_Icc_self).image_sdiff_subset hs]
      congr 1
      ext t
      constructor
      · rintro ⟨h,hn⟩
        exact ⟨lt_of_not_ge (fun ht => hn ⟨h.1,ht⟩),h.2⟩
      · intro h
        exact ⟨⟨by linarith [h.1],h.2⟩,fun ht => (not_le_of_gt h.1) ht.2⟩
    rw [hright]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have htY : 2*t-1∈Ioo 0 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hEq : w t=value (Y.run (2*t-1)) := by
        change value (if t≤1/2 then A.run (2*t) else Y.run (2*t-1))=value (Y.run (2*t-1))
        rw [if_neg (not_le.2 ht.1)]
      rw [hEq]
      refine ⟨_,⟨⟨_,Ioo_subset_Icc_self htY,rfl⟩,?_⟩,rfl⟩
      rintro (h|h)
      · exact htY.1.ne' (hY (Ioo_subset_Icc_self htY) unitInterval.zero_mem h)
      · exact htY.2.ne (hY (Ioo_subset_Icc_self htY) unitInterval.one_mem h)
    · rintro ⟨_,⟨⟨r,hr,rfl⟩,hne⟩,rfl⟩
      have hr0 : 0<r := lt_of_le_of_ne hr.1 (fun h => hne (Or.inl (by rw [←h];rfl)))
      have hr1 : r<1 := lt_of_le_of_ne hr.2 (fun h => hne (Or.inr (by rw [h];rfl)))
      refine ⟨(r+1)/2,⟨by linarith,by linarith⟩,?_⟩
      have hh : 2*((r+1)/2)-1=r := by ring
      have hr' : ¬(r+1)/2≤1/2 := by linarith
      change value (if (r+1)/2≤1/2 then A.run (2*((r+1)/2)) else Y.run (2*((r+1)/2)-1))=value (Y.run r)
      rw [if_neg hr',hh]

end IGBlueprint.Lib.N59_2
