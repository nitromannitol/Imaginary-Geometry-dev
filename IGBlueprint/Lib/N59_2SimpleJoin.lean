import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_3G1Cut

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- Joining two simple traces meeting only in their matched endpoint
preserves simplicity and gives their exact union trace. -/
theorem simple_join_trace {A B : Curve} (hA : A.Simple) (hB : B.Simple)
    (hjoin : A.finish=B.start) (hdis : A.trace∩B.trace={A.finish}) :
    (Curve.join A B).Simple ∧ (Curve.join A B).start=A.start ∧
      (Curve.join A B).finish=B.finish ∧ (Curve.join A B).trace=A.trace∪B.trace := by
  let j := N1_1J.joinF A B
  let p : RawCurve := ⟨fun t : unitInterval => j t,(N1_1J.continuous_joinF hjoin).comp continuous_subtype_val⟩
  have he : Curve.join A B=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hcross {s t : ℝ} (hs : s∈Icc 0 1) (ht : t∈Icc 0 1)
      (hs' : s≤1/2) (ht' : 1/2<t) (he : A.run (2*s)=B.run (2*t-1)) : False := by
    have hsA : 2*s∈Icc 0 1 := ⟨by linarith [hs.1],by linarith⟩
    have htB : 2*t-1∈Icc 0 1 := ⟨by linarith,by linarith [ht.2]⟩
    have hmem : A.run (2*s)∈A.trace∩B.trace := ⟨⟨_,hsA,rfl⟩,⟨_,htB,he.symm⟩⟩
    rw [hdis] at hmem
    have hB0 : B.run (2*t-1)=B.start := he.symm.trans ((show A.run (2*s)=A.finish from hmem).trans hjoin)
    have hzero := hB htB unitInterval.zero_mem hB0
    linarith
  have hpi : Function.Injective p := by
    intro s t he'
    apply Subtype.ext
    change (if (s:ℝ)≤1/2 then A.run (2*s) else B.run (2*s-1))=
      (if (t:ℝ)≤1/2 then A.run (2*t) else B.run (2*t-1)) at he'
    by_cases hs' : (s:ℝ)≤1/2
    · by_cases ht' : (t:ℝ)≤1/2
      · rw [if_pos hs',if_pos ht'] at he'
        have hh := hA ⟨by linarith [s.property.1],by linarith⟩ ⟨by linarith [t.property.1],by linarith⟩ he'
        linarith
      · rw [if_pos hs',if_neg ht'] at he'
        exact (hcross s.property t.property hs' (lt_of_not_ge ht') he').elim
    · by_cases ht' : (t:ℝ)≤1/2
      · rw [if_neg hs',if_pos ht'] at he'
        exact (hcross t.property s.property ht' (lt_of_not_ge hs') he'.symm).elim
      · rw [if_neg hs',if_neg ht'] at he'
        have hh := hB ⟨by linarith,by linarith [s.property.2]⟩ ⟨by linarith,by linarith [t.property.2]⟩ he'
        linarith
  rw [he,N4_3Rep.start_ofRaw,N4_3Rep.finish_ofRaw,N15_3G1Cut.trace_ofRaw]
  refine ⟨N4_5B.simple_ofRaw hpi,?_,?_,?_⟩
  · change (if (0:ℝ)≤1/2 then A.run (2*0) else B.run (2*0-1))=A.start
    simp [Curve.start]
  · change (if (1:ℝ)≤1/2 then A.run (2*1) else B.run (2*1-1))=B.finish
    norm_num [Curve.finish]
  · ext z
    constructor
    · rintro ⟨t,rfl⟩
      change (if (t:ℝ)≤1/2 then A.run (2*t) else B.run (2*t-1))∈A.trace∪B.trace
      by_cases h : (t:ℝ)≤1/2
      · rw [if_pos h]
        exact Or.inl ⟨2*t,⟨by linarith [t.property.1],by linarith⟩,rfl⟩
      · rw [if_neg h]
        exact Or.inr ⟨2*t-1,⟨by linarith,by linarith [t.property.2]⟩,rfl⟩
    · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · refine ⟨⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,?_⟩
        change (if t/2≤1/2 then A.run (2*(t/2)) else B.run (2*(t/2)-1))=A.run t
        rw [if_pos (by linarith [ht.2]),show 2*(t/2)=t by ring]
      · by_cases ht0 : t=0
        · subst t
          refine ⟨⟨1/2,by norm_num⟩,?_⟩
          change (if (1:ℝ)/2≤1/2 then A.run (2*(1/2)) else B.run (2*(1/2)-1))=B.run 0
          rw [if_pos le_rfl,show (2:ℝ)*(1/2)=1 by norm_num]
          exact hjoin
        · refine ⟨⟨(t+1)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,?_⟩
          have hpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          change (if (t+1)/2≤1/2 then A.run (2*((t+1)/2)) else B.run (2*((t+1)/2)-1))=B.run t
          rw [if_neg (by linarith),show 2*((t+1)/2)-1=t by ring]

end IGBlueprint.Lib.N59_2
