import IGBlueprint.Lib.N27_5CoverClock
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N15_3G1Cut

/-! Recover the actual successful raw subinterval from a Borel
covering test on the canonical compact curve. Earlier avoidance
holds at the first raw preimages, even when earlier history has
self-contacts or pauses. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Classical

namespace IGBlueprint.Lib.N27_5CoverRawRead
open N27_5CoverEvent N4_3Rep StrongMarkov

/-- The first preimage of a canonical clock value exists and all
earlier raw values have strictly smaller canonical clock. -/
theorem exists_first_clock {p : RawCurve} (hL : 0<Curve.clock p 1) (a : unitInterval) :
    ∃ x : unitInterval,Phi p x=a ∧ ∀ u<x,Phi p u<a := by
  let S := (Phi p) ⁻¹' ({a}:Set unitInterval)
  have hS : IsCompact S := (isClosed_singleton.preimage (Phi_continuous p)).isCompact
  have hne : S.Nonempty := by
    obtain ⟨u,hu⟩ := Phi_surj p hL a
    exact ⟨u,hu⟩
  obtain ⟨x,hx,hmin⟩ := hS.exists_isLeast hne
  refine ⟨x,hx,fun u hu=>?_⟩
  have hle : Phi p u≤a := hx ▸ Phi_mono p hu.le
  exact lt_of_le_of_ne hle (fun he=>hu.not_ge (hmin he))

/-- Exact raw subinterval and earlier avoidance of the canonical
simple target. The raw match occupies strictly positive duration
before the full compact stop. -/
theorem covers_raw_read {p : RawCurve} {J : Curve}
    (h : Covers (Curve.ofRaw p,J)) :
    0<Curve.clock p 1 ∧ ∃ x y : unitInterval,0<x ∧ x<y ∧ y<1 ∧
      (Phi p x:ℝ)=entry (Curve.ofRaw p,J) ∧ (Phi p y:ℝ)=leave (Curve.ofRaw p,J) ∧
      p x=J.start ∧ p y=J.finish ∧
      (∀ q<x,p q∉J.trace) ∧
      Curve.ofFun (fun r=>p (projIcc 0 1 zero_le_one ((x:ℝ)+((y:ℝ)-(x:ℝ))*r)))=J := by
  let c := Curve.ofRaw p
  obtain ⟨ha,hb,ha₀,hab,hb₁,hStart,hFinish,hPart,hOld⟩ := covers_geometry h
  let a : unitInterval := ⟨entry (c,J),ha⟩
  let b : unitInterval := ⟨leave (c,J),hb⟩
  have hAB : c.run a≠c.run b := by
    rw [hStart,hFinish]
    intro he
    have he' := h.1 unitInterval.zero_mem unitInterval.one_mem he
    norm_num at he'
  have hL : 0<Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with hpos|hzero
    · exact hpos
    · -- With zero clock the canonical curve is constant.
      have hc0 := N6_2.const_of_clock_one hzero.symm
      have haTr : c.run a∈range p := by
        rw [←N15_3G1Cut.trace_ofRaw]
        exact ⟨a,a.2,rfl⟩
      have hbTr : c.run b∈range p := by
        rw [←N15_3G1Cut.trace_ofRaw]
        exact ⟨b,b.2,rfl⟩
      obtain ⟨v,hv⟩ := haTr
      obtain ⟨w,hw⟩ := hbTr
      exact (hAB (hv.symm.trans ((hc0 v).trans ((hc0 w).symm.trans hw)))).elim
  obtain ⟨x,hx,hBefore⟩ := exists_first_clock hL a
  obtain ⟨y,hy,_⟩ := exists_first_clock hL b
  have hxpos : 0<x := by
    apply lt_of_le_of_ne x.2.1
    intro he
    have he' : x=0 := Subtype.ext he.symm
    rw [he',Phi_zero p hL] at hx
    exact ha₀.ne' (congrArg Subtype.val hx.symm)
  have hxy : x<y := by
    by_contra! hn
    have h := Phi_mono p hn
    rw [hx,hy] at h
    exact hab.not_ge h
  have hy₁ : y<1 := by
    apply lt_of_le_of_ne y.2.2
    intro he
    have he' : y=1 := Subtype.ext he
    rw [he',Phi_one p hL] at hy
    exact hb₁.ne (congrArg Subtype.val hy.symm)
  have hRun (q : unitInterval) : c.run (Phi p q)=p q := by
    rw [N1_2.run_eq_rep]
    exact N1_1.rep_ofRaw_Phi hL q
  have hpX : p x=J.start := by rw [←hRun,hx];exact hStart
  have hpY : p y=J.finish := by rw [←hRun,hy];exact hFinish
  refine ⟨hL,x,y,hxpos,hxy,hy₁,congrArg Subtype.val hx,congrArg Subtype.val hy,hpX,hpY,?_,?_⟩
  · intro q hq he
    have h := hBefore q hq
    rw [←hRun] at he
    exact disjoint_left.1 hOld ⟨_,⟨(Phi p q).2.1,h⟩,rfl⟩ he
  · have hP := part_ofRaw hL x.2 y.2 hxy.le
    rw [show phr p (x:ℝ)=entry (c,J) by unfold phr;rw [projIcc_of_mem _ x.2,hx],
      show phr p (y:ℝ)=leave (c,J) by unfold phr;rw [projIcc_of_mem _ y.2,hy],
      hPart] at hP
    exact hP.symm

end IGBlueprint.Lib.N27_5CoverRawRead

#print axioms IGBlueprint.Lib.N27_5CoverRawRead.exists_first_clock
#print axioms IGBlueprint.Lib.N27_5CoverRawRead.covers_raw_read
