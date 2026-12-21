import IGBlueprint.Lib.N27_5CoverClock
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N4_5B

/-! Directed covering of a compact fresh subarc is preserved by a
continuous injective chart of the entire stopped observation. Its
canonical first-hit times can change, but are the actual image raw
clock times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Classical

namespace IGBlueprint.Lib.N27_5CoverTransport
open N27_5CoverClock N27_5CoverEvent N17_2Chart N4_3Rep

/-- The whole stopped curve and the matched subarc are carried through
one injective chart. The exit endpoint is off the matched subarc, as
for a genuine compact exit containing that subarc in its interior. -/
theorem covers_map_of_distinct_finish {c J : Curve} (h : Covers (c,J))
    {K : Set Sph} (hK : IsCompact K) {f : SphereMap}
    (hf : ContinuousOn f K) (hi : InjOn f K)
    (hcK : c.trace⊆K) (hJK : J.trace⊆K) (hEnd : c.finish≠J.finish) :
    Covers (c.map f,J.map f) := by
  let P := comp f c.rep hf (fun u=>hcK (rep_mem_trace c u))
  let Q := comp f J.rep hf (fun u=>hJK (rep_mem_trace J u))
  have hP : c.map f=Curve.ofRaw P := map_eq hK hcK hf
  have hQ : J.map f=Curve.ofRaw Q := map_eq hK hJK hf
  obtain ⟨ha,hb,ha0,hab,hb1,haStart,hbFinish,hPart,hOld⟩ := covers_geometry h
  let a : unitInterval := ⟨entry (c,J),ha⟩
  let b : unitInterval := ⟨leave (c,J),hb⟩
  have hAb : a<b := hab
  have hJA : Function.Injective J.rep := N7_1C.injective_rep h.1
  have hQi : Function.Injective Q := fun u v he=>
    hJA (hi (hJK (rep_mem_trace J u)) (hJK (rep_mem_trace J v)) he)
  have hJS : (J.map f).Simple := hQ.symm ▸ N4_5B.simple_ofRaw hQi
  have hStart : (J.map f).start=f J.start := by
    rw [hQ,start_ofRaw]
    change f (J.rep 0)=f J.start
    rw [Curve.start,N1_2.run_eq_rep]
  have hFinish : (J.map f).finish=f J.finish := by
    rw [hQ,finish_ofRaw]
    change f (J.rep 1)=f J.finish
    rw [Curve.finish,N1_2.run_eq_rep]
  have hPa : P a=f J.start := by
    change f (c.rep a)=f J.start
    rw [←haStart,N1_2.run_eq_rep]
  have hPb : P b=f J.finish := by
    change f (c.rep b)=f J.finish
    rw [←hbFinish,N1_2.run_eq_rep]
  have hAB : P a≠P b := by
    rw [hPa,hPb]
    intro he
    have hs := hi (hJK ⟨0,by constructor <;> norm_num,rfl⟩)
      (hJK ⟨1,by constructor <;> norm_num,rfl⟩) he
    exact zero_ne_one (h.1 (show (0:ℝ)∈unitInterval by constructor <;> norm_num)
      (show (1:ℝ)∈unitInterval by constructor <;> norm_num) hs)
  have hL : 0<Curve.clock P 1 := by
    rcases (clock_nonneg P 1).lt_or_eq with hpos|hz
    · exact hpos
    · exact (hAB ((N6_2.const_of_clock_one hz.symm a).trans (N6_2.const_of_clock_one hz.symm b).symm)).elim
  have hJMtrace : (J.map f).trace=f '' J.trace := by
    rw [hQ,N15_3G1Cut.trace_ofRaw,N7_1C.trace_eq_range]
    change range (f∘J.rep)=f '' range J.rep
    exact Set.range_comp _ _
  have hBefore (u : unitInterval) (hu : u<a) : P u∉(J.map f).trace := by
    intro he
    rw [hJMtrace] at he
    obtain ⟨w,hw,hew⟩ := he
    have hEq := hi (hJK hw) (hcK (rep_mem_trace c u)) hew
    apply Set.disjoint_left.1 hOld
    · exact ⟨u,⟨u.2.1,hu⟩,N1_2.run_eq_rep c u⟩
    · rwa [←hEq]
  have hBeforeEnd (u : unitInterval) (hu : u<b) : P u≠(J.map f).finish := by
    rw [hFinish]
    intro he
    have heq := hi (hcK (rep_mem_trace c u)) (hJK ⟨1,by constructor <;> norm_num,rfl⟩) he
    exact hu.not_ge (N4_1.firstTime_le u.2 (show c.run u∈({J.finish}:Set Sph) from
      (N1_2.run_eq_rep c u).trans heq))
  have hSeed : P 0≠P a := by
    intro he
    apply hBefore 0 ha0
    rw [he,hPa,←hStart]
    exact ⟨0,by constructor <;> norm_num,rfl⟩
  have hLast : P 1≠P b := by
    rw [hPb]
    intro he
    apply hEnd
    have heq := hi (hcK (rep_mem_trace c 1)) (hJK ⟨1,by constructor <;> norm_num,rfl⟩) he
    exact (N1_2.run_eq_rep c 1).trans heq
  have hPortion : Curve.ofFun (fun t=>P (projIcc 0 1 zero_le_one ((a:ℝ)+((b:ℝ)-(a:ℝ))*t)))=J.map f := by
    have he := N17_2Raw.part_map hK hcK hf (a:ℝ) (b:ℝ)
    rw [show c.part (a:ℝ) (b:ℝ)=J from hPart] at he
    rw [he]
    exact N17_2Chart.ofFun_eq fun u=>rfl
  rw [hP]
  exact covers_of_raw_interval hL hAb hJS (hPa.trans hStart.symm) (hPb.trans hFinish.symm)
    hAB hSeed hLast hBefore hBeforeEnd hPortion

end IGBlueprint.Lib.N27_5CoverTransport

#print axioms IGBlueprint.Lib.N27_5CoverTransport.covers_map_of_distinct_finish
