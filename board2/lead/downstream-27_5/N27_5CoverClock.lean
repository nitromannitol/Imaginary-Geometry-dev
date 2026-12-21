import IGBlueprint.Lib.N27_5CoverEvent
import IGBlueprint.Lib.N22_1CurveParts

/-! The Borel recruitment test uses the canonical no-pause curve
parameter. A success checked in the original positive-duration
capacity parameter gives exactly the same first hits and directed
subcurve under the canonical clock. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N27_5CoverClock
open N27_5CoverEvent N4_3Rep StrongMarkov

/-- The first hit of a set in a raw representative becomes the first
hit at its canonical clock. No simplicity of the old history is
required. -/
theorem firstTime_eq_Phi {p : RawCurve} (hL : 0<Curve.clock p 1)
    {A : Set Sph} {a : unitInterval} (ha : p a∈A)
    (hBefore : ∀ t<a,p t∉A) : (Curve.ofRaw p).firstTime A=Phi p a := by
  let c := Curve.ofRaw p
  have hrun (t : unitInterval) : c.run (Phi p t)=p t := by
    rw [N1_2.run_eq_rep]
    exact N1_1.rep_ofRaw_Phi hL t
  apply le_antisymm
  · exact N4_1.firstTime_le (Phi p a).2 (by rw [hrun];exact ha)
  · unfold Curve.firstTime
    apply le_csInf (insert_nonempty _ _)
    rintro t (rfl|ht)
    · exact (Phi p a).2.2
    · by_contra! hlt
      obtain ⟨s,hs⟩ := Phi_surj p hL ⟨t,ht.1⟩
      have hs' : (Phi p s:ℝ)=t := congrArg Subtype.val hs
      have hsA : s<a := by
        by_contra! h
        have hle := Phi_mono p h
        change (Phi p a:ℝ)≤(Phi p s:ℝ) at hle
        rw [hs'] at hle
        exact hlt.not_ge hle
      apply hBefore s hsA
      rw [←hrun s,hs']
      exact ht.2

/-- Suppose the actual raw-clock subarc matches a simple target and
the earlier trajectory has missed it. The canonical compact exit
passes the exact Borel test, provided the matched arc finishes before
the end and the trajectory is nonconstant on the remaining suffix. -/
theorem covers_of_raw_interval {p : RawCurve} (hL : 0<Curve.clock p 1)
    {J : Curve} {a b : unitInterval} (hab : a<b) (hJ : J.Simple)
    (ha : p a=J.start) (hb : p b=J.finish)
    (hAB : p a≠p b) (hSeed : p 0≠p a) (hEnd : p 1≠p b)
    (hEarly : ∀ t<a,p t∉J.trace) (hFinish : ∀ t<b,p t≠J.finish)
    (hPart : Curve.ofFun (fun t=>p (projIcc 0 1 zero_le_one ((a:ℝ)+((b:ℝ)-(a:ℝ))*t)))=J) :
    Covers (Curve.ofRaw p,J) := by
  have hA : p a∈J.trace := by
    rw [ha]
    exact ⟨0,by constructor <;> norm_num,rfl⟩
  have hB : p b∈({J.finish}:Set Sph) := hb
  have hEntry := firstTime_eq_Phi hL hA hEarly
  have hLeave := firstTime_eq_Phi hL hB (fun t ht=>hFinish t ht)
  have h0 : 0<(Phi p a:ℝ) := by
    apply lt_of_le_of_ne (Phi p a).2.1
    intro h
    apply hSeed
    apply eq_of_Phi_eq p hL
    exact Subtype.ext (by rw [Phi_zero p hL];exact h)
  have hAB' : (Phi p a:ℝ)<(Phi p b:ℝ) := by
    apply lt_of_le_of_ne (Phi_mono p hab.le)
    intro h
    exact hAB (eq_of_Phi_eq p hL (Subtype.ext h))
  have h1 : (Phi p b:ℝ)<1 := by
    apply lt_of_le_of_ne (Phi p b).2.2
    intro h
    apply hEnd
    apply eq_of_Phi_eq p hL
    exact Subtype.ext (by rw [Phi_one p hL];exact h.symm)
  unfold Covers entry leave middle
  rw [hEntry,hLeave]
  refine ⟨hJ,h0,hAB',h1,?_⟩
  have h := part_ofRaw hL a.2 b.2 hab.le
  rw [show phr p (a:ℝ)=(Phi p a:ℝ) by unfold phr;rw [projIcc_of_mem _ a.2],
    show phr p (b:ℝ)=(Phi p b:ℝ) by unfold phr;rw [projIcc_of_mem _ b.2],hPart] at h
  exact h

end IGBlueprint.Lib.N27_5CoverClock

#print axioms IGBlueprint.Lib.N27_5CoverClock.firstTime_eq_Phi
#print axioms IGBlueprint.Lib.N27_5CoverClock.covers_of_raw_interval
