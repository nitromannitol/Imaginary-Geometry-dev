import IGBlueprint.Lib.N28_2PhysicalPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- A genuine locally injective traversal of the same directed
curve as a simple reference interval is injective on the matched
prefix. Equality of canonical curves allows pauses in general;
the actual localArc property excludes such pauses here. -/
theorem matched_prefix_injective {a b : Passage} {r t u v : ℝ}
    (hrt : r<t) (huv : u<v) (ha : ContinuousOn a.pos (Icc r t))
    (hb : ContinuousOn b.pos (Icc u v)) (hai : InjOn a.pos (Icc r t))
    (hbArc : ∀ s∈Icc u v,b.localArc s) (hEq : a.piece r t=b.piece u v) :
    InjOn b.pos (Icc u v) := by
  let p := intervalRaw b huv.le hb
  let q := intervalRaw a hrt.le ha
  have hqi : Function.Injective q := fun x y he=>
    (intervalTime_strictMono hrt).injective (hai (intervalTime_mem hrt.le x)
      (intervalTime_mem hrt.le y) (OnePoint.coe_injective he))
  have heq : Curve.ofRaw p=Curve.ofRaw q := by rw [←intervalRaw_piece,←intervalRaw_piece];exact hEq.symm
  have hqPos : 0<Curve.clock q 1 := by
    apply lt_of_le_of_ne (clock_nonneg q 1)
    intro he
    have hh : Curve.clock q 0=Curve.clock q 1 := by rw [clock_zero,←he]
    exact zero_ne_one (hqi (eq_of_clock_eq q (a:=0) (b:=1) (by simp) hh))
  have hpPos : 0<Curve.clock p 1 := by
    apply lt_of_le_of_ne (clock_nonneg p 1)
    intro he
    have hh : Curve.clock p 0=Curve.clock p 1 := by rw [clock_zero,←he]
    have h01 := eq_of_clock_eq p (a:=0) (b:=1) (by simp) hh
    have hs := congrArg Curve.start heq
    have ht := congrArg Curve.finish heq
    rw [start_ofRaw,start_ofRaw] at hs
    rw [finish_ofRaw,finish_ofRaw] at ht
    exact zero_ne_one (hqi (hs.symm.trans (h01.trans ht)))
  obtain ⟨R,hRc,hRm,hRs,hR0,hR1,hR,hRs'⟩ := match_simple_raw hpPos hqPos hqi heq
  have hNoPause (x y : unitInterval) (hxy : x<y) : p x≠p y := by
    intro hsame
    have hRxy := hqi ((hR x).trans (hsame.trans (hR y).symm))
    let sx := intervalTime u v x
    let sy := intervalTime u v y
    have hsxy : sx<sy := intervalTime_strictMono huv hxy
    obtain ⟨δ,hδ,hLive,_,hi,_⟩ := hbArc sx (intervalTime_mem huv.le x)
    let z := sx+min (δ/2) ((sy-sx)/2)
    have hsz : sx<z := by dsimp [z];linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 hsxy))]
    have hzy : z<sy := by dsimp [z];linarith [min_le_right (δ/2) ((sy-sx)/2)]
    have hzI : z∈Icc u v := ⟨(intervalTime_mem huv.le x).1.trans hsz.le,hzy.le.trans (intervalTime_mem huv.le y).2⟩
    let q₀ := intervalCoord u v z
    have hqCoord : intervalTime u v q₀=z := intervalTime_coord huv hzI
    have hxq : x<q₀ := (intervalTime_strictMono huv).lt_iff_lt.mp (by rw [hqCoord];exact hsz)
    have hqy : q₀<y := (intervalTime_strictMono huv).lt_iff_lt.mp (by rw [hqCoord];exact hzy)
    have hR0 : R q₀=R x := le_antisymm ((hRm hqy.le).trans_eq hRxy.symm) (hRm hxq.le)
    have hpEq : p q₀=p x := by rw [←hR q₀,←hR x,hR0]
    have hpos : b.pos z=b.pos sx := by
      change pt (b.pos (intervalTime u v q₀))=pt (b.pos sx) at hpEq
      rw [hqCoord] at hpEq
      exact OnePoint.coe_injective hpEq
    have hzD : z∈Icc (sx-δ) (sx+δ) := by
      refine ⟨by linarith,?_⟩
      dsimp [z];linarith [min_le_left (δ/2) ((sy-sx)/2)]
    exact hsz.ne' (hi hzD ⟨by linarith,by linarith⟩ hpos)
  have hpi : Function.Injective p := by
    intro x y hxy
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim (hNoPause x y h hxy)
    · exact h
    · exact False.elim (hNoPause y x h hxy.symm)
  intro s hs t ht hst
  have h := hpi (show p (intervalCoord u v s)=p (intervalCoord u v t) from by
    change pt (b.pos (intervalTime u v (intervalCoord u v s)))=pt (b.pos (intervalTime u v (intervalCoord u v t)))
    rw [intervalTime_coord huv hs,intervalTime_coord huv ht,hst])
  simpa [intervalTime_coord huv hs,intervalTime_coord huv ht] using congrArg (intervalTime u v) h

end IGBlueprint.Lib.N28_2
