import IGBlueprint.Lib.N28_2OpeningClosedPole

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal

namespace IGBlueprint.Lib.N28_2

/-- A genuine locally simple maximal passage makes the actual
radial opening nonconstant on every initial positive capacity
interval. The inverse coordinate cannot identify a distinct
initial trace point once the Möbius pole has been excluded. -/
theorem actual_opening_no_pause {a : PlaneRay} {s T : ℝ} (hg : a.geometricTo T)
    {o : Opening} (hR : 0<o.R) (hz : 0<o.z.im)
    (hsT : s<T) (hTime : (o.time (a.inward s):ℝ)≤T-s)
    (hTip : (a.inward s).tip 0=o.f 0)
    (hEnd : ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=o.R)
    {A : Passage} (hA : A.localArc s) (hPos : EqOn A.pos a.η (Icc s T)) :
    let τ := o.time (a.inward s)
    0<τ ∧ ContinuousOn (fun t : ℝ≥0=>o.inv ((a.inward s).tip t)) (Icc 0 τ) ∧
      o.inv ((a.inward s).tip 0)=0 ∧
      ∀ t∈Ioc (0:ℝ≥0) τ,∃ v∈Ioc (0:ℝ≥0) t,
        o.inv ((a.inward s).tip v)≠o.inv ((a.inward s).tip 0) := by
  let τ := o.time (a.inward s)
  have hTipC : ContinuousOn (a.inward s).tip (Icc 0 τ) :=
    (hg.2.2.2 s hsT.le).2.2.1.mono (fun t ht=>by linarith [show (t:ℝ)≤(τ:ℝ) from by exact_mod_cast ht.2])
  obtain ⟨hτ,hClear,hCont,h0⟩ := opening_closed_pole_clear hR hz hTip hTipC hEnd
  obtain ⟨d,hd,_,_,hAi,_⟩ := hA
  refine ⟨hτ,hCont,h0,?_⟩
  intro t ht
  let v := (min ((t:ℝ)/2) (d/2)).toNNReal
  have hvpos : 0<v := Real.toNNReal_pos.2 (lt_min (by positivity) (half_pos hd))
  have hvco : (v:ℝ)=min ((t:ℝ)/2) (d/2) := Real.coe_toNNReal _ (by positivity)
  have hvle : v≤t := by
    exact_mod_cast (show (v:ℝ)≤(t:ℝ) by rw [hvco];exact (min_le_left _ _).trans (half_le_self (by positivity)))
  have hvd : (v:ℝ)<d := by rw [hvco];exact (min_le_right _ _).trans_lt (half_lt_self hd)
  have hvT : s+(v:ℝ)≤T := by linarith [hTime,show (v:ℝ)≤(τ:ℝ) by exact_mod_cast hvle.trans ht.2]
  refine ⟨v,⟨hvpos,hvle⟩,?_⟩
  intro he
  have hZ : star o.z≠0 := star_ne_zero.2 (fun h=>by simp [h] at hz)
  have hE0 : (a.inward s).tip 0*star o.z-o.poleImage*o.z=0 := by
    have h := h0
    rw [Opening.inv,div_eq_zero_iff] at h
    exact h.resolve_right (sub_ne_zero.2 (hClear 0 ⟨le_rfl,hτ.le⟩))
  rw [h0,Opening.inv,div_eq_zero_iff] at he
  have hEv := he.resolve_right (sub_ne_zero.2 (hClear v ⟨hvpos.le,hvle.trans ht.2⟩))
  have hSame : (a.inward s).tip v=(a.inward s).tip 0 :=
    mul_right_cancel₀ hZ (by linear_combination hEv-hE0)
  have hPhysical := congrArg (fun z=>a.inv s (pt z)) hSame
  have hStep := (hg.2.2.2 s hsT.le).2.2.2 v hvT
  have hStep0 := (hg.2.2.2 s hsT.le).2.2.2 0 (by simpa using hsT.le)
  rw [show a.inv s (pt ((a.inward s).tip v))=pt (a.η (s+v)) from hStep.2.1,
    show a.inv s (pt ((a.inward s).tip 0))=pt (a.η s) from by simpa using hStep0.2.1] at hPhysical
  have hvI : s+(v:ℝ)∈Icc (s-d) (s+d) := ⟨by linarith [show 0≤(v:ℝ) by positivity],by linarith⟩
  have hsI : s∈Icc (s-d) (s+d) := ⟨by linarith,by linarith⟩
  have hEq : A.pos (s+(v:ℝ))=A.pos s := by
    rw [hPos ⟨by linarith [show 0≤(v:ℝ) by positivity],hvT⟩,
      hPos ⟨le_rfl,hsT.le⟩,OnePoint.coe_injective hPhysical]
  have hh := hAi hvI hsI hEq
  have : (v:ℝ)>0 := by exact_mod_cast hvpos
  linarith

end IGBlueprint.Lib.N28_2
