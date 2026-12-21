import IGBlueprint.Lib.N27_5CoverSubarc
import IGBlueprint.Lib.N27_5CoverRawRead

/-! The canonical clock of a successful compact observation is
injective on its matched interval. Every repetition on the
corresponding raw interval would therefore be a genuine pause. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Classical

namespace IGBlueprint.Lib.N27_5CoverCanonicalArc
open N27_5CoverEvent N27_5CoverSubarc N4_3Rep N27_5CoverRawRead

theorem injective_canonical_match {c J : Curve} (h : Covers (c,J)) :
    InjOn c.run (Icc (entry (c,J)) (leave (c,J))) := by
  obtain ⟨ha,hb,_,hab,_,_,_,_,_⟩ := covers_geometry h
  let a := entry (c,J)
  let b := leave (c,J)
  let p := N17_2Glue.partRaw c a b
  have hp : Function.Injective p := injective_raw_match h
  intro r hr s hs he
  let x : unitInterval := ⟨(r-a)/(b-a),div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hab.le),
    (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hr.2 a)⟩
  let y : unitInterval := ⟨(s-a)/(b-a),div_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hab.le),
    (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hs.2 a)⟩
  have hx : a+(b-a)*(x:ℝ)=r := by dsimp [x];field_simp [sub_ne_zero.2 hab.ne'] <;> ring
  have hy : a+(b-a)*(y:ℝ)=s := by dsimp [y];field_simp [sub_ne_zero.2 hab.ne'] <;> ring
  have hEq : p x=p y := by rw [N17_2Glue.partRaw_apply,N17_2Glue.partRaw_apply,hx,hy,he]
  rw [←hx,←hy,hp hEq]

/-- On the raw interval corresponding to the matched canonical
interval, equality at two raw times forces literal constancy on
the intervening raw interval. -/
theorem raw_pause_of_match_eq {p : RawCurve} {J : Curve}
    (h : Covers (Curve.ofRaw p,J)) (hL : 0<Curve.clock p 1)
    {x y : unitInterval} (hx : (Phi p x:ℝ)=entry (Curve.ofRaw p,J))
    (hy : (Phi p y:ℝ)=leave (Curve.ofRaw p,J))
    {r s : unitInterval} (hr : x≤r) (hrs : r≤s) (hs : s≤y)
    (he : p r=p s) :
    ∀ q : unitInterval,r≤q→q≤s→p q=p r := by
  let c := Curve.ofRaw p
  have hMap (q : unitInterval) (hq : x≤q) (hq' : q≤y) :
      (Phi p q:ℝ)∈Icc (entry (c,J)) (leave (c,J)) :=
    ⟨hx ▸ Phi_mono p hq,hy ▸ Phi_mono p hq'⟩
  have hRun (q : unitInterval) : c.run (Phi p q)=p q := by
    rw [N1_2.run_eq_rep]
    exact N1_1.rep_ofRaw_Phi hL q
  have hEq : Phi p r=Phi p s := Subtype.ext (injective_canonical_match h
    (hMap r hr (hrs.trans hs)) (hMap s (hr.trans hrs) hs) ((hRun r).trans (he.trans (hRun s).symm)))
  exact fun q hq hq'=>N1_1.const_of_Phi_eq hL hrs hEq ⟨hq,hq'⟩

end IGBlueprint.Lib.N27_5CoverCanonicalArc

#print axioms IGBlueprint.Lib.N27_5CoverCanonicalArc.injective_canonical_match
#print axioms IGBlueprint.Lib.N27_5CoverCanonicalArc.raw_pause_of_match_eq
