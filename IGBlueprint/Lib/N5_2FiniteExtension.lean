import IGBlueprint.Lib.N5_2RayGeometry
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N1_1J


/-- A finite simple curve ending at a fresh real record has a simple
completion to infinity along the outward real ray. Its finite trace
in the open half-plane and every earlier real gap are preserved. -/
theorem finite_complete {c : Curve} (hc : c.Simple) (h0 : c.start=pt 0)
    (hH : c.trace⊆closure half) (hfin : pole∉c.trace) {s : Side} {a : ℝ}
    (ha : a∈s.ray) (hf : c.finish=realPt a)
    (hrec : ∀ x : ℝ,realPt x∈c.trace → s.sign*x ≤ s.sign*a) :
    ∃ d : Curve, d.Simple ∧ halfChord d ∧ ∃ τ∈Ioo (0:ℝ) 1,
      d.part 0 τ=c ∧ c.trace⊆d.trace ∧ d.trace\c.trace⊆{pole}∪realPt '' {x : ℝ | s.sign*a<s.sign*x} := by
  let F := fun t : ℝ=>translate (a:ℂ) ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) t)
  have hFc : ContinuousOn F unitInterval := (N5_2.continuous_translate _).comp_continuousOn (continuousOn_rayFormula s)
  let e := Curve.ofFun F
  let R : RawCurve := N1_1.rawOf hFc
  have heR : e=Curve.ofRaw R := N1_1.ofFun_eq_rawOf hFc
  have hRi : Function.Injective R := by
    intro t u he
    apply ray_formula_injective s
    exact translate_injective (a:ℂ) he
  have heSimple : e.Simple := heR.symm ▸ N4_5B.simple_ofRaw hRi
  have he0 : e.start=realPt a := by
    rw [heR,N4_3Rep.start_ofRaw]
    change translate (a:ℂ) ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 0)=realPt a
    rw [rayFormula_lt s zero_lt_one]
    change pt (((s.sign*0/(1-0):ℝ):ℂ)+a)=pt (a:ℂ)
    simp
  have he1 : e.finish=pole := by
    rw [heR,N4_3Rep.finish_ofRaw]
    change translate (a:ℂ) ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1)=pole
    rw [show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1=pole by simp []]
    rfl
  have htail : e.trace⊆{realPt a}∪({pole}∪realPt '' {x : ℝ | s.sign*a<s.sign*x}) := by
    rw [show e=Curve.ofFun F from rfl,N4_1.trace_ofFun_closed hFc]
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with he|htpos
    · subst t
      exact Or.inl (by rw [←he0,heR,N4_3Rep.start_ofRaw]; rfl)
    rcases ht.2.eq_or_lt with rfl|ht1
    · exact Or.inr (Or.inl (by rw [←he1,heR,N4_3Rep.finish_ofRaw]; rfl))
    right; right
    refine ⟨s.sign*t/(1-t)+a,?_,?_⟩
    · change s.sign*a<s.sign*(s.sign*t/(1-t)+a)
      have hd : 0<t/(1-t) := div_pos htpos (by linarith)
      rw [mul_add,←mul_div_assoc,←mul_assoc,N4_5G.sign_sq,one_mul]
      linarith
    · unfold F
      rw [rayFormula_lt s ht1]
      change pt (((s.sign*t/(1-t)+a:ℝ):ℂ))=pt (((s.sign*t/(1-t):ℝ):ℂ)+a)
      rw [ofReal_add]
  have heH : e.trace⊆closure half := by
    intro z hz
    rcases htail hz with h|(h|⟨x,_,rfl⟩)
    · rw [h]; exact N9_8.realPt_mem_closure_half _
    · rw [h]; exact N4_5.pole_mem_closure_half
    · exact N9_8.realPt_mem_closure_half _
  have hjoin : c.finish=e.start := hf.trans he0.symm
  let d := c.join e
  let J := joinF c e
  have hJc : ContinuousOn J unitInterval := (continuous_joinF hjoin).continuousOn
  let P : RawCurve := N1_1.rawOf hJc
  have hd : d=Curve.ofRaw P := N1_1.ofFun_eq_rawOf hJc
  have hJtrace : d.trace=c.trace∪e.trace := by
    change (Curve.ofFun J).trace=_
    rw [N4_1.trace_ofFun_closed hJc]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases ht' : t≤1/2
      · exact Or.inl ⟨2*t,⟨by linarith [ht.1],by linarith⟩,by change c.run (2*t)=joinF c e t; rw [joinF,if_pos ht']⟩
      · exact Or.inr ⟨2*t-1,⟨by linarith,by linarith [ht.2]⟩,by change e.run (2*t-1)=joinF c e t; rw [joinF,if_neg ht']⟩
    · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · refine ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
        change joinF c e (t/2)=c.run t
        rw [joinF,if_pos (by linarith [ht.2]),show 2*(t/2)=t by ring]
      · rcases ht.1.eq_or_lt with h0|hpos
        · subst t
          refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
          change joinF c e (1/2)=e.start
          rw [joinF,if_pos le_rfl,show 2*(1/2:ℝ)=1 by norm_num]
          exact hjoin
        · refine ⟨(t+1)/2,⟨by linarith,by linarith [ht.2]⟩,?_⟩
          change joinF c e ((t+1)/2)=e.run t
          rw [joinF,if_neg (by linarith),show 2*((t+1)/2)-1=t by ring]
  have hPi : Function.Injective P := by
    intro t u he
    have key (t u : unitInterval) (htu : t≤u) (he : J t=J u) : t=u := by
      have ht := t.2; have hu := u.2
      by_cases hut : (u:ℝ)≤1/2
      · have htt : (t:ℝ)≤1/2 := (show (t:ℝ)≤(u:ℝ) from htu).trans hut
        change joinF c e t=joinF c e u at he
        rw [joinF,if_pos htt,joinF,if_pos hut] at he
        have hh := hc (show 2*(t:ℝ)∈unitInterval from ⟨by linarith [ht.1],by linarith⟩)
          (show 2*(u:ℝ)∈unitInterval from ⟨by linarith [hu.1],by linarith⟩) he
        exact Subtype.ext (by linarith)
      · by_cases htt : (t:ℝ)≤1/2
        · change joinF c e t=joinF c e u at he
          rw [joinF,if_pos htt,joinF,if_neg hut] at he
          have htI : 2*(t:ℝ)∈unitInterval := ⟨by linarith [ht.1],by linarith⟩
          have huI : 2*(u:ℝ)-1∈unitInterval := ⟨by linarith,by linarith [hu.2]⟩
          have heC : e.run (2*(u:ℝ)-1)∈c.trace := ⟨_,htI,he⟩
          rcases htail ⟨_,huI,rfl⟩ with h|(h|⟨x,hx,he'⟩)
          · have hh := heSimple huI unitInterval.zero_mem (h.trans he0.symm)
            linarith
          · exact (hfin (h ▸ heC)).elim
          · exact ((not_lt_of_ge (hrec x (he' ▸ heC))) hx).elim
        · change joinF c e t=joinF c e u at he
          rw [joinF,if_neg htt,joinF,if_neg hut] at he
          have hh := heSimple (show 2*(t:ℝ)-1∈unitInterval from ⟨by linarith,by linarith [ht.2]⟩)
            (show 2*(u:ℝ)-1∈unitInterval from ⟨by linarith,by linarith [hu.2]⟩) he
          exact Subtype.ext (by linarith)
    rcases le_total t u with h|h
    · exact key t u h he
    · exact (key u t h he.symm).symm
  have hdSimple : d.Simple := hd.symm ▸ N4_5B.simple_ofRaw hPi
  have hd0 : d.start=pt 0 := by rw [hd,N4_3Rep.start_ofRaw]; change joinF c e 0=pt 0; rw [joinF,if_pos (by norm_num : (0:ℝ)≤1/2),mul_zero]; exact h0
  have hd1 : d.finish=pole := by rw [hd,N4_3Rep.finish_ofRaw]; change joinF c e 1=pole; rw [joinF,if_neg (by norm_num : ¬(1:ℝ)≤1/2),show (2:ℝ)*1-1=1 by norm_num]; exact he1
  have ha0 : c.finish≠c.start := by rw [hf,h0]; intro he; have hx := OnePoint.coe_injective he; have hx' := Complex.ofReal_injective (show (a:ℂ)=(0:ℝ) from by simpa using hx); rw [hx'] at ha; cases s <;> simp [Side.ray,Side.sign] at ha
  obtain ⟨τ,hτ0,hτ1,hpre,_⟩ := join_parts hjoin ⟨1,unitInterval.one_mem,ha0⟩ (by rw [he0,he1]; exact OnePoint.coe_ne_infty (a:ℂ))
  refine ⟨d,hdSimple,⟨hd0,hd1,by rw [hJtrace]; exact union_subset hH heH⟩,τ,⟨hτ0,hτ1⟩,hpre,?_,?_⟩
  · rw [hJtrace]; exact subset_union_left
  · intro z hz
    rw [hJtrace] at hz
    rcases hz.1 with hz'|hz'
    · exact (hz.2 hz').elim
    · rcases htail hz' with he|he
      · exact (hz.2 (he.symm ▸ hf ▸ ⟨1,unitInterval.one_mem,rfl⟩)).elim
      · exact he

end IGBlueprint.Lib.N5_2
