import IGBlueprint.Lib.N27_5CoverClock
import IGBlueprint.Lib.N27_5PieceClock
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N17_2Glue

/-! A successful directed covering test contains every shorter
nondegenerate directed subarc of its simple target. Canonical
clocks remove pauses, so the first hits are correctly inherited. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Classical

namespace IGBlueprint.Lib.N27_5CoverSubarc
open N27_5CoverEvent N27_5CoverClock N27_5PieceClock N4_3Rep StrongMarkov

/-- The direct affine raw clock of a successful match is injective:
a repeated point would create a constant interval of the positive
canonical clock of the whole stopped path. -/
theorem injective_raw_match {c J : Curve} (h : Covers (c,J)) :
    Function.Injective (N17_2Glue.partRaw c (entry (c,J)) (leave (c,J))) := by
  obtain ⟨ha,hb,_,hab,_,hStart,hFinish,hPart,_⟩ := covers_geometry h
  let a := entry (c,J)
  let b := leave (c,J)
  let p := N17_2Glue.partRaw c a b
  have hP : Curve.ofRaw p=J := (N17_2Glue.part_eq c a b).symm.trans hPart
  have hpa : p 0=J.start := by rw [N17_2Glue.partRaw_apply];simpa using hStart
  have hpb : p 1=J.finish := by rw [N17_2Glue.partRaw_apply];simpa using hFinish
  have hAB : J.start≠J.finish := by
    intro he
    have hEq := h.1 (show (0:ℝ)∈unitInterval from unitInterval.zero_mem)
      (show (1:ℝ)∈unitInterval from unitInterval.one_mem) he
    norm_num at hEq
  have hPpos : 0<Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with hp|hz
    · exact hp
    · exact (hAB (hpa.symm.trans ((N6_2.const_of_clock_one hz.symm 1).symm.trans hpb))).elim
  have hCpos : 0<N1_1.Lc c := by
    rcases (N1_1.Lc_nonneg c).lt_or_eq with hc|hz
    · exact hc
    · have hconst := N6_2.const_of_clock_one (show Curve.clock c.rep 1=0 from hz.symm)
      ⟨a,ha⟩
      have hconst' := N6_2.const_of_clock_one (show Curve.clock c.rep 1=0 from hz.symm)
        ⟨b,hb⟩
      apply False.elim
      apply hAB
      rw [←hStart,←hFinish,N1_1.run_mk _ ha,N1_1.run_mk _ hb]
      exact hconst.trans hconst'.symm
  have hrun (x : unitInterval) : p x=J.rep (Phi p x) := by
    rw [←hP,N1_1.rep_ofRaw_Phi hPpos]
  have hmono (x : unitInterval) : a+(b-a)*(x:ℝ)∈unitInterval :=
    affine_mem ha hb hab.le x.2
  have hNo (x y : unitInterval) (hxy : x<y) (he : p x=p y) : False := by
    have hPhi : Phi p x=Phi p y := N7_1C.injective_rep h.1
      ((hrun x).symm.trans (he.trans (hrun y)))
    let A : unitInterval := ⟨a+(b-a)*(x:ℝ),hmono x⟩
    let B : unitInterval := ⟨a+(b-a)*(y:ℝ),hmono y⟩
    have hAB' : A<B := by
      change a+(b-a)*(x:ℝ)<a+(b-a)*(y:ℝ)
      exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.2 hab)) _
    obtain ⟨w,hw₁,hw₂,hwNe⟩ := N1_1.rep_ne_on_interval c hCpos hAB'
    let z : unitInterval := ⟨((w:ℝ)-a)/(b-a),by
      change 0≤((w:ℝ)-a)/(b-a) ∧ ((w:ℝ)-a)/(b-a)≤1
      change a+(b-a)*(x:ℝ)≤(w:ℝ) at hw₁
      change (w:ℝ)≤a+(b-a)*(y:ℝ) at hw₂
      exact ⟨div_nonneg (by nlinarith [x.2.1]) (sub_nonneg.2 hab.le),
        (div_le_one (sub_pos.2 hab)).2 (by nlinarith [y.2.2])⟩⟩
    have hxz : x≤z := by
      change (x:ℝ)≤((w:ℝ)-a)/(b-a)
      apply (le_div_iff₀ (sub_pos.2 hab)).2
      change a+(b-a)*(x:ℝ)≤(w:ℝ) at hw₁
      linarith
    have hzy : z≤y := by
      change ((w:ℝ)-a)/(b-a)≤(y:ℝ)
      apply (div_le_iff₀ (sub_pos.2 hab)).2
      change (w:ℝ)≤a+(b-a)*(y:ℝ) at hw₂
      linarith
    have hzEq : a+(b-a)*(z:ℝ)=(w:ℝ) := by
      dsimp [z]
      field_simp [sub_ne_zero.2 hab.ne']
      <;> ring
    have hpw := N1_1.const_of_Phi_eq hPpos hxy.le hPhi ⟨hxz,hzy⟩
    rw [N17_2Glue.partRaw_apply,N17_2Glue.partRaw_apply,hzEq,N1_2.run_eq_rep,
      N1_1.run_mk _ (hmono x)] at hpw
    exact hwNe hpw
  intro x y he
  rcases lt_trichotomy x y with hlt|heq|hgt
  · exact (hNo x y hlt he).elim
  · exact heq
  · exact (hNo y x hgt he.symm).elim

/-- Every smaller directed part of the simple target is again covered
with its own exact first-hit clocks in the original stopped path. -/
theorem covers_subarc {c J : Curve} (h : Covers (c,J))
    {u v : ℝ} (hu : u∈unitInterval) (hv : v∈unitInterval) (huv : u<v) :
    Covers (c,J.part u v) := by
  obtain ⟨ha,hb,ha₀,hab,hb₁,_,_,hPart,hOld⟩ := covers_geometry h
  let a := entry (c,J)
  let b := leave (c,J)
  let p := N17_2Glue.partRaw c a b
  let Q := J.part u v
  have hp : Function.Injective p := injective_raw_match h
  have hP : Curve.ofRaw p=J := (N17_2Glue.part_eq c a b).symm.trans hPart
  obtain ⟨E,hE⟩ := exists_raw_clock hp (N7_1C.injective_rep h.1)
    (hP.trans (N1_2.ofRaw_rep (N4_3Rep.hasRep J)).symm)
  let x : unitInterval := E.symm ⟨u,hu⟩
  let y : unitInterval := E.symm ⟨v,hv⟩
  have hxy : x<y := E.symm.strictMono huv
  let A : unitInterval := ⟨a+(b-a)*(x:ℝ),affine_mem ha hb hab.le x.2⟩
  let B : unitInterval := ⟨a+(b-a)*(y:ℝ),affine_mem ha hb hab.le y.2⟩
  have hRun (q : unitInterval) : c.run (a+(b-a)*(q:ℝ))=J.run (E q) := by
    rw [N1_2.run_eq_rep,←hE,N17_2Glue.partRaw_apply]
  have hStart : c.rep A=Q.start := by
    rw [←N1_2.run_eq_rep,N1_1J.part_start]
    change c.run (a+(b-a)*(x:ℝ))=J.run u
    rw [hRun,E.apply_symm_apply]
  have hFinish : c.rep B=Q.finish := by
    rw [←N1_2.run_eq_rep,N1_1J.part_finish]
    change c.run (a+(b-a)*(y:ℝ))=J.run v
    rw [hRun,E.apply_symm_apply]
  have hTrace : Q.trace=J.run '' Icc u v := by
    rw [N17_2Glue.part_eq,N15_3G1Cut.trace_ofRaw]
    ext w
    constructor
    · rintro ⟨q,rfl⟩
      rw [N17_2Glue.partRaw_apply]
      exact mem_image_of_mem _ ⟨by nlinarith [q.2.1],by nlinarith [q.2.2]⟩
    · rintro ⟨q,hq,rfl⟩
      let t : unitInterval := ⟨(q-u)/(v-u),div_nonneg (sub_nonneg.2 hq.1) (sub_nonneg.2 huv.le),
        (div_le_one (sub_pos.2 huv)).2 (sub_le_sub_right hq.2 u)⟩
      refine ⟨t,?_⟩
      rw [N17_2Glue.partRaw_apply]
      congr 1
      dsimp [t]
      field_simp [sub_ne_zero.2 huv.ne']
      <;> ring
  have hBefore (w : unitInterval) (hw : w<A) : c.rep w∉Q.trace := by
    intro he
    rw [hTrace] at he
    obtain ⟨q,hq,hqw⟩ := he
    have hqI : q∈unitInterval := ⟨hu.1.trans hq.1,hq.2.trans hv.2⟩
    by_cases hw₀ : (w:ℝ)<a
    · exact disjoint_left.1 hOld ⟨w,⟨w.2.1,hw₀⟩,N1_2.run_eq_rep c w⟩ ⟨q,hqI,hqw⟩
    · let z : unitInterval := ⟨((w:ℝ)-a)/(b-a),div_nonneg (sub_nonneg.2 (le_of_not_gt hw₀)) (sub_nonneg.2 hab.le),
        (div_le_one (sub_pos.2 hab)).2 (by change (w:ℝ)<a+(b-a)*(x:ℝ) at hw; nlinarith [x.2.2])⟩
      have hz : z<x := by
        change ((w:ℝ)-a)/(b-a)<(x:ℝ)
        apply (div_lt_iff₀ (sub_pos.2 hab)).2
        change (w:ℝ)<a+(b-a)*(x:ℝ) at hw
        linarith
      have hzw : a+(b-a)*(z:ℝ)=(w:ℝ) := by dsimp [z];field_simp [sub_ne_zero.2 hab.ne'] <;> ring
      have heq := hRun z
      rw [hzw,N1_2.run_eq_rep] at heq
      have hqEq := h.1 hqI (E z).2 (hqw.trans heq)
      have := E.strictMono hz
      rw [show E x=⟨u,hu⟩ from E.apply_symm_apply _] at this
      exact (not_le_of_gt (show q<u from hqEq.symm ▸ this)) hq.1
  have hBeforeEnd (w : unitInterval) (hw : w<B) : c.rep w≠Q.finish := by
    intro he
    rw [N1_1J.part_finish] at he
    by_cases hw₀ : (w:ℝ)<a
    · exact disjoint_left.1 hOld ⟨w,⟨w.2.1,hw₀⟩,N1_2.run_eq_rep c w⟩ ⟨v,hv,he.symm⟩
    · let z : unitInterval := ⟨((w:ℝ)-a)/(b-a),div_nonneg (sub_nonneg.2 (le_of_not_gt hw₀)) (sub_nonneg.2 hab.le),
        (div_le_one (sub_pos.2 hab)).2 (by change (w:ℝ)<a+(b-a)*(y:ℝ) at hw; nlinarith [y.2.2])⟩
      have hz : z<y := by
        change ((w:ℝ)-a)/(b-a)<(y:ℝ)
        apply (div_lt_iff₀ (sub_pos.2 hab)).2
        change (w:ℝ)<a+(b-a)*(y:ℝ) at hw
        linarith
      have hzw : a+(b-a)*(z:ℝ)=(w:ℝ) := by dsimp [z];field_simp [sub_ne_zero.2 hab.ne'] <;> ring
      have heq := hRun z
      rw [hzw,N1_2.run_eq_rep] at heq
      have hvEq := h.1 hv (E z).2 (he.symm.trans heq)
      have := E.strictMono hz
      rw [show E y=⟨v,hv⟩ from E.apply_symm_apply _] at this
      exact (lt_irrefl v) (hvEq.symm ▸ this)
  have hEntry : entry (c,Q)=(A:ℝ) := N6_1.firstTime_eq_of hBefore
    (Or.inl (by rw [hStart];exact ⟨0,unitInterval.zero_mem,rfl⟩))
  have hLeave : leave (c,Q)=(B:ℝ) := N6_1.firstTime_eq_of hBeforeEnd (Or.inl hFinish)
  have hPart' : c.part A B=Q := by
    have hPartRaw := part_ofRaw (N4_5B.clock_pos hp) x.2 y.2 hxy.le
    have hPx : phr p (x:ℝ)=u := by
      unfold phr
      rw [projIcc_of_mem _ x.2]
      have he := N1_1.rep_ofRaw_Phi (N4_5B.clock_pos hp) x
      rw [hP,hE x] at he
      exact congrArg Subtype.val ((N7_1C.injective_rep h.1 he).trans (E.apply_symm_apply _))
    have hPy : phr p (y:ℝ)=v := by
      unfold phr
      rw [projIcc_of_mem _ y.2]
      have he := N1_1.rep_ofRaw_Phi (N4_5B.clock_pos hp) y
      rw [hP,hE y] at he
      exact congrArg Subtype.val ((N7_1C.injective_rep h.1 he).trans (E.apply_symm_apply _))
    rw [hP,hPx,hPy] at hPartRaw
    rw [hPartRaw]
    unfold Curve.part
    apply N1_2.ofFun_congr
    intro q hq
    rw [N17_2Glue.partRaw_apply,projIcc_of_mem _ (affine_mem x.2 y.2 hxy.le hq)]
    congr 1
    change a+(b-a)*(x:ℝ)+(a+(b-a)*(y:ℝ)-(a+(b-a)*(x:ℝ)))*q=_
    ring
  refine ⟨N4_5B.simple_part h.1 hu.1 huv hv.2,?_,?_,?_,?_⟩
  · rw [hEntry]
    change 0<a+(b-a)*(x:ℝ)
    nlinarith [x.2.1]
  · rw [hEntry,hLeave]
    change a+(b-a)*(x:ℝ)<a+(b-a)*(y:ℝ)
    exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.2 hab)) a
  · rw [hLeave]
    change a+(b-a)*(y:ℝ)<1
    nlinarith [y.2.2]
  · change c.part (entry (c,Q)) (leave (c,Q))=Q
    rwa [hEntry,hLeave]

end IGBlueprint.Lib.N27_5CoverSubarc

#print axioms IGBlueprint.Lib.N27_5CoverSubarc.injective_raw_match
#print axioms IGBlueprint.Lib.N27_5CoverSubarc.covers_subarc
