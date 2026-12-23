import IGBlueprint.Lib.N77_5FinFstPts
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N17_2Glue

/-!
# Node 77.5, `RerouteStep`: the exchange of two simple curves along a third one

`splice`: `X` up to a time `s` and `Y` from a time `t` on are disjoint, and the simple path `P` joins `X s` to `Y t`. Then there is a simple curve
which follows `X` up to its last visit by `P`, then `P` up to its next visit of `Y`, then `Y`.
`fd_mid`: two curves with the same head and the same tail are as close as their middle pieces are small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (run_part_zero run_part_one trace_part cut_common)

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem nontrivial_part {c : Curve} (hc : c.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : (c.part a b).Nontrivial := by
  unfold Curve.Nontrivial
  rw [trace_part c ha hab.le hb]
  exact ⟨_,⟨a,⟨le_rfl,hab.le⟩,rfl⟩,_,⟨b,⟨hab.le,le_rfl⟩,rfl⟩,fun e => hab.ne (hc ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab.le,hb⟩ e)⟩

/-- **Exchange along a path.** -/
theorem splice {X Y P : Curve} (hX : X.Simple) (hY : Y.Simple) (hP : P.Simple) {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval)
    (hP0 : P.start = X.run s) (hP1 : P.finish = Y.run t) (hd : Disjoint (X.run '' Icc 0 s) (Y.run '' Icc t 1))
    (h0 : X.run 0 ∉ P.trace) (h1 : Y.run 1 ∉ P.trace) :
    ∃ a ∈ Ioc 0 s, ∃ b ∈ Ico t 1, X.run a ∈ P.trace ∧ Y.run b ∈ P.trace ∧ ∃ C : Curve, C.Simple ∧ ∃ θ θ' : ℝ, 0 < θ ∧ θ < θ' ∧ θ' < 1 ∧
      C.part 0 θ = X.part 0 a ∧ C.part θ' 1 = Y.part b 1 ∧ C.run '' Icc θ θ' ⊆ P.trace := by
  have hα : IsClosed (X.run '' Icc 0 s) := (isCompact_Icc.image (run_cont X)).isClosed
  have hβ : IsClosed (Y.run '' Icc t 1) := (isCompact_Icc.image (run_cont Y)).isClosed
  -- the last visit of the first curve
  set T₁ : Set ℝ := Icc 0 1 ∩ P.run ⁻¹' (X.run '' Icc 0 s) with hT₁
  have c₁ : IsCompact T₁ := isCompact_Icc.inter_right (hα.preimage (run_cont P))
  have n₁ : T₁.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩,s,⟨hs.1,le_rfl⟩,hP0.symm⟩
  obtain ⟨p,⟨hpI,a,ha,hpa⟩,hpm⟩ := c₁.exists_isGreatest n₁
  -- the next visit of the second one
  set T₂ : Set ℝ := Icc p 1 ∩ P.run ⁻¹' (Y.run '' Icc t 1) with hT₂
  have c₂ : IsCompact T₂ := isCompact_Icc.inter_right (hβ.preimage (run_cont P))
  have n₂ : T₂.Nonempty := ⟨1,⟨hpI.2,le_rfl⟩,t,⟨le_rfl,ht.2⟩,hP1.symm⟩
  obtain ⟨r,⟨hrI,b,hb,hrb⟩,hrm⟩ := c₂.exists_isLeast n₂
  have hne : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc t 1, X.run a ≠ Y.run b := fun a ha b hb e => disjoint_left.1 hd ⟨a,ha,rfl⟩ ⟨b,hb,e.symm⟩
  have hpr : p < r := lt_of_le_of_ne hrI.1 fun e => hne a ha b hb (by rw [hpa,hrb,e])
  have hrI' : r ∈ unitInterval := ⟨hpI.1.trans hrI.1,hrI.2⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun e => h0 ⟨p,hpI,by rw [e,hpa]⟩
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 fun e => h1 ⟨r,hrI',by rw [←e,hrb]⟩
  have haI : a ≤ 1 := ha.2.trans hs.2
  have hbI : 0 ≤ b := ht.1.trans hb.1
  refine ⟨a,⟨ha0,ha.2⟩,b,⟨hb.1,hb1⟩,⟨p,hpI,hpa.symm⟩,⟨r,hrI',hrb.symm⟩,?_⟩
  set A := X.part 0 a with hA
  set M := P.part p r with hM
  set B := Y.part b 1 with hB
  have sA : A.Simple := N4_5B.simple_part hX le_rfl ha0 haI
  have sM : M.Simple := N4_5B.simple_part hP hpI.1 hpr hrI.2
  have sB : B.Simple := N4_5B.simple_part hY hbI hb1 le_rfl
  have A0 : A.start = X.run 0 := run_part_zero _ _ _
  have A1 : A.finish = X.run a := run_part_one _ _ _
  have M0 : M.start = X.run a := (run_part_zero _ _ _).trans hpa.symm
  have M1 : M.finish = Y.run b := (run_part_one _ _ _).trans hrb.symm
  have B0 : B.start = Y.run b := run_part_zero _ _ _
  have B1 : B.finish = Y.run 1 := run_part_one _ _ _
  have tA : A.trace = X.run '' Icc 0 a := trace_part X le_rfl ha.1 haI
  have tM : M.trace = P.run '' Icc p r := trace_part P hpI.1 hpr.le hrI.2
  have tB : B.trace = Y.run '' Icc b 1 := trace_part Y hbI hb1.le le_rfl
  have hMB : M.finish = B.start := M1.trans B0.symm
  have sR : (M.join B).Simple := N7_3Fin.simple_join hMB sM sB fun x hx hx' => by
    rw [tM] at hx; rw [tB] at hx'
    obtain ⟨τ,hτ,rfl⟩ := hx
    obtain ⟨y,hy,e⟩ := hx'
    have : r ≤ τ := hrm ⟨⟨hτ.1,hτ.2.trans hrI.2⟩,y,⟨hb.1.trans hy.1,hy.2⟩,e⟩
    rw [le_antisymm hτ.2 this,B0,hrb]
  have tR : (M.join B).trace = M.trace ∪ B.trace := N7_3Fin.trace_join hMB
  have R0 : (M.join B).start = X.run a := (N42_1Fin.start_join hMB).trans M0
  have R1 : (M.join B).finish = Y.run 1 := (N42_1Fin.finish_join hMB).trans B1
  have hAR : A.finish = (M.join B).start := A1.trans R0.symm
  have sC : (A.join (M.join B)).Simple := N7_3Fin.simple_join hAR sA sR fun x hx hx' => by
    rw [tA] at hx
    obtain ⟨σ,hσ,rfl⟩ := hx
    have hσ' : σ ∈ Icc 0 s := ⟨hσ.1,hσ.2.trans ha.2⟩
    rw [tR,tM,tB] at hx'
    rcases hx' with ⟨τ,hτ,e⟩ | ⟨y,hy,e⟩
    · have : τ ≤ p := hpm ⟨⟨hpI.1.trans hτ.1,hτ.2.trans hrI.2⟩,σ,hσ',e.symm⟩
      rw [←e,le_antisymm this hτ.1,R0,hpa]
    · exact absurd e.symm (hne σ hσ' y ⟨hb.1.trans hy.1,hy.2⟩)
  have ne1 : (M.join B).start ≠ (M.join B).finish := by
    rw [R0,R1]; exact hne a ha 1 ⟨ht.2,le_rfl⟩
  have ne2 : B.start ≠ B.finish := by
    rw [B0,B1]; exact fun e => hb1.ne (hY ⟨hbI,hb1.le⟩ ⟨zero_le_one,le_rfl⟩ e)
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl,zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one,le_rfl⟩
  obtain ⟨θ,t1,t2,t3,t4⟩ := N1_1J.join_parts hAR ⟨1,m1,fun e => one_ne_zero (sA m1 m0 e)⟩ ne1
  obtain ⟨φ,q1,q2,q3,q4⟩ := N1_1J.join_parts hMB ⟨1,m1,fun e => one_ne_zero (sM m1 m0 e)⟩ ne2
  have hR01 : (M.join B).part 0 1 = M.join B := N1_1.part_zero_one _
  obtain ⟨θ',t5,t6,t7,-⟩ := cut_common (X := A.join (M.join B)) (Y := M.join B) zero_le_one t2.le (t4.trans hR01.symm)
    (nontrivial_part sR le_rfl one_pos le_rfl) ⟨q1.le,q2.le⟩
  rw [q3] at t6
  rw [q4] at t7
  have e1 : (A.join (M.join B)).run θ = X.run a := by rw [←run_part_zero _ θ θ',t6,M0]
  have e2 : (A.join (M.join B)).run θ' = Y.run b := by rw [←run_part_one _ θ θ',t6,M1]
  have e3 : (A.join (M.join B)).run 1 = Y.run 1 := by rw [←run_part_one _ θ' 1,t7,B1]
  refine ⟨_,sC,θ,θ',t1,lt_of_le_of_ne t5.1 fun e => hne a ha b hb (by rw [←e1,e,e2]),
    lt_of_le_of_ne t5.2 fun e => ne2 (by rw [B0,B1,←e2,←e3,e]),t3,t7,?_⟩
  rw [←trace_part _ t1.le t5.1 t5.2,t6,tM]
  exact image_mono (Icc_subset_Icc hpI.1 hrI.2)

/-- **Curves with the same head and the same tail.** -/
theorem fd_mid {X Y : Curve} {a b a' b' ε : ℝ} {V : Set Sph} (hV : ∀ x ∈ V, ∀ y ∈ V, sdist x y ≤ ε) (hab : a < b) (hab' : a' < b')
    (h0 : a = 0 ∧ a' = 0 ∨ 0 < a ∧ 0 < a' ∧ X.part 0 a = Y.part 0 a') (h1 : b = 1 ∧ b' = 1 ∨ b < 1 ∧ b' < 1 ∧ X.part b 1 = Y.part b' 1)
    (hX : X.run '' Icc a b ⊆ V) (hY : Y.run '' Icc a' b' ⊆ V) : X.fd Y ≤ ε := by
  have ma : 0 ≤ a ∧ 0 ≤ a' := by rcases h0 with ⟨h,h'⟩ | ⟨h,h',-⟩ <;> constructor <;> linarith
  have mb : b ≤ 1 ∧ b' ≤ 1 := by rcases h1 with ⟨h,h'⟩ | ⟨h,h',-⟩ <;> constructor <;> linarith
  have hx : X.run a ∈ V := hX ⟨a,⟨le_rfl,hab.le⟩,rfl⟩
  have hε : 0 ≤ ε := (CurveBorel.sdist_self (X.run a)).symm.le.trans (hV _ hx _ hx)
  let u (a b : ℝ) : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then a else b
  let v (a b : ℝ) : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then b else 1
  let A : Set ℕ := {i | i = 0 ∧ 0 < a ∨ i = 1 ∨ i = 2 ∧ b < 1}
  have ord : ∀ {c d : ℝ}, 0 ≤ c → c < d → d ≤ 1 → ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v c d i ≤ u c d j ↔ i < j) := by
    intro c d hc hcd hd i hi j hj hij
    rcases hi with ⟨rfl,-⟩ | rfl | ⟨rfl,-⟩ <;> rcases hj with ⟨rfl,-⟩ | rfl | ⟨rfl,-⟩
    · exact absurd rfl hij
    · exact iff_of_true (show c ≤ c from le_rfl) (by norm_num)
    · exact iff_of_true (show c ≤ d from hcd.le) (by norm_num)
    · exact iff_of_false (show ¬ d ≤ 0 by linarith) (by norm_num)
    · exact absurd rfl hij
    · exact iff_of_true (show d ≤ d from le_rfl) (by norm_num)
    · exact iff_of_false (show ¬ (1 : ℝ) ≤ 0 by norm_num) (by norm_num)
    · exact iff_of_false (show ¬ (1 : ℝ) ≤ c by linarith) (by norm_num)
    · exact absurd rfl hij
  have data : ∀ {c d : ℝ}, 0 ≤ c → c < d → d ≤ 1 → (0 < a ↔ 0 < c) → (b < 1 ↔ d < 1) → N17_2Glue.Data A (u c d) (v c d) := by
    intro c d hc hcd hd ec ed
    refine ⟨?_,?_,?_⟩
    · rintro i (⟨rfl,h⟩ | rfl | ⟨rfl,h⟩)
      · exact ⟨by simp [u],by simpa [u,v] using ec.1 h,by simp [v]; linarith⟩
      · exact ⟨by simpa [u] using hc,by simpa [u,v] using hcd,by simpa [v] using hd⟩
      · exact ⟨by simp [u]; linarith,by simpa [u,v] using ed.1 h,by simp [v]⟩
    · intro i hi j hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact .inl ((ord hc hcd hd i hi j hj hij).2 h)
      · exact .inr ((ord hc hcd hd j hj i hi hij.symm).2 h)
    · intro x y h0 hxy h1
      by_cases h : x < c
      · refine ⟨0,.inl ⟨rfl,ec.2 (h0.trans_lt h)⟩,(x+min y c)/2,?_⟩
        have := lt_min hxy h
        have := min_le_left y c
        have := min_le_right y c
        simp only [u,v,mem_inter_iff,mem_Ioo]
        norm_num
        refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
      push Not at h
      by_cases h' : x < d
      · refine ⟨1,.inr (.inl rfl),(x+min y d)/2,?_⟩
        have := lt_min hxy h'
        have := min_le_left y d
        have := min_le_right y d
        simp only [u,v,mem_inter_iff,mem_Ioo]
        norm_num
        refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
      push Not at h'
      refine ⟨2,.inr (.inr ⟨rfl,ed.2 (h'.trans_lt (hxy.trans_le h1))⟩),(x+y)/2,?_⟩
      simp only [u,v,mem_inter_iff,mem_Ioo]
      norm_num
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have e0 : 0 < a ↔ 0 < a' := by
    rcases h0 with ⟨h,h'⟩ | ⟨h,h',-⟩
    · rw [h,h']
    · exact ⟨fun _ => h',fun _ => h⟩
  have e1 : b < 1 ↔ b' < 1 := by
    rcases h1 with ⟨h,h'⟩ | ⟨h,h',-⟩
    · rw [h,h']
    · exact ⟨fun _ => h',fun _ => h⟩
  have self (c : Curve) : c.fd c ≤ ε := by rw [←CurveBorel.dist_eq_fd,dist_self]; exact hε
  refine N17_2Glue.fd_le_of_pieces (data ma.1 hab mb.1 Iff.rfl Iff.rfl) (data ma.2 hab' mb.2 e0 e1) ?_ ?_
  · intro i hi j hj hij
    exact (ord ma.1 hab mb.1 i hi j hj hij).trans (ord ma.2 hab' mb.2 i hi j hj hij).symm
  · rintro i (⟨rfl,hi⟩ | rfl | ⟨rfl,hi⟩)
    · rcases h0 with ⟨h,-⟩ | ⟨-,-,h⟩
      · exact absurd hi (by rw [h]; exact lt_irrefl _)
      · show (X.part 0 a).fd (Y.part 0 a') ≤ ε
        rw [h]; exact self _
    · refine (N17_2Glue.fd_le_sDiam (K := V) (c := X.part a b) (c' := Y.part a' b') (by rw [trace_part X ma.1 hab.le mb.1]; exact hX)
        (by rw [trace_part Y ma.2 hab'.le mb.2]; exact hY) ⟨ε,?_⟩).trans ?_
      · rintro _ ⟨x,hx,y,hy,rfl⟩; exact hV x hx y hy
      · refine csSup_le ⟨_,_,hx,_,hx,rfl⟩ ?_
        rintro _ ⟨x,hx,y,hy,rfl⟩; exact hV x hx y hy
    · rcases h1 with ⟨h,-⟩ | ⟨-,-,h⟩
      · exact absurd hi (by rw [h]; exact lt_irrefl _)
      · show (X.part b 1).fd (Y.part b' 1) ≤ ε
        rw [h]; exact self _

end IGBlueprint.Lib.N77_5FinFst
