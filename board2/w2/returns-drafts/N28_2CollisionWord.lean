import IGBlueprint.Lib.N28_2OpeningEarly
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The actual opening pole has an angle strictly inside the
cut order whenever the upper-half-plane target is interior. -/
theorem opening_pivot_inside (o : Opening) (hz : 0<o.z.im) :
    o.pivot∈Ioo 0 fullTurn ∧ cis (o.a.w+o.pivot)=o.poleImage := by
  have hz0 : o.z≠0 := fun h=>by simp [h] at hz
  have hnorm : ‖o.poleImage‖=1 := by
    change ‖cis o.a.w*star o.z/o.z‖=1
    rw [norm_div,norm_mul,show ‖cis o.a.w‖=1 from Complex.norm_exp_ofReal_mul_I _,norm_star,one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  have hcis : cis (Complex.arg o.poleImage)=o.poleImage := by
    have h := Complex.norm_mul_exp_arg_mul_I o.poleImage
    rwa [hnorm,Complex.ofReal_one,one_mul] at h
  have hne : o.poleImage≠cis o.a.w := by
    intro h
    change cis o.a.w*star o.z/o.z=cis o.a.w at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero ((o.a.w:ℂ)*Complex.I)) ((div_eq_iff hz0).1 h)
    have him := congrArg Complex.im h'
    simp at him
    linarith
  have hne' : cis (Complex.arg o.poleImage-o.a.w)≠1 := by
    intro h
    have hh := congrArg (fun u : ℂ => cis o.a.w*u) h
    rw [← N21_2.cis_add,show o.a.w+(Complex.arg o.poleImage-o.a.w)=Complex.arg o.poleImage by ring,
      hcis,mul_one] at hh
    exact hne hh
  obtain ⟨k,hk⟩ := N21_1.exists_window hne'
  refine Classical.epsilon_spec (p:=fun y => y∈Ioo 0 fullTurn ∧ cis (o.a.w+y)=o.poleImage) ?_
  refine ⟨Complex.arg o.poleImage-o.a.w-2*π*k,hk,?_⟩
  rw [show o.a.w+(Complex.arg o.poleImage-o.a.w-2*π*k)=Complex.arg o.poleImage-2*π*k by ring,
    N21_1.cis_sub_int,hcis]

/-- At the collision itself the reciprocal force mark is at the
opening zero. The cut-order endpoint selects the charged side and
the resulting chordal word has exactly the original force weight. -/
theorem opening_word_at_collision {a : PlaneRay} {p : Seed} {s : ℝ} {o : Opening}
    (hA : o.a=a.lifted p.ρ s) (hz : 0<o.z.im)
    (hX : a.X s=0 ∨ a.X s=fullTurn) :
    o.word=Word.one (if a.X s=0 then Side.left else Side.right) 0 p.ρ := by
  obtain ⟨hPivot,_⟩ := opening_pivot_inside o hz
  obtain ⟨aw,z,R,x⟩ := o
  change aw=a.lifted p.ρ s at hA
  subst aw
  let o : Opening := ⟨a.lifted p.ρ s,z,R,x⟩
  change o.word=_
  have hPivot : o.pivot∈Ioo 0 fullTurn := hPivot
  have hGap : o.a.gap (0 : o.a.Idx)=fullTurn-a.X s := by
    change -a.V s+2*π*(1:ℤ)-(-a.U s)=fullTurn-a.X s
    unfold PlaneRay.V fullTurn
    push_cast
    ring
  have hw : o.a.w=-a.U s := rfl
  have hLoc : o.location (0:o.a.Idx)=0 := by
    have hcis : cis (o.a.v (0:o.a.Idx))=cis o.a.w := by
      change cis (-a.V s)=cis (-a.U s)
      unfold PlaneRay.V
      rcases hX with h|h
      · rw [h,add_zero]
      · rw [h,neg_add,← sub_eq_add_neg,fullTurn,PlaneTurn.cis_sub_two_pi]
    unfold Opening.location Opening.inv Opening.poleImage
    rw [hcis]
    have hz0 : z≠0 := fun h=>by simp [h] at hz
    have hNum : cis o.a.w*star o.z-(cis o.a.w*star o.z/o.z)*o.z=0 := by
      rw [div_mul_cancel₀ _ hz0,sub_self]
    rw [hNum,zero_div,Complex.zero_re]
  have hRho : o.a.ρ (0:o.a.Idx)=p.ρ := rfl
  have hList : List.ofFn (fun i : o.a.Idx=>i)=[(0:o.a.Idx)] := by
    change List.ofFn (fun i : Fin 1=>i)=[0]
    simp [List.ofFn_succ]
  have hpos : 0<fullTurn := by unfold fullTurn; positivity
  rcases hX with h|h
  · have hg₁ : o.pivot<o.a.gap (0:o.a.Idx) := by rw [hGap,h,sub_zero]; exact hPivot.2
    have hg₂ : ¬o.a.gap (0:o.a.Idx)<o.pivot := not_lt_of_ge hg₁.le
    unfold Opening.word
    rw [hList]
    simp [Word.one,Side.select,h,hg₁,hg₂,hLoc,hRho]
  · have hneq : a.X s≠0 := by rw [h]; exact hpos.ne'
    have hg₁ : ¬o.pivot<o.a.gap (0:o.a.Idx) := by rw [hGap,h,sub_self]; exact not_lt_of_ge hPivot.1.le
    have hg₂ : o.a.gap (0:o.a.Idx)<o.pivot := by rw [hGap,h,sub_self]; exact hPivot.1
    unfold Opening.word
    rw [hList]
    simp [Word.one,Side.select,hneq,hg₁,hg₂,hLoc,hRho]

end IGBlueprint.Lib.N28_2
