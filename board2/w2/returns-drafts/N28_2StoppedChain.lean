import IGBlueprint.Lib.N28_2RetainedPrefix

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The finite closure chain used through a compact exit. Only
the part of each one-return interval within the tested prefix is
needed, so the assertion has no postterminal dependence. -/
def prefixReturnChains (a : PlaneRay) (T : ℝ) : Prop :=
  ∀ L S : ℝ,S≤T → ∃ n : ℕ,∃ c : ℕ→ℝ,
    c 0<min L S ∧ a.clean (c 0) ∧ c n≤S ∧
    (∀ i<n,a.nextLoop (c i) (c (i+1))) ∧
    (∀ i≤n,(a.X (c i)=0 ∨ a.X (c i)=fullTurn) ∧
      ∀ t,c i<t → t≤T → ¬ a.repeats (c i) t → InjOn a.η (Icc (c i) t) → a.retained (c i) t) ∧
    InjOn a.η (Icc (c n) S)

/-- The full plane clean-chain event transfers to every stopped
deck lift. Both the physical closures and the retained circle
record rule survive exactly through the actual horizon. -/
theorem prefixReturnChains_of_plane {a : PlaneRay}
    (h : ∀ L S : ℝ,∃ n : ℕ,∃ c : ℕ→ℝ,c 0<min L S ∧ a.clean (c 0) ∧ c n≤S ∧
      (∀ i<n,a.nextLoop (c i) (c (i+1))) ∧ (∀ i≤n,a.intervalRule (c i)) ∧
      InjOn a.η (Icc (c n) S)) (k : ℤ) (T : ℝ) :
    prefixReturnChains ((a.addIndex k).absolute T) T := by
  let b := a.addIndex k
  let d := b.absolute T
  have hU : EqOn b.U d.U (Iic T) := fun t ht=>by change _=b.U (min T t); rw [min_eq_right ht]
  have hX : EqOn b.X d.X (Iic T) := fun t ht=>by change _=b.X (min T t); rw [min_eq_right ht]
  have hη : EqOn a.η d.η (Iic T) := fun t ht=>by change _=a.η (min T t); rw [min_eq_right ht]
  intro L S hST
  obtain ⟨n,c,hc₀,hclean,hcn,hloops,hrules,hinj⟩ := h L S
  have hmono : Monotone (fun i : ℕ => c (min i n)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i<n
    · rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
      obtain ⟨_,u,hu,_⟩ := hloops i hi
      exact (hu.1.trans hu.2).le
    · rw [min_eq_right (le_of_not_gt hi),min_eq_right ((le_of_not_gt hi).trans (Nat.le_succ i))]
  have hci (i : ℕ) (hi : i≤n) : c i≤T := by
    have hh := hmono hi
    rw [min_eq_left hi,min_self] at hh
    exact hh.trans (hcn.trans hST)
  refine ⟨n,c,hc₀,clean_of_prefix_eq hη (hci 0 (zero_le n)) hclean,hcn,?_,?_,?_⟩
  · intro i hi
    exact nextLoop_of_prefix_eq hη (hci (i+1) (Nat.succ_le_of_lt hi)) (hloops i hi)
  · intro i hi
    have hRule := hrules i hi
    have hXi : d.X (c i)=a.X (c i) := (hX (hci i hi)).symm
    refine ⟨by rwa [hXi],?_⟩
    intro t hct ht hNo hInj
    have hNoA : ¬ a.repeats (c i) t := by
      rintro ⟨u,hu,he⟩
      exact hNo ⟨u,hu,by rw [← hη (hu.2.le.trans ht),← hη ht] at he; exact he⟩
    have hIA : InjOn a.η (Icc (c i) t) := by
      intro u hu v hv he
      apply hInj hu hv
      rwa [← hη (hu.2.trans ht),← hη (hv.2.trans ht)] at he
    exact retained_of_marked_prefix hct.le ht hU hX
      (retained_addIndex k (hRule.2.1 t hct hNoA hIA))
  · intro u hu v hv he
    apply hinj hu hv
    rwa [← hη (hu.2.trans hST),← hη (hv.2.trans hST)]

end IGBlueprint.Lib.N28_2
