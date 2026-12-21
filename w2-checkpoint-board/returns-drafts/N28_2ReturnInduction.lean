import IGBlueprint.Lib.N28_2CleanApproach
import IGBlueprint.Lib.N28_2StoppedChain

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Induction over an actual finite sequence of loop closures.
A fresh-slit construction at unique past visits initializes a
whole clean loop and its short incoming approach. The local
closing construction then advances through each nonrepeating
inter-closure interval and reaches every earlier tested time. -/
theorem return_chain_induction {a : PlaneRay} {T s : ℝ}
    (hg : a.geometricTo T) (hs : s<T) (hChain : prefixReturnChains a T)
    {R : ℝ→Prop}
    (hFresh : ∀ t≤T,(∀ u<t,a.η u≠a.η t) → R t)
    (hClose : ∀ u r t, t≤T → a.closes u r → r<t →
      (a.X r=0 ∨ a.X r=fullTurn) → InjOn a.η (Icc r t) → a.retained r t →
      (∀ q∈Ico u r,R q) → ∀ q∈Icc r t,R q) : R s := by
  obtain ⟨n,c,hc₀,hClean,hcn,hLoops,hRules,hLast⟩ := hChain s T le_rfl
  have hc₀T : c 0≤T := hc₀.le.trans (min_le_right _ _)
  obtain ⟨a₀,u₀,ha₀,hClose₀,hUnique⟩ := clean_approach_unique hg hc₀T hClean
  have hStart : ∀ q∈Ico a₀ (c 0),R q := fun q hq => hFresh q (hq.2.le.trans hc₀T) (hUnique q hq)
  have hmono : Monotone (fun i : ℕ => c (min i n)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i<n
    · rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
      obtain ⟨_,u,hu,_⟩ := hLoops i hi
      exact (hu.1.trans hu.2).le
    · rw [min_eq_right (le_of_not_gt hi),min_eq_right ((le_of_not_gt hi).trans (Nat.le_succ i))]
  have hciT (i : ℕ) (hi : i≤n) : c i≤T := by
    have hh := hmono hi
    rw [min_eq_left hi,min_self] at hh
    exact hh.trans hcn
  have hStep (i : ℕ) (hi : i≤n) : ∃ u, a₀≤u ∧ a.closes u (c i) ∧ ∀ q∈Ico a₀ (c i),R q := by
    induction i with
    | zero => exact ⟨u₀,ha₀.le,hClose₀,hStart⟩
    | succ i ih =>
      have hi' : i<n := Nat.lt_of_succ_le hi
      obtain ⟨u,hu,hCl,hEarlier⟩ := ih hi'.le
      obtain ⟨hInj,v,hv,hCl'⟩ := hLoops i hi'
      have hci : c i<c (i+1) := hv.1.trans hv.2
      have ha₀ci : a₀<c i := hu.trans_lt hCl.1
      refine ⟨v,ha₀ci.le.trans hv.1.le,hCl',?_⟩
      intro q hq
      by_cases hqOld : q<c i
      · exact hEarlier q ⟨hq.1,hqOld⟩
      · let t := max q ((c i+c (i+1))/2)
        have hct : c i<t := (show c i<(c i+c (i+1))/2 by linarith).trans_le (le_max_right _ _)
        have htNext : t<c (i+1) := max_lt hq.2 (by linarith)
        have htT := htNext.le.trans (hciT (i+1) hi)
        have htSub : Icc (c i) t⊆Ico (c i) (c (i+1)) := fun v hv => ⟨hv.1,hv.2.trans_lt htNext⟩
        have hIt : InjOn a.η (Icc (c i) t) := hInj.mono htSub
        have hNo : ¬a.repeats (c i) t := by
          rintro ⟨v,hv,he⟩
          exact hv.2.ne (hIt (Ico_subset_Icc_self hv) ⟨hct.le,le_rfl⟩ he)
        have hrule := hRules i hi'.le
        have hRet := hrule.2 t hct htT hNo hIt
        apply hClose u (c i) t htT hCl hct hrule.1 hIt hRet
          (fun q hq => hEarlier q ⟨hu.trans hq.1,hq.2⟩) q
        exact ⟨le_of_not_gt hqOld,le_max_left _ _⟩
  obtain ⟨u,hu,hCl,hEarlier⟩ := hStep n le_rfl
  have ha₀s : a₀≤s := ha₀.le.trans (hClose₀.1.le.trans (hc₀.le.trans (min_le_left _ _)))
  by_cases hsOld : s<c n
  · exact hEarlier s ⟨ha₀s,hsOld⟩
  · have hct : c n<T := (le_of_not_gt hsOld).trans_lt hs
    have hNo : ¬a.repeats (c n) T := by
      rintro ⟨v,hv,he⟩
      exact hv.2.ne (hLast (Ico_subset_Icc_self hv) ⟨hct.le,le_rfl⟩ he)
    have hrule := hRules n le_rfl
    exact hClose u (c n) T le_rfl hCl hct hrule.1 hLast
      (hrule.2 T hct le_rfl hNo hLast) (fun q hq => hEarlier q ⟨hu.trans hq.1,hq.2⟩)
      s ⟨le_of_not_gt hsOld,hs.le⟩

end IGBlueprint.Lib.N28_2
