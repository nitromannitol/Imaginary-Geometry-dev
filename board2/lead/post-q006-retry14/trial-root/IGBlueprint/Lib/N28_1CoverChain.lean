import IGBlueprint.Lib.N28_1CollisionGap
import IGBlueprint.Lib.N28_1FiniteChain

/-! The nonaccumulation argument on a compact time interval. The
local closing rule is applied at each successive loop; the injective
logarithmic lift supplies the uniform positive length of each interval. -/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N28_1CoverChain

theorem cover_by_first_repeats {η l : ℝ→ℂ} {s T : ℝ} (hsT : s≤T)
    (hl : ContinuousOn l (Icc s T)) (hi : InjOn l (Icc s T))
    (hexp : ∀ t∈Icc s T,Complex.exp (l t)=η t)
    (Closes Rule : ℝ→Prop) (Next : ℝ→ℝ→Prop)
    (hs : Closes s) (hRule : ∀ x,Closes x→Rule x)
    (hNext : ∀ x,Closes x→(∃ t,∃ u∈Ico x t,η u=η t)→
      ∃ t,Next x t)
    (hRead : ∀ x t,Next x t→InjOn η (Ico x t) ∧
      (∃ u∈Ioo x t,η u=η t) ∧ Closes t) :
    ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=s ∧ c n≤T ∧
      (∀ i<n,Next (c i) (c (i+1))) ∧
      (∀ i≤n,Rule (c i)) ∧ InjOn η (Icc (c n) T) := by
  obtain ⟨δ,hδ,hgap⟩ := N28_1CollisionGap.exists_collision_gap hl hi hexp
  have hstep (x : ℝ) (hx : x∈Icc s T) (hxC : Closes x)
      (hbad : ¬InjOn η (Icc x T)) :
      ∃ t∈Icc s T,Closes t ∧ Next x t ∧ x+δ≤t := by
    have hrep : ∃ t∈Icc x T,∃ u∈Ico x t,η u=η t := by
      unfold Set.InjOn at hbad
      push_neg at hbad
      obtain ⟨u,hu,v,hv,he,hne⟩ := hbad
      rcases lt_or_gt_of_ne hne with huv|hvu
      · exact ⟨v,hv,u,⟨hu.1,huv⟩,he⟩
      · exact ⟨u,hu,v,⟨hv.1,hvu⟩,he.symm⟩
    obtain ⟨v,hv,u,hu,he⟩ := hrep
    obtain ⟨t,ht⟩ := hNext x hxC ⟨v,u,hu,he⟩
    obtain ⟨hI,⟨r,hr,hη⟩,hC⟩ := hRead x t ht
    have htT : t≤T := by
      by_contra h
      have hvt : v<t := hv.2.trans_lt (lt_of_not_ge h)
      have hEq := hI ⟨hu.1,hu.2.trans hvt⟩ ⟨hv.1,hvt⟩ he
      exact hu.2.ne hEq
    have htt : t∈Icc s T := ⟨hx.1.trans (hr.1.trans hr.2).le,htT⟩
    have hrr : r∈Icc s T := ⟨hx.1.trans hr.1.le,hr.2.le.trans htT⟩
    exact ⟨t,htt,hC,ht,(add_le_add_right hr.1.le δ).trans (hgap r hrr t htt hr.2 hη)⟩
  obtain ⟨n,c,h0,hT,hStep,hInv,hEnd⟩ :=
    N28_1FiniteChain.finite_chain hsT hδ Closes (fun x=>InjOn η (Icc x T)) Next hs hstep
  exact ⟨n,c,h0,hT,hStep,fun i h=>hRule _ (hInv i h),hEnd⟩

end IGBlueprint.Lib.N28_1CoverChain

#print axioms IGBlueprint.Lib.N28_1CoverChain.cover_by_first_repeats
