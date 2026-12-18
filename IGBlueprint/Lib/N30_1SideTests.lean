import IGBlueprint.Lib.N30_1LocalBank
import Mathlib.Topology.Order.LeftRight

/-! Elementary local side tests in a straightened bank. Absence of a
switch, and nonzero visits arbitrarily close from both time directions,
imply a consistent weak side. This property transports between
ambient flattenings of the same local bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1SideTests

/-- If both time directions visit off the real line and neither
opposite signed switch occurs, the whole local traversal stays in
one closed half-plane. -/
theorem eventually_weak_side_of_no_switch {h : ℝ → ℝ} {t : ℝ} (h0 : h t = 0)
    (hleft : ∃ᶠ u in 𝓝[<] t, h u ≠ 0)
    (hright : ∃ᶠ u in 𝓝[>] t, h u ≠ 0)
    (hpn : ¬ ((∃ᶠ u in 𝓝[<] t, 0 < h u) ∧ ∃ᶠ u in 𝓝[>] t, h u < 0))
    (hnp : ¬ ((∃ᶠ u in 𝓝[<] t, h u < 0) ∧ ∃ᶠ u in 𝓝[>] t, 0 < h u)) :
    (∀ᶠ u in 𝓝 t, 0 ≤ h u) ∨ ∀ᶠ u in 𝓝 t, h u ≤ 0 := by
  have hL : (∃ᶠ u in 𝓝[<] t, 0 < h u) ∨ ∃ᶠ u in 𝓝[<] t, h u < 0 :=
    frequently_or_distrib.1 (hleft.mono fun _ h => (lt_or_gt_of_ne h).symm)
  have hR : (∃ᶠ u in 𝓝[>] t, 0 < h u) ∨ ∃ᶠ u in 𝓝[>] t, h u < 0 :=
    frequently_or_distrib.1 (hright.mono fun _ h => (lt_or_gt_of_ne h).symm)
  have combine {P : ℝ → Prop} (hL : ∀ᶠ u in 𝓝[<] t, P u)
      (hR : ∀ᶠ u in 𝓝[>] t, P u) (ht : P t) : ∀ᶠ u in 𝓝 t, P u := by
    rw [← nhdsNE_sup_pure t,← nhdsLT_sup_nhdsGT t]
    exact eventually_sup.2 ⟨eventually_sup.2 ⟨hL,hR⟩,by simpa using ht⟩
  rcases hL with hpL | hnL
  · have hnR : ¬ ∃ᶠ u in 𝓝[>] t, h u < 0 := fun h => hpn ⟨hpL,h⟩
    have hpR := hR.resolve_right hnR
    have hnL : ¬ ∃ᶠ u in 𝓝[<] t, h u < 0 := fun h => hnp ⟨h,hpR⟩
    exact Or.inl (combine ((not_frequently.1 hnL).mono fun _ h => le_of_not_gt h)
      ((not_frequently.1 hnR).mono fun _ h => le_of_not_gt h) (by rw [h0]))
  · have hpR : ¬ ∃ᶠ u in 𝓝[>] t, 0 < h u := fun h => hnp ⟨hnL,h⟩
    have hnR := hR.resolve_left hpR
    have hpL : ¬ ∃ᶠ u in 𝓝[<] t, 0 < h u := fun h => hpn ⟨h,hnR⟩
    exact Or.inr (combine ((not_frequently.1 hpL).mono fun _ h => le_of_not_gt h)
      ((not_frequently.1 hpR).mono fun _ h => le_of_not_gt h) (by rw [h0]))

/-- The image of a preconnected set avoiding the real line is wholly
on one open side of that line. -/
theorem sign_of_preconnected_image {S : Set ℂ} {T : ℂ → ℂ}
    (hS : IsPreconnected S) (hTc : ContinuousOn T S)
    (hno : ∀ z ∈ S, (T z).im ≠ 0) :
    (∀ z ∈ S, 0 < (T z).im) ∨ ∀ z ∈ S, (T z).im < 0 := by
  let U : Set ℂ := {z | 0 < z.im}
  let V : Set ℂ := {z | z.im < 0}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hV : IsOpen V := isOpen_lt continuous_im continuous_const
  have hdis : Disjoint U V := by
    refine disjoint_left.2 fun z h h' => ?_
    change 0 < z.im at h
    change z.im < 0 at h'
    exact h.not_ge h'.le
  have hpre := hS.image T hTc
  have hsub : T '' S ⊆ U ∪ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact (lt_or_gt_of_ne (hno z hz)).symm
  by_cases h : (T '' S ∩ U).Nonempty
  · exact Or.inl (fun z hz => hpre.subset_left_of_subset_union hU hV hdis hsub h (mem_image_of_mem T hz))
  · exact Or.inr (fun z hz => (hsub (mem_image_of_mem T hz)).resolve_left
      (fun h' => h ⟨T z,mem_image_of_mem T hz,h'⟩))

/-- A local change of flattening sending the real bank to itself
preserves one-sidedness, allowing reversal of the sign. -/
theorem eventually_weak_side_under_flattening {X : Type*} {l : Filter X} {q : X → ℂ}
    {T : ℂ → ℂ} (hTc : Continuous T) {r : ℝ} (hr : 0 < r)
    (hreal : ∀ z ∈ ball (0 : ℂ) r, (T z).im = 0 ↔ z.im = 0)
    (hlim : Tendsto q l (𝓝 0))
    (hside : (∀ᶠ x in l, 0 ≤ (q x).im) ∨ ∀ᶠ x in l, (q x).im ≤ 0) :
    (∀ᶠ x in l, 0 ≤ (T (q x)).im) ∨ ∀ᶠ x in l, (T (q x)).im ≤ 0 := by
  have hnear : ∀ᶠ x in l, q x ∈ ball (0 : ℂ) r := hlim.eventually (ball_mem_nhds _ hr)
  rcases hside with hp | hn
  · have hsign := sign_of_preconnected_image ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected
      (T := T) hTc.continuousOn (fun z hz h => hz.1.ne' ((hreal z hz.2).1 h))
    rcases hsign with h | h
    · left
      filter_upwards [hnear,hp] with x hx hx'
      rcases hx'.lt_or_eq with hx' | hx'
      · exact (h _ ⟨hx',hx⟩).le
      · exact ((hreal _ hx).2 hx'.symm).symm.le
    · right
      filter_upwards [hnear,hp] with x hx hx'
      rcases hx'.lt_or_eq with hx' | hx'
      · exact (h _ ⟨hx',hx⟩).le
      · exact ((hreal _ hx).2 hx'.symm).le
  · have hsign := sign_of_preconnected_image ((convex_halfSpace_im_lt 0).inter (convex_ball 0 r)).isPreconnected
      (T := T) hTc.continuousOn (fun z hz h => hz.1.ne ((hreal z hz.2).1 h))
    rcases hsign with h | h
    · left
      filter_upwards [hnear,hn] with x hx hx'
      rcases hx'.lt_or_eq with hx' | hx'
      · exact (h _ ⟨hx',hx⟩).le
      · exact ((hreal _ hx).2 hx').symm.le
    · right
      filter_upwards [hnear,hn] with x hx hx'
      rcases hx'.lt_or_eq with hx' | hx'
      · exact (h _ ⟨hx',hx⟩).le
      · exact ((hreal _ hx).2 hx').le

end IGBlueprint.Lib.N30_1SideTests
