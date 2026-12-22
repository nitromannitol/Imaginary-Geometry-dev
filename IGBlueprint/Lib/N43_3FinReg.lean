import IGBlueprint.Lib.N43_3FinLnc

/-!
# Node 43.3: the conclusion for one field

For one field for which the first landing is regular (`Reg`), the symmetries hold (`Rays`) and the second stage is as in
`Second`, both arms match their shores (`shore`) and are carried to each other by the exchange (`code`). No probability here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput} {s : Side} {E : Finset ℝ}

/-- The first landings of the two rays. -/
structure Reg (a : ArmInput) (E : Finset ℝ) : Prop where
  big : 8 ≤ a.K
  ends : a.w.twoEnded a.K
  up : a.z ∈ H
  closed : ∀ s : Side, Ray.closedAt hWin a.z (a.incoming s) (a.initial s)
  real : ∀ s : Side, (a.initial s).finish = realPt (a.land s)
  off : ∀ s : Side, a.land s ∉ a.w.breaks ∪ E
  simple : ∀ s : Side, (a.initial s).Simple
  inside : ∀ s : Side, (a.initial s).openTrace ⊆ half
  gap : ∀ s : Side, (Passage.ray hWin a.z (a.incoming s) a.k s.θ).wallGap a.k (a.land s) (a.b.value (a.land s)) s.opp
    (s.opp.sign * a.contactGap s)
  sides : ∀ s : Side, a.land s ∈ s.opp.ray → a.w.cum s.opp |a.land s| < 0 ∨ crit a.K < a.w.cum s.opp |a.land s|

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

theorem value_realPt (x : ℝ) : (value (realPt x)).re = x := rfl

theorem zero_real : (pt 0 : Sph) = realPt 0 := by unfold realPt; rw [Complex.ofReal_zero]

namespace Reg

variable (h : Reg a E)
include h

theorem ne (s : Side) : a.land s ≠ 0 := fun e => h.off s (Finset.mem_union_left _ (e ▸ zero_mem_breaks a.w))

theorem side (s : Side) : a.land s ∈ s.ray ∨ a.land s ∈ s.opp.ray := by
  obtain ⟨t, ht⟩ := side_of (h.ne s)
  cases s <;> cases t
  · exact .inl ht
  · exact .inr ht
  · exact .inr ht
  · exact .inl ht

omit h in
theorem not_both {x : ℝ} (s : Side) (h1 : x ∈ s.ray) (h2 : x ∈ s.opp.ray) : False := by
  have h1' : 0 < s.sign * x := h1
  have h2' : 0 < s.opp.sign * x := h2
  cases s <;> simp only [Side.sign, Side.opp] at h1' h2' <;> linarith

theorem crit_nonneg : 0 ≤ crit a.K := by have := h.big; unfold crit; linarith

omit h in
/-- The number which decides the frame of the second stage. -/
theorem lg_iff (hm : (mirrored flip a).first = (a.initial .right).map mirror) (hr : (a.initial s).finish = realPt (a.land s))
    (hs : a.land s ∈ s.opp.ray) : Lg a s ↔ crit a.K < a.w.cum s.opp |a.land s| := by
  cases s
  · show crit a.K < a.w.cum .right (a.land .left) ↔ _
    have : 0 < (1 : ℝ) * a.land .left := hs
    rw [abs_of_pos (by linarith)]
    exact Iff.rfl
  · have h1 : (mirrored flip a).x = -a.land .right := by
      show (value ((mirrored flip a).first).finish).re = _
      rw [hm, sym_mirror.finish, hr, mirror_realPt, value_realPt]
    have h2 : a.land .right < 0 := by
      have : 0 < (-1 : ℝ) * a.land .right := hs
      linarith
    show crit a.K < a.w.swap.cum .right (mirrored flip a).x ↔ _
    rw [h1, cum_swap, abs_of_neg h2]

section Wrong

variable {b : ArmInput} {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (hL : Launch a s b ρ r τ)
include hL

theorem launch_finish : b.first.finish = realPt (r (a.land s)) := by
  have h1 := hL.sym.finish b.first
  rw [hL.first, h.real] at h1
  rw [← hL.sym.invol b.first.finish, ← h1, hL.sym.real _ (h.ne s)]

theorem launch_x : b.x = r (a.land s) := by
  show (value b.first.finish).re = _
  rw [h.launch_finish hL, value_realPt]

theorem launch_wrong (hR : Rays a) (hs : a.land s ∈ s.opp.ray) : Wrong b := by
  have h1 : b.x ∈ Side.right.ray := by
    rw [h.launch_x hL]
    have := hL.sym.side _ _ hs
    have e : τ s.opp = .right := by
      have h1 := hL.left
      have h2 := hL.right
      cases s
      · exact h2
      · exact h1
    rwa [e] at this
  have h2 : r b.x = a.land s := by rw [h.launch_x hL, hL.sym.back _ (h.ne s)]
  have h3 : 0 < b.x := by have : 0 < (1 : ℝ) * b.x := h1; linarith
  refine ⟨h3, ?_⟩
  have h4 : b.x ∉ b.w.breaks := fun h' => h.off s (Finset.mem_union_left _ (h2 ▸ (hL.breaks _ h3.ne').1 h'))
  have h5 := hL.cum .right b.x h1 h4
  rw [abs_of_pos h3, h2, hL.right] at h5
  rw [h5]
  have h6 := h.sides s hs
  split_ifs with h7
  · have := (lg_iff hR.mir (h.real s) hs).1 h7; linarith
  · exact h6.resolve_right fun h8 => h7 ((lg_iff hR.mir (h.real s) hs).2 h8)

end Wrong

omit h in
/-- The arm which stops at its first landing. -/
theorem arm_right (hs : a.land s ∈ s.ray) :
    arm flip a s = ⟨a.incoming s, a.contactGap s, none, a.initial s, a.contactGap s⟩ := if_pos hs

omit h in
theorem arm_wrong (hs : a.land s ∈ s.opp.ray) : arm flip a s =
    let b := launch flip a s
    let z := (a.initial s).join ((b.slit.tail b).map (restore flip a s))
    ⟨a.incoming s, a.contactGap s, some (b.slit.word b, b.slit.second b), z,
      -a.w.cum s |(value z.finish).re| * lam a.K⟩ := if_neg fun h' => not_both s h' hs

omit h in
/-- The path of the second stage, carried back. -/
theorem path_wrong {r τ} (hL : Launch a s (launch flip a s) (restore flip a s) r τ)
    (hs : a.land s ∈ s.opp.ray) (hS : Second (launch flip a s) (sat E)) : (arm flip a s).path =
      ((launch flip a s).first.join ((launch flip a s).slit.tail (launch flip a s))).map (restore flip a s) := by
  rw [arm_wrong hs, hL.sym.join hS.start.symm, hL.first]

omit h in
theorem left_of_neg {y : ℝ} (hy : y < 0) : y ∈ Side.left.ray := by show 0 < (-1 : ℝ) * y; linarith

theorem avoid_first : Disjoint (a.initial s).trace (insert pole (realPt '' (a.w.breaks ∪ E : Finset ℝ))) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, rfl⟩ hp
  have h0 : pt a.z = (a.initial s).run 0 := (h.closed s).2.2.1.symm
  have key : ∀ q ∈ half, q ∉ insert pole (realPt '' (a.w.breaks ∪ E : Finset ℝ)) := by
    rintro q ⟨u, hu, rfl⟩ hq
    rcases hq with hq | ⟨x, -, hx⟩
    · exact OnePoint.coe_ne_infty u hq
    · have e : ((x : ℝ) : ℂ) = u := OnePoint.coe_injective hx
      have hu' : 0 < u.im := hu
      rw [← e, Complex.ofReal_im] at hu'
      exact lt_irrefl _ hu'
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1, ← h0] at hp
    exact key _ ⟨_, h.up, rfl⟩ hp
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2, show (a.initial s).run 1 = _ from h.real s] at hp
    rcases hp with hp | ⟨x, hx, hp⟩
    · exact OnePoint.coe_ne_infty _ hp
    · exact h.off s (realPt_inj hp ▸ hx)
  · exact key _ (h.inside s ⟨t, ⟨h1, h2⟩, rfl⟩) hp

end Reg

end IGBlueprint.Lib.N43_3Fin
