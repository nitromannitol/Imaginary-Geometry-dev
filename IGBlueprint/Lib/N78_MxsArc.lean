import IGBlueprint.Lib.N78_MueBar
import IGBlueprint.Lib.N78_MuaRch
import IGBlueprint.Lib.N78_MuaPkt

/-!
# Node 78.1, `side_lower`: arcs which two lines have in common

`run_along`: an arc on two proper lines is a common run. `no_arc`: neighbours in an ordered pair have no common arc. `squeeze`: a point on a line and on a higher
one is on every line between them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxs

open IGBlueprint IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N79_1Cross (ext)

/-- An arc which lies on two lines gives a whole interval of times of the first on the second. -/
theorem run_along {f g : ℝ → ℂ} (hf : ProperLine f) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hF : ∀ ξ ∈ Icc a b, γ ξ ∈ range f) (hG : ∀ ξ ∈ Icc a b, γ ξ ∈ range g) : ∃ s u, s < u ∧ f '' Icc s u ⊆ range g := by
  have hF' : ∀ ξ ∈ Icc a b, ∃ t, f t = γ ξ := hF
  choose! κ hκ using hF'
  have κc : ContinuousOn κ (Icc a b) := by
    rw [(N77_4.proper_embedding hf).isInducing.continuousOn_iff]
    exact hc.congr fun y hy => hκ y hy
  have l1 := left_mem_Icc.2 h.le
  have l2 := right_mem_Icc.2 h.le
  have ne : κ a ≠ κ b := fun e => h.ne (hi l1 l2 ((hκ a l1).symm.trans ((congrArg f e).trans (hκ b l2))))
  have im : uIcc (κ a) (κ b) ⊆ κ '' Icc a b := by
    have := intermediate_value_uIcc (f := κ) (by rwa [uIcc_of_le h.le] : ContinuousOn κ (uIcc a b))
    rwa [uIcc_of_le h.le] at this
  refine ⟨min (κ a) (κ b), max (κ a) (κ b), min_lt_max.2 ne, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨y, hy, rfl⟩ := im ht
  rw [hκ y hy]; exact hG y hy

/-- The second path has no common arc with the first one, nor with the first one moved up by one turn. -/
theorem no_arc {I : AnnularCut} {X : DirectedPair} (hI : I.marked) (o : I.ordered X) {n : ℤ} (hn : n = 0 ∨ n = 1) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (hB : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext X.2))
    (hA : ∀ ξ ∈ Icc a b, γ ξ ∈ range (deck n ∘ ext X.1)) : False := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have pa := R.one.proper
  have pb := R.two.proper
  obtain ⟨-, -, n1, n2⟩ := o.2.2 0
  have ep : ∀ (B : Curve) (k : ℤ), ((I.extendedLine B).translate k).pos = deck k ∘ ext B := fun B k => rfl
  have e0 : ∀ B : Curve, deck 0 ∘ ext B = ext B := fun B => by funext t; simp [deck]
  rcases hn with rfl | rfl
  · obtain ⟨s, u, hsu, H⟩ := run_along pa h hc hi (by simpa only [e0] using hA) hB
    refine n1 (N77_4.sharedAny_of_shares ?_ ?_ rfl rfl ⟨s, u, hsu, ?_⟩)
    · rw [ep, e0]; exact pa
    · rw [ep, e0]; exact pb
    · rw [ep, ep, e0, e0]; exact H
  · obtain ⟨s, u, hsu, H⟩ := run_along pb h hc hi hB hA
    refine n2 (N77_4.sharedAny_of_shares ?_ ?_ rfl rfl ⟨s, u, hsu, ?_⟩)
    · rw [ep, e0]; exact pb
    · rw [ep]; exact N29_2.properLine_deck pa _
    · rw [ep, ep, e0]; exact H

/-- A point on a line and on a higher line is on every line between. -/
theorem squeeze {f g h : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g) (h2 : Below g h) {z : ℂ}
    (hz : z ∈ range f) (hz' : z ∈ range h) : z ∈ range g := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, ht⟩ := hz'
  exact N29_5Fin.mem_range_of_notMem hg (h1.down hf s) (ht ▸ h2.up hh t)

end IGBlueprint.Lib.N78_Mxs
