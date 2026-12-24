import IGBlueprint.Lib.N14_1FinTrcChnArcRgt

/-!
# The plane part of the arcs, left side

The chord is on the left side, its crossing is in the box `G` of the model, and the curves which bound its region pass the test of the right curves. `arcD_left`: the set
`D` of `arcD_of` is the complement of the half plane, the levels outside `(-17 a / 16, 17 a / 16)` and the sector of the angles between `7 θ / 8` and `9 θ / 8`. The right
test is in `D`, and the box `G` misses it by `Fits.low` and `Fits.off`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- **The plane part of the arcs, left side.** -/
theorem arcD_left : ArcD .left := by
  refine arcD_of (fun a θ _ _ => halfᶜ ∪ ({p | ¬ high (-(17 * a / 16)) p} ∪ ({p | ¬ low (17 * a / 16) p} ∪
    lbx (-(2 * a)) (2 * a) (7 * θ / 8) (9 * θ / 8)))) ?_
  intro a θ ha h0 h1 e γ hγ G hf
  have hπ := Real.pi_lt_four
  refine ⟨?_, disjoint_left.2 fun p hp hn => ?_, fun p hp => .inl hp, fun σ i0 p hp => Nr.self i0 ?_⟩
  · exact N17_2Far.isOpen_half.isClosed_compl.union ((N10_9Fin.isClosed_not_high _).union ((N10_9Fin.isClosed_not_low _).union (lbx_closed _ _ _ _)))
  · have hA : p ∈ G.area := core_area hp
    have hb := hf.low hA
    rcases hn with h2 | h2 | h2 | h2
    · exact h2 (hf.valid.2.2 hA)
    · exact h2 (N10_8Fin.not_low_high (by linarith) hb.2)
    · exact h2 (N10_8Fin.not_high_low (by linarith) hb.1)
    · obtain ⟨ζ, rfl, -, -, i3, i4⟩ := lbx_out h2
      exact hf.off ζ (by linarith) (by linarith) hA
  · have strip : ∀ ζ : ℂ, 7 * θ / 8 ≤ ζ.im → ζ.im ≤ 9 * θ / 8 → logPoint ζ ∈ (halfᶜ ∪ ({p | ¬ high (-(17 * a / 16)) p} ∪ ({p | ¬ low (17 * a / 16) p} ∪
        lbx (-(2 * a)) (2 * a) (7 * θ / 8) (9 * θ / 8))) : Set Sph) := fun ζ i3 i4 => by
      by_cases i1 : -(2 * a) ≤ ζ.re
      · by_cases i2 : ζ.re ≤ 2 * a
        · exact .inr (.inr (.inr (mem_lbx i1 i2 i3 i4)))
        · exact .inr (.inr (.inl fun h3 => by have := N10_9Fin.low_log.1 h3; linarith))
      · exact .inr (.inl fun h3 => by have := N10_9Fin.high_log.1 h3; linarith)
    rcases hp with (h2 | ⟨ζ, hζ, rfl⟩) | h2 | (h2 | ⟨ζ, hζ, rfl⟩)
    · exact .inr (.inl fun h3 => high_low_false (by linarith) h3 h2)
    · obtain ⟨i1, i2⟩ := abs_lt.1 hζ.2
      exact strip ζ (by linarith) (by linarith)
    · obtain ⟨ζ, rfl, -, -, i3, i4⟩ := core_ray h0 h2
      exact strip ζ (by linarith) (by linarith)
    · exact .inr (.inr (.inl fun h3 => high_low_false (by linarith) h2 h3))
    · obtain ⟨i1, i2⟩ := abs_lt.1 hζ.2
      exact strip ζ (by linarith) (by linarith)

/-- **The chain of cuts, left side.** -/
theorem chainS_left : ChainS .left := chainS_of_dat arcD_left

end IGBlueprint.Lib.N14_1FinTrc
