import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N40_3FinWall
import MoT.S08CB
import MoT.S08CDef

/-!
# Piece 8c, part C: the later time as a homeomorphism

For a good ray `e` whose line is below its translate: the map `(s, u) ↦ max s u` from the contact pairs to `ℝ` is proper, strictly
increasing, and its range is the set of repeat times.
-/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08C
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {e : PlaneRay} {l : ℝ → ℂ}

/-- A continuous lift differs from the line of the ray by a constant multiple of `2πi`. -/
theorem lift_eq (h : N37_4Fin.Ln e) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = e.η t) :
    ∃ n : ℤ, ∀ t, l t = IGBlueprint.deck n (e.tipLog t) := by
  have hx (t : ℝ) : ∃ n : ℤ, l t = e.tipLog t + n * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 ((he t).trans (h.fine.exp t).symm)
  choose n hn using hx
  have hc : Continuous fun t => (n t : ℝ) := by
    have h1 : Continuous fun t => (l t - e.tipLog t).im / (2 * π) :=
      (Complex.continuous_im.comp (hl.sub h.fine.cont)).div_const _
    refine h1.congr fun t => ?_
    rw [hn t, add_sub_cancel_left, show ((n t : ℂ) * (2 * π * Complex.I)).im = n t * (2 * π) by simp]
    exact mul_div_cancel_right₀ _ Real.two_pi_pos.ne'
  have hc' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  refine ⟨n 0, fun t => ?_⟩
  rw [hn t, PreconnectedSpace.constant inferInstance hc' (x := t) (y := 0)]
  simp only [IGBlueprint.deck, fullTurn]; push_cast; ring

/-- The contact pairs do not depend on the lift. -/
theorem mem_pairs (h : N37_4Fin.Ln e) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = e.η t) (x : ℝ × ℝ) :
    x ∈ contactPairs l ↔ e.tipLog x.1 = IGBlueprint.deck 1 (e.tipLog x.2) := by
  obtain ⟨n, hn⟩ := lift_eq h hl he
  show l x.1 = l x.2 + 2 * π * Complex.I ↔ _
  rw [hn, hn]
  simp only [IGBlueprint.deck, fullTurn]; push_cast
  constructor <;> intro h1 <;> linear_combination h1

section Pairs
variable (h : N37_4Fin.Ln e) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = e.η t)
include h hl he

theorem pair_ne {x : ℝ × ℝ} (hx : x ∈ contactPairs l) : x.1 ≠ x.2 := fun h1 =>
  deck_one_ne (e.tipLog x.2) (by rw [mem_pairs h hl he, h1] at hx; exact hx)

theorem pair_order {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l) : x.1 < y.1 ↔ x.2 < y.2 :=
  mono h.fine.line h.below ((mem_pairs h hl he x).1 hx) ((mem_pairs h hl he y).1 hy)

theorem max_lt_of_lt {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l) (h1 : x.1 < y.1) :
    max x.1 x.2 < max y.1 y.2 := max_lt_max h1 ((pair_order h hl he hx hy).1 h1)

theorem max_lt_iff_lt {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l) :
    x.1 < y.1 ↔ max x.1 x.2 < max y.1 y.2 := by
  refine ⟨max_lt_of_lt h hl he hx hy, fun h1 => ?_⟩
  rcases lt_trichotomy x.1 y.1 with h2 | h2 | h2
  · exact h2
  · have h3 : x.2 = y.2 := le_antisymm (not_lt.1 fun h3 => ((pair_order h hl he hy hx).2 h3).ne' h2)
      (not_lt.1 fun h3 => ((pair_order h hl he hx hy).2 h3).ne h2)
    rw [h2, h3] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd h1 (max_lt_of_lt h hl he hy hx h2).not_gt

omit h hl in
theorem pair_eta {x : ℝ × ℝ} (hx : x ∈ contactPairs l) : e.η x.1 = e.η x.2 := by
  rw [← he, ← he, show l x.1 = l x.2 + 2 * π * Complex.I from hx, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem pair_min_max {x : ℝ × ℝ} (hx : x ∈ contactPairs l) :
    min x.1 x.2 < max x.1 x.2 ∧ e.η (min x.1 x.2) = e.η (max x.1 x.2) := by
  refine ⟨min_lt_max.2 (pair_ne h hl he hx), ?_⟩
  rcases le_total x.1 x.2 with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1, pair_eta he hx]
  · rw [min_eq_right h1, max_eq_left h1, pair_eta he hx]

/-- The earlier time is the last visit before the later one. -/
theorem pair_last {x : ℝ × ℝ} (hx : x ∈ contactPairs l) :
    IsGreatest {r | r < max x.1 x.2 ∧ e.η r = e.η (max x.1 x.2)} (min x.1 x.2) :=
  ⟨pair_min_max h hl he hx, fun r hr => last_visit h.fine.line h.below ((mem_pairs h hl he x).1 hx) hr.1
    (by rw [h.fine.exp, h.fine.exp]; exact hr.2)⟩

theorem range_max : range (fun x : contactPairs l => max x.1.1 x.1.2) = repeatTimes e.η := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, pair_min_max h hl he x.2⟩
  · rintro ⟨u, huv, hu⟩
    obtain ⟨w, -, h2, h3⟩ := next h.fine.line h.below huv (by rw [h.fine.exp, h.fine.exp]; exact hu)
    rcases h3 with h3 | h3
    · exact ⟨⟨(v, w), (mem_pairs h hl he _).2 h3⟩, max_eq_left h2.le⟩
    · exact ⟨⟨(w, v), (mem_pairs h hl he _).2 h3⟩, max_eq_right h2.le⟩

omit h he in
theorem isClosed_pairs : IsClosed (contactPairs l) :=
  isClosed_eq (hl.comp continuous_fst) ((hl.comp continuous_snd).add continuous_const)

theorem isProperMap_max : IsProperMap (fun x : contactPairs l => max x.1.1 x.1.2) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩
  obtain ⟨b, hb⟩ := hK.bddAbove
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨m, hma, hm⟩ := N29_6Fin.exists_early h.fine.good (min_le_right a b)
  refine (isClosed_pairs hl).isClosedEmbedding_subtypeVal.isInducing.isCompact_iff.2 ?_
  have hC : IsClosed (Subtype.val '' ((fun x : contactPairs l => max x.1.1 x.1.2) ⁻¹' K)) :=
    (isClosed_pairs hl).isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage (by fun_prop))
  refine (isCompact_Icc (a := ((m, m) : ℝ × ℝ)) (b := (b, b))).of_isClosed_subset hC ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : max x.1.1 x.1.2 ≤ b := hb hx
  have h2 : a ≤ max x.1.1 x.1.2 := ha hx
  have h3 := hm _ _ ⟨(min_le_left a b).trans h2, h1⟩ (pair_min_max h hl he x.2).2
  exact ⟨⟨h3.trans (min_le_left _ _), h3.trans (min_le_right _ _)⟩, ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩⟩

theorem isClosedEmbedding_max : Topology.IsClosedEmbedding (fun x : contactPairs l => max x.1.1 x.1.2) := by
  refine .of_continuous_injective_isClosedMap (by fun_prop) (fun x y hxy => ?_) (isProperMap_max h hl he).isClosedMap
  have h1 : x.1.1 = y.1.1 := le_antisymm
    (not_lt.1 fun h1 => (max_lt_of_lt h hl he y.2 x.2 h1).ne' hxy) (not_lt.1 fun h1 => (max_lt_of_lt h hl he x.2 y.2 h1).ne hxy)
  have h2 : x.1.2 = y.1.2 := le_antisymm (not_lt.1 fun h2 => ((pair_order h hl he y.2 x.2).2 h2).ne' h1)
    (not_lt.1 fun h2 => ((pair_order h hl he x.2 y.2).2 h2).ne h1)
  exact Subtype.ext (Prod.ext h1 h2)

/-- **The later time is a strictly increasing homeomorphism onto the repeat times.** -/
theorem exists_homeo : ∃ f : contactPairs l ≃ₜ repeatTimes e.η,
    (∀ x, (f x : ℝ) = max x.1.1 x.1.2) ∧ ∀ x y, x.1.1 < y.1.1 ↔ f x < f y := by
  let f := (isClosedEmbedding_max h hl he).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_max h hl he))
  have hf (x : contactPairs l) : (f x : ℝ) = max x.1.1 x.1.2 := rfl
  exact ⟨f, hf, fun x y => by rw [← Subtype.coe_lt_coe, hf, hf]; exact max_lt_iff_lt h hl he x.2 y.2⟩

end Pairs

/-- The repeat times are closed. -/
theorem isClosed_repeatTimes (h : N37_4Fin.Ln e) : IsClosed (repeatTimes e.η) := by
  rw [← range_max h h.fine.cont h.fine.exp]
  exact (isClosedEmbedding_max h h.fine.cont h.fine.exp).isClosed_range

/-- Repeats are exactly collisions. -/
theorem repeatTimes_eq (h : N37_4Fin.Ln e) : repeatTimes e.η = {v | e.X v = 0 ∨ e.X v = 2 * π} := by
  ext v
  exact ⟨fun ⟨u, hu, hv⟩ => N28_1Fin.collision_of_repeat h.fine.good hu hv, fun hX => N29_6Fin.repeat_of_collision h.fine.good hX⟩

end MoT.S08C
