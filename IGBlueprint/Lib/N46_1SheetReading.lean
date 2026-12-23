import IGBlueprint.S29Off
import IGBlueprint.S29Cones
import IGBlueprint.S27Common
import IGBlueprint.Lib.N46_1RunsOn
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_2

/-! Node 46.1: the sheet which the first arm joins is a measurable function of its mark,
given that along a sequence of sub-arcs chosen from the curves of the arm the late bank
readings sit a known number of periods below values read off the curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- From late bank readings `V k - n r` of the mark, the integer `n`. The arm joins the wall
at a time which its curves do not tell, so only the late terms of the sequence are used. -/
theorem sheet_reading_of (p : Seed) (hr : 0 < p.r) (u : ℂ)
    (I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ) (V : ℕ → (ℚ → Option Curve) → ℝ)
    (hI : ∀ k, Measurable (I k)) (hV : ∀ k, Measurable (V k))
    (h : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n → ∀ᶠ k in atTop,
      (regularPair p x.rep u).1.2 (I k (regularPair p x.rep u).1.1).1
          (I k (regularPair p x.rep u).1.1).2.1 (I k (regularPair p x.rep u).1.1).2.2.1
          (I k (regularPair p x.rep u).1.1).2.2.2 =
        some (V k (regularPair p x.rep u).1.1 - n * p.r)) :
    ∃ R : RegularMark → ℤ, Measurable R ∧ ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n →
      R (regularPair p x.rep u).1 = n := by
  let G : RegularMark × (ℚ × ℚ × ℚ × ℚ) → ℝ := fun z =>
    (z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).getD 0
  have hG : Measurable G := measurable_from_prod_countable_left fun i =>
    (N21_1Pair.measurable_option_getD (0 : ℝ)).comp
      ((measurable_pi_apply i.2.2.2).comp ((measurable_pi_apply i.2.2.1).comp
        ((measurable_pi_apply i.2.1).comp ((measurable_pi_apply i.1).comp measurable_snd))))
  let g : ℕ → RegularMark → ℤ := fun k m => ⌊(V k m.1 - G (m, I k m.1)) / p.r⌋
  have hg : ∀ k, Measurable (g k) := fun k =>
    Int.measurable_floor.comp ((((hV k).comp measurable_fst).sub
      (hG.comp (measurable_id.prodMk ((hI k).comp measurable_fst)))).div_const _)
  let S : ℤ → Set RegularMark := fun n => {m | ∀ᶠ k in atTop, g k m = n}
  have hS : ∀ n, MeasurableSet (S n) := by
    intro n
    have e : S n = ⋃ K : ℕ, ⋂ k : ℕ, ⋂ _ : K ≤ k, g k ⁻¹' {n} := by
      ext m
      simp [S, eventually_atTop]
    rw [e]
    exact .iUnion fun K => .iInter fun k => .iInter fun _ => hg k (measurableSet_singleton n)
  have huniq : ∀ m n n', m ∈ S n → m ∈ S n' → n = n' := by
    intro m n n' h1 h2
    obtain ⟨k, hk, hk'⟩ := (h1.and h2).exists
    exact hk.symm.trans hk'
  let R : RegularMark → ℤ := fun m => if hm : ∃ n, m ∈ S n then hm.choose else 0
  have hR : ∀ m n, m ∈ S n → R m = n := by
    intro m n hm
    have he : ∃ n, m ∈ S n := ⟨n, hm⟩
    simp only [R, dif_pos he]
    exact huniq m _ _ he.choose_spec hm
  refine ⟨R, measurable_to_countable' fun n => ?_, ?_⟩
  · have e : R ⁻¹' {n} = S n ∪ (if n = 0 then (⋃ j, S j)ᶜ else ∅) := by
      ext m
      by_cases hm : ∃ j, m ∈ S j
      · obtain ⟨j, hj⟩ := hm
        have hne : m ∉ (⋃ j, S j)ᶜ := fun h => h (mem_iUnion.2 ⟨j, hj⟩)
        have : m ∉ (if n = 0 then (⋃ j, S j)ᶜ else ∅) := by
          split_ifs
          exacts [hne, notMem_empty m]
        rw [mem_preimage, mem_singleton_iff, hR m j hj, mem_union, or_iff_left this]
        exact ⟨fun h => h ▸ hj, fun h => huniq m _ _ hj h⟩
      · have h0 : R m = 0 := by simp only [R, dif_neg hm]
        have h1 : m ∈ (⋃ j, S j)ᶜ := fun h => hm (mem_iUnion.1 h)
        have h2 : m ∉ S n := fun h => hm ⟨n, h⟩
        rw [mem_preimage, mem_singleton_iff, h0, mem_union, or_iff_right h2]
        split_ifs with hn
        · exact ⟨fun _ => h1, fun _ => hn.symm⟩
        · exact ⟨fun h => (hn h.symm).elim, fun h => h.elim⟩
    rw [e]
    refine (hS n).union ?_
    split_ifs
    exacts [(MeasurableSet.iUnion hS).compl, .empty]
  · filter_upwards [h] with x hx n hn
    refine hR _ _ ((hx n hn).mono fun k hk => ?_)
    have e : G ((regularPair p x.rep u).1, I k (regularPair p x.rep u).1.1) =
        V k (regularPair p x.rep u).1.1 - n * p.r := by
      dsimp only [G]
      rw [hk]
      rfl
    show ⌊_ / p.r⌋ = n
    rw [e, sub_sub_cancel, mul_div_cancel_right₀ _ hr.ne', Int.floor_intCast]

end IGBlueprint.Lib.N46_1
