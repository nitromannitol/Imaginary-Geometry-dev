import IGBlueprint.S28Graph
import IGBlueprint.Lib.N34_4Orient

/-! 34.4 `walk_cells`, steps 1 and 2: the mergers of the branches (`ae_mergers`), and the lifted
arm of a label from its lift in a gap, with its tail on a line of the base ray (`arm`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

/-- **Step 1.** The branches of any two distinct labels merge. -/
theorem ae_mergers {Ω : Type} [MeasurableSpace Ω] (k θ : ℝ) (P : Measure Ω) (zz : SeedList)
    (h : Ω → PlaneField) (γ : Ω → Tree) (h28_4 : type_of% @IGBlueprint.n28_4)
    (hs : planeSamples k θ P zz h γ) :
    ∀ᵐ x ∂P, ∀ i j, zz i ≠ zz j →
      IsLeast ((branches zz (γ x) i).tailPairs (branches zz (γ x) j))
        ((branches zz (γ x) i).merger (branches zz (γ x) j)) := by
  have h2 := (h28_4 k θ (.plane (period k)) P zz h γ hs).2 rfl
  filter_upwards [h2.1] with x hx i j hij
  obtain ⟨-, -, -, -, -, hm, -⟩ := hx i j hij
  exact hm

/-- `exp` is injective on the gap between two consecutive turns of a line. -/
lemma gap_unique {a a1 : Passage} (hD : DeckPair a a1) (α : ℤ) {x y : ℂ}
    (hx : x ∈ upSet (deckLine a α) ∩ downSet (deckLine a (α + 1)))
    (hy : y ∈ upSet (deckLine a α) ∩ downSet (deckLine a (α + 1)))
    (he : Complex.exp x = Complex.exp y) : x = y := by
  have key : ∀ x y : ℂ, y ∈ upSet (deckLine a α) → x ∈ downSet (deckLine a (α + 1)) →
      ∀ n : ℤ, x = y + n * (2 * π * I) → n ≤ 0 := by
    intro x y hy hx n hn
    by_contra h
    have h1 : x ∈ upSet (deckLine a (α + n)) := by
      rw [mem_up_deckLine]
      have e : x - ((2 * π * (α + n : ℤ) : ℝ) : ℂ) * I = y - ((2 * π * α : ℝ) : ℂ) * I := by
        rw [hn]; push_cast; ring
      rw [e, ← mem_up_deckLine]
      exact hy
    have h2 := (above_deck_le hD (show α + 1 ≤ α + n by omega)).1 h1
    exact Set.disjoint_left.1 (disjoint_up_down (proper_deckLine hD.line (α + 1))) h2 hx
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 := key x y hy.1 hx.2 n hn
  have h2 := key y x hx.1 hy.2 (-n) (by rw [hn]; push_cast; ring)
  have h0 : n = 0 := by omega
  simpa [h0] using hn

/-- **Step 2.** An arm which attaches to the base ray, lifted from `u` in the gap `α`, has its tail
on the turn `α + i` of the base line `a`. -/
theorem arm (c : Curve) (w : ℂ) (p : Seed) (θ : ℝ) (γ : Ray) (i : Fin 2)
    (h : c.attaches w (sheets p θ γ) i) {a a1 : Passage} (hD : DeckPair a a1) (g α : ℤ)
    (ha : ∀ m, (sheets p θ γ m).pos = deckLine a (m - g)) {u : ℂ}
    (hu : u ∈ upSet (deckLine a α) ∩ downSet (deckLine a (α + 1)))
    (hexp : c.run 0 = pt (Complex.exp u + w)) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Ico 0 1) ∧ l 0 = u ∧
      (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s) + w) = c.run s) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
        StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧
        ∀ v ∈ Ico s 1, l v = deckLine a (α + (i.val : ℕ)) (τ v) := by
  obtain ⟨l, hl, h0, hs, s, hs1, t, τ, hτ, hb, he⟩ := attaches_shift c w p θ γ i (α + g) h
  have e1 : (sheets p θ γ (α + g)).pos = deckLine a α := by rw [ha]; congr 1; ring
  have e2 : (sheets p θ γ (α + g + 1)).pos = deckLine a (α + 1) := by rw [ha]; congr 1; ring
  change l 0 ∈ upSet (sheets p θ γ (α + g)).pos ∩ downSet (sheets p θ γ (α + g + 1)).pos at h0
  rw [e1, e2] at h0
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  refine ⟨l, hl, ?_, fun s hs' => (hs s hs').1, s, hs1, t, τ, hτ, hb, fun v hv => ?_⟩
  · have h1 : pt (Complex.exp (l 0) + w) = pt (Complex.exp u + w) := (hs 0 h00).1.trans hexp
    exact gap_unique hD α h0 hu (add_right_cancel (OnePoint.coe_injective h1))
  · rw [he v hv, ha]
    congr 2
    ring

end IGBlueprint.Lib.N34_4
