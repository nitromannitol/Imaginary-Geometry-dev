import IGBlueprint.Traversals

/-! Deck identities used by the fresh-visit comparison. Existing names and proofs are preserved from N29_1Fresh and N29_1Deck. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

theorem exp_deck (n : ℤ) (v : ℂ) : Complex.exp (deck n v) = Complex.exp v := by
  unfold deck fullTurn
  rw [Complex.exp_add]
  have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  rw [this, mul_one]

theorem logSecants_deck (I : Set ℝ) (v : ℝ → ℂ) (j : ℤ) :
    logSecants I (deck j ∘ v) = logSecants I v := by
  have hd : ∀ s t, (deck j ∘ v) t - (deck j ∘ v) s = v t - v s := by
    intro s t
    simp only [Function.comp, deck]
    ring
  unfold logSecants liftedSecants
  simp only [hd]

theorem expTurn_deck (j : ℤ) (u v : ℂ) :
    expTurn (deck j u) (deck j v) = expTurn u v + j * fullTurn := by
  have hsub : deck j v - deck j u = v - u := by simp only [deck]; ring
  have heq : deck j u = deck j v ↔ u = v := by
    constructor
    · intro h
      have := congrArg (fun w => w - fullTurn * j * Complex.I) h
      simpa [deck] using this
    · intro h
      rw [h]
  have him : (deck j u).im = u.im + j * fullTurn := by
    simp [deck]
    ring
  unfold expTurn
  rw [hsub, him]
  by_cases h : u = v
  · rw [if_pos (heq.2 h), if_pos h]
    ring
  · rw [if_neg (fun h' => h (heq.1 h')), if_neg h]
    ring

end IGBlueprint.Lib.N29_1

#print axioms IGBlueprint.Lib.N29_1.exp_deck
#print axioms IGBlueprint.Lib.N29_1.logSecants_deck
#print axioms IGBlueprint.Lib.N29_1.expTurn_deck
