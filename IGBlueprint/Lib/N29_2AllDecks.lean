import IGBlueprint.Lib.N29_2Comparability

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- The unspecified-deck sandwiches and absence of shared projected pieces imply strict
comparability of every pair of log decks. -/
theorem strict_comparable_at_decks {p : Seed} {θ φ : ℝ} {γ δ : Ray} (i j : ℤ)
    (hline : ∀ k l : ℤ, IsLine (Passage.logLine ⊤ γ p θ k) ∧ IsLine (Passage.logLine ⊤ δ p φ l))
    (hshared : ¬ ((Passage.logLine ⊤ γ p θ 0).project 0).sharedAny ((Passage.logLine ⊤ δ p φ 0).project 0))
    (hbetween : ∃ k : ℤ, range (Passage.logLine ⊤ δ p φ j).pos ⊆
      closure (upSet (Passage.logLine ⊤ γ p θ k).pos) ∩
      closure (downSet (Passage.logLine ⊤ γ p θ (k+1)).pos)) :
    let f := (Passage.logLine ⊤ γ p θ i).pos
    let g := (Passage.logLine ⊤ δ p φ j).pos
    Lt f g ∨ Lt g f := by
  intro f g
  let A := fun k : ℤ => (Passage.logLine ⊤ γ p θ (k+i)).pos
  have hA (k : ℤ) : ProperLine (A k) := properLine_of_isLine (hline (k+i) j).1
  have hG : ProperLine g := properLine_of_isLine (hline i j).2
  have htr (k : ℤ) (t : ℝ) : A k t = A 0 t + ((fullTurn * k : ℝ) : ℂ) * Complex.I := by
    change deck (k+i) (Ray.logPath ⊤ γ t) = deck (0+i) (Ray.logPath ⊤ γ t) + ((fullTurn * k : ℝ) : ℂ) * Complex.I
    simp only [deck, Int.cast_add, Complex.ofReal_mul, Complex.ofReal_intCast, zero_add]
    ring
  have hbet : ∃ k, range g ⊆ closure (upSet (A k)) ∩ closure (downSet (A (k+1))) := by
    obtain ⟨k, hk⟩ := hbetween
    refine ⟨k-i, ?_⟩
    change range g ⊆ closure (upSet (Passage.logLine ⊤ γ p θ (k-i+i)).pos) ∩
      closure (downSet (Passage.logLine ⊤ γ p θ (k-i+1+i)).pos)
    rw [sub_add_cancel, show k-i+1+i = k+1 by omega]
    exact hk
  have hc := (comparable_of_between hA htr hG hbet).2
  have hneq : range f ≠ range g := by
    intro he
    have hs := sharedAny_of_equal_ranges (a := Passage.logLine ⊤ γ p θ i)
      (b := Passage.logLine ⊤ δ p φ j) (z := 0) (properLine_of_isLine (hline i j).1) hG
      (hline i j).1.1 (hline i j).2.1 he
    unfold Passage.sharedAny Passage.piece at hs hshared
    rw [project_logLine_pos ⊤ γ p θ i, project_logLine_pos ⊤ δ p φ j] at hs
    exact hshared hs
  have hcmp : Above f g ∨ Above g f := by simpa only [A, zero_add] using hc
  exact hcmp.imp (fun h => ⟨h, hneq⟩) (fun h => ⟨h, hneq.symm⟩)

end IGBlueprint.Lib.N29_2
