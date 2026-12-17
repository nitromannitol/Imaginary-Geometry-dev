import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_2D

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- The proper-line, no-shared-projection and unspecified-deck betweenness conclusions of
29.1 imply the strict comparisons with the zero and one decks needed for the fixed-pair
order argument. -/
theorem strict_comparisons_of_between {p : Seed} {θ φ : ℝ} {γ δ : Ray}
    (hline : ∀ i j : ℤ, IsLine (Passage.logLine ⊤ γ p θ i) ∧ IsLine (Passage.logLine ⊤ δ p φ j))
    (hshared : ¬ ((Passage.logLine ⊤ γ p θ 0).project 0).sharedAny ((Passage.logLine ⊤ δ p φ 0).project 0))
    (hbetween : ∃ i : ℤ, range (Passage.logLine ⊤ δ p φ 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ γ p θ i).pos) ∩
      closure (downSet (Passage.logLine ⊤ γ p θ (i+1)).pos)) :
    let f := fun i : ℤ => (Passage.logLine ⊤ γ p θ i).pos
    let g := (Passage.logLine ⊤ δ p φ 0).pos
    (Lt (f 0) g ∨ Lt g (f 0)) ∧ (Lt g (f 1) ∨ Lt (f 1) g) := by
  intro f g
  let F := fun i : ℤ => Passage.logLine ⊤ γ p θ i
  let G := Passage.logLine ⊤ δ p φ 0
  have hF (i : ℤ) : ProperLine (f i) := by
    have h := (hline i 0).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hG : ProperLine g := by
    have h := (hline 0 0).2
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have htr (i : ℤ) (t : ℝ) : f i t = f 0 t + ((fullTurn * i : ℝ) : ℂ) * Complex.I := by
    change deck i (Ray.logPath ⊤ γ t) = deck 0 (Ray.logPath ⊤ γ t) + ((fullTurn * i : ℝ) : ℂ) * Complex.I
    simp [deck, Complex.ofReal_mul]
  have hb : ∃ i, range g ⊆ closure (upSet (f i)) ∩ closure (downSet (f (i + 1))) := hbetween
  have hcmp := (comparable_of_between hF htr hG hb).2
  have hneq (i : ℤ) : range (f i) ≠ range g := by
    intro he
    have hs := sharedAny_of_equal_ranges (a := F i) (b := G) (z := 0) (hF i) hG
      (hline i 0).1.1 (hline i 0).2.1 he
    unfold Passage.sharedAny Passage.piece at hs hshared
    dsimp only [F, G] at hs
    rw [project_logLine_pos ⊤ γ p θ i] at hs
    exact hshared hs
  let D := fun i : ℤ => f (i+1)
  have hD (i : ℤ) : ProperLine (D i) := hF (i+1)
  have hDtr (i : ℤ) (t : ℝ) : D i t = D 0 t + ((fullTurn * i : ℝ) : ℂ) * Complex.I := by
    change f (i+1) t = f (0+1) t + _
    rw [htr (i+1), htr (0+1)]
    push_cast
    ring
  have hbD : ∃ i, range g ⊆ closure (upSet (D i)) ∩ closure (downSet (D (i + 1))) := by
    obtain ⟨i, hi⟩ := hb
    refine ⟨i-1, ?_⟩
    simpa only [D, sub_add_cancel] using hi
  have hcmpD := (comparable_of_between hD hDtr hG hbD).2
  have hcmp1 : Above (f 1) g ∨ Above g (f 1) := by simpa only [D, zero_add] using hcmpD
  rcases hcmp with h | h <;> rcases hcmp1 with h' | h'
  · exact ⟨Or.inl ⟨h, hneq 0⟩, Or.inr ⟨h', hneq 1⟩⟩
  · exact ⟨Or.inl ⟨h, hneq 0⟩, Or.inl ⟨h', (hneq 1).symm⟩⟩
  · exact ⟨Or.inr ⟨h, (hneq 0).symm⟩, Or.inr ⟨h', hneq 1⟩⟩
  · exact ⟨Or.inr ⟨h, (hneq 0).symm⟩, Or.inl ⟨h', (hneq 1).symm⟩⟩

end IGBlueprint.Lib.N29_2
