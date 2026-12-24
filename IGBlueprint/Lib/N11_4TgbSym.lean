import IGBlueprint.Lib.N11_4TgbLan

/-! # A lane is symmetric in the two chords (node 11.4)

`Lane.symm`; and `laneAgree_of_sub`: for `LaneAgree` one inclusion is enough. -/

set_option autoImplicit false
open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Tgb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

variable {a b : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {m n : Side → ℝ → Sph}

theorem Lane.symm (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) : Lane b a e₀ e₁ h₀ h₁ K₀ K₁ n m where
  ends := L.ends
  compact₀ := L.compact₀
  compact₁ := L.compact₁
  hang₀ := L.hang₀
  conn₁ := L.conn₁
  goal₁ := L.goal₁
  strands := L.strands'
  strands' := L.strands
  left := L.right
  right := L.left
  launch := L.launch.symm
  meet := by rw [inter_comm]; exact L.meet
  base t := (L.base t).symm
  top t := (L.top t).symm
  same t := (L.same t).symm
  order := by
    intro t u hu v hv u' hu' v' hv' zu zv eu ev huv
    rcases lt_trichotomy u' v' with h | h | h
    · exact h
    · subst h
      exact absurd (L.strands'.inj t hu hv (eu.trans ev.symm)) huv.ne
    · exact absurd (L.order t v' hv' u' hu' v hv u hu (ev ▸ zv) (eu ▸ zu) ev.symm eu.symm h) huv.le.not_gt

/-- One inclusion is enough. -/
theorem laneAgree_of_sub
    (H : ∀ (a b : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph),
      Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n → a.region ∩ (e₀.near h₀ ∪ e₁.near h₁) ⊆ b.region) : LaneAgree :=
  fun _ _ _ _ _ _ _ _ _ _ L =>
    Subset.antisymm (fun _ hp => ⟨H _ _ _ _ _ _ _ _ _ _ L hp, hp.2⟩) fun _ hp => ⟨H _ _ _ _ _ _ _ _ _ _ L.symm hp, hp.2⟩

end IGBlueprint.Lib.N11_4Tgb
