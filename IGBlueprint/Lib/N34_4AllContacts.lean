import IGBlueprint.Lib.N34_4TwinIndex

/-! Node 34.4: from the rule of the fresh meetings to the rule of every meeting.

Each of two passages belongs to a family of passages with one offset, each with an open set of good
times, and every time of the passage is followed by a good time of some member. If the passages of
one family match at their good meetings, and the rule holds at the good meetings between the two
families, then the rule holds at every meeting of the two passages, with no correction of the
offsets. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- The two clauses of the contact rule at the times `s`, `t`. -/
def RuleClauses (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
    (¬ a.sameIn b s t → a.rule b k s t)

/-- A family of passages whose good times reach every time of the passage `i0`. -/
structure Helped {ι : Type} (k : ℝ) (i0 : ι) (b : ι → Passage) (F : ι → ℝ → Prop) : Prop where
  tame : ∀ i, Tame (b i)
  offset : ∀ i j, (b i).offset = (b j).offset
  isOpen : ∀ i s, F i s → ∀ᶠ r in 𝓝 s, F i r
  nonempty : ∃ s, F i0 s
  rule : ∀ i j s t, F i s → F j t → (b i).pos s = (b j).pos t → (b i).sameIn (b j) s t →
    (b i).matchedIn (b j) k s t
  germ : ∀ s, ∃ i u, F i u ∧ ∃ ε > (0 : ℝ), ∃ σ : ℝ → ℝ, σ s = u ∧
    ContinuousOn σ (Icc (s - ε) (s + ε)) ∧ StrictMonoOn σ (Icc (s - ε) (s + ε)) ∧
    ∀ r ∈ Icc (s - ε) (s + ε), (b i).pos (σ r) = (b i0).pos r

/-- **The rule of every meeting, from the rule of the good meetings.** -/
theorem all_contacts {ι κ : Type} {k : ℝ} (hk : chi k ≠ 0) {i0 : ι} {j0 : κ} {a : ι → Passage}
    {b : κ → Passage} {F : ι → ℝ → Prop} {G : κ → ℝ → Prop} (ha : Helped k i0 a F)
    (hb : Helped k j0 b G)
    (hab : ∀ i j s t, F i s → G j t → (a i).pos s = (b j).pos t → RuleClauses k (a i) (b j) s t)
    (s t : ℝ) (hst : (a i0).pos s = (b j0).pos t) : RuleClauses k (a i0) (b j0) s t := by
  obtain ⟨i, σ, hF, hA⟩ := untwisted hk i0 a ha.tame ha.offset F ha.isOpen ha.nonempty ha.rule
    ha.germ s
  obtain ⟨j, τ, hG, hB⟩ := untwisted hk j0 b hb.tame hb.offset G hb.isOpen hb.nonempty hb.rule
    hb.germ t
  have hpos : (a i).pos (σ s) = (b j).pos (τ t) := by
    rw [← hA.pos.self_of_nhds, ← hB.pos.self_of_nhds]
    exact hst
  obtain ⟨m1, m2⟩ := hab i j _ _ hF hG hpos
  exact meet_twin (ha.tame i0) (hb.tame j0) (ha.tame i) (hb.tame j) hA hB
    (by rw [hb.offset j0 j, ha.offset i0 i]; simp) m1 m2

end IGBlueprint.Lib.N34_4
