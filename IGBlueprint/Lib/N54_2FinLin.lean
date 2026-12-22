import IGBlueprint.Lib.N54_2FinDefs
import IGBlueprint.Lib.N29_9FinDet

/-!
# Node 54.2: contacts of ordered lines

`contact_real`: contacts of ordered lines are in the same order on both lines. `middle_real`: a contact of the outer lines
is a point of the middle line. `exists_isolated`: if two lines without a common arc meet, then there is a contact which is
the first one after some time. `lens_side`: the lifted map of a lens and the translates of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo

variable {f g k : ℝ → ℂ}

theorem deck_two (i j : ℤ) (z : ℂ) : deck i (deck j z) = deck (j + i) z := by
  unfold deck; push_cast; ring

theorem deck_inj {i : ℤ} {z w : ℂ} (h : deck i z = deck i w) : z = w := add_right_cancel h

/-- Contacts are in the same order on both lines. -/
theorem contact_real (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s s' t t' : ℝ} (h1 : f s = g s')
    (h2 : f t = g t') : s < t ↔ s' < t' := by
  have key : ∀ {u v : ℝ}, f u = g v → lineArc f (il u) = lineArc g (il v) := fun {u v} h => by
    rw [lineArc_mid (il_mem u), lineArc_mid (il_mem v), lt_il, lt_il, h]
  have := contact_lt_iff hf hg hfg (Ioo_subset_Icc_self (il_mem s)) (Ioo_subset_Icc_self (il_mem s'))
    (Ioo_subset_Icc_self (il_mem t)) (Ioo_subset_Icc_self (il_mem t')) (key h1) (key h2)
  rwa [il_mono.lt_iff_lt, il_mono.lt_iff_lt] at this

theorem contact_real_le (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s s' t t' : ℝ} (h1 : f s = g s')
    (h2 : f t = g t') : s ≤ t ↔ s' ≤ t' := by
  rw [← not_lt, ← not_lt, contact_real hf hg hfg h2 h1]

/-- A contact of the outer lines is a point of the middle line. -/
theorem middle_real (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g) (h1 : Below f k) (h2 : Below k g) {s t : ℝ}
    (h : f s = g t) : ∃ u, k u = f s :=
  mem_range_of_notMem hk (h1.down hf s) (by rw [h]; exact h2.up hg t)

theorem range_closed (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hc, -⟩ := hf.sides'
  have : range f = (upSet f ∪ downSet f)ᶜ := by rw [hc, compl_compl]
  rw [this]; exact (hU.union hD).isClosed_compl

/-- **A contact which is the first one after some time.** -/
theorem exists_isolated (hf : ProperLine f) (hg : ProperLine g) (hn : ∀ s t, s < t → ¬ f '' Icc s t ⊆ range g)
    (hm : Meet f g) : ∃ q x₁ x₂, q < x₁ ∧ f x₁ = g x₂ ∧ ∀ s ∈ Ico q x₁, f s ∉ range g := by
  obtain ⟨s₀, t₀, h0⟩ := hm
  obtain ⟨_, ⟨q, hq, rfl⟩, hqn⟩ := not_subset.1 (hn (s₀ - 1) s₀ (by linarith))
  set K : Set ℝ := Icc q s₀ ∩ f ⁻¹' range g with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right ((range_closed hg).preimage hf.cont)
  obtain ⟨x₁, hx, hmin⟩ := hKc.exists_isLeast ⟨s₀, ⟨hq.2, le_rfl⟩, t₀, h0.symm⟩
  obtain ⟨x₂, h2⟩ := hx.2
  refine ⟨q, x₁, x₂, lt_of_le_of_ne hx.1.1 fun h => hqn (h ▸ hx.2), h2.symm, fun s hs hsg => ?_⟩
  exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hx.1.2⟩, hsg⟩) (not_le.2 hs.2)

/-- The inside of a lens is not on a translate of the ray. -/
theorem lens_side {p : Seed} {θ : ℝ} {a : PlaneRay} (ha : Fine a) {l : Lens}
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) {z : ℂ} (hz : z ∈ H) :
    l.liftMap z ∈ upSet a.tipLog ∧ l.liftMap z ∈ downSet (deck 1 ∘ a.tipLog) := by
  obtain ⟨x, hx, hU⟩ := hl.2.1
  have h2 := (lift_open hl.1 hz).1
  rw [hU] at h2
  have h3 := connectedComponentIn_subset _ _ h2
  rw [gap_sheets ha p θ] at h3
  exact h3

theorem up_deck (hf : ProperLine f) (m : ℤ) {z : ℂ} (hz : z ∈ upSet f) : deck m z ∈ upSet (deck m ∘ f) := by
  have h := (side_deck hf 0 m z).1
  rw [zero_add, deck_zero_fun] at h
  exact h.2 hz

theorem down_deck (hf : ProperLine f) (m : ℤ) {z : ℂ} (hz : z ∈ downSet f) : deck m z ∈ downSet (deck m ∘ f) := by
  have h := (side_deck hf 0 m z).2
  rw [zero_add, deck_zero_fun] at h
  exact h.2 hz

end IGBlueprint.Lib.N54_2Fin
