import IGBlueprint.Lib.N54_2FinLoc

/-!
# Node 54.2: the two lenses of a contact are different

`not_same`: if the point `τ` of the ray is the translate by `m ≥ 1` turns of the point `x`, then no cell between the ray
and its next sheet has `x` inside its right wall and the translate of `τ` inside its left wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo

variable {f : ℝ → ℂ}

/-- One step in the chain of contacts. -/
theorem next_contact (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {n : ℕ} {u x : ℝ} (h : f u = deck ((n : ℤ) + 1) (f x)) :
    ∃ v, f u = deck 1 (f v) ∧ f v = deck n (f x) := by
  have h2 : Below (deck 1 ∘ f) (deck ((n : ℤ) + 1) ∘ f) := below_deck hf hb (by omega)
  obtain ⟨v, hv⟩ := middle_real hf (N29_2.properLine_deck hf 1) (N29_2.properLine_deck hf _) hb h2 (t := x) h
  refine ⟨v, hv.symm, deck_inj (i := 1) ?_⟩
  rw [deck_two, ← h]; exact hv

theorem arc_eq {g : ℝ → ℂ} {u v : ℝ} (h : f u = g v) : lineArc f (il u) = lineArc g (il v) := by
  rw [lineArc_mid (il_mem u), lineArc_mid (il_mem v), lt_il, lt_il, h]

/-- **The two walls of one cell do not see the two points.** -/
theorem not_same (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {m : ℤ} (hm : 1 ≤ m) {τ x : ℝ} (h : f τ = deck m (f x))
    {s₀ s₁ t₀ t₁ : ℝ} (C : Cell f (deck 1 ∘ f) s₀ s₁ t₀ t₁) (hx : il x ∈ Ioo s₀ s₁) (hτ : il τ ∈ Ioo t₀ t₁) : False := by
  have hg := N29_2.properLine_deck hf 1
  have I := fun t => Ioo_subset_Icc_self (il_mem t)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  obtain ⟨v, hv, -⟩ := next_contact hf hb h
  have hoff : il τ ∉ Ioo s₀ s₁ := fun h1 => C.free _ h1 _ (I v) (arc_eq hv)
  rcases le_or_gt (il τ) s₀ with h1 | h1
  · have key : ∀ (n : ℕ) (u : ℝ), f u = deck n (f x) → il u ≤ s₀ → il x ≤ s₀ := by
      intro n
      induction n with
      | zero =>
        intro u hu hle
        have : f u = f x := by rw [hu]; simp [deck]
        rwa [← hf.inj this]
      | succ n ih =>
        intro u hu hle
        obtain ⟨w, hw, hw2⟩ := next_contact hf hb (n := n) (u := u) (x := x) (by rw [hu]; push_cast; rfl)
        refine ih w hw2 ?_
        have h3 := (contact_le_iff hf hg hb (I u) (I w) C.s0I C.t0I (arc_eq hw) C.opening).1 hle
        linarith [hτ.1]
    exact absurd (key (n + 1) τ (by rw [h]; push_cast; rfl) h1) (not_le.2 hx.1)
  · have h2 : s₁ ≤ il τ := by
      by_contra h3
      exact hoff ⟨h1, not_le.1 h3⟩
    have key : ∀ (n : ℕ) (u : ℝ), f u = deck n (f x) → s₁ ≤ il u → s₁ ≤ il x := by
      intro n
      induction n with
      | zero =>
        intro u hu hle
        have : f u = f x := by rw [hu]; simp [deck]
        rwa [← hf.inj this]
      | succ n ih =>
        intro u hu hle
        obtain ⟨w, hw, hw2⟩ := next_contact hf hb (n := n) (u := u) (x := x) (by rw [hu]; push_cast; rfl)
        refine ih w hw2 ?_
        have h3 := (contact_le_iff hf hg hb C.s1I C.t1I (I u) (I w) C.closing (arc_eq hw)).1 hle
        linarith [hτ.2]
    exact absurd (key (n + 1) τ (by rw [h]; push_cast; rfl) h2) (not_le.2 hx.2)

end IGBlueprint.Lib.N54_2Fin
