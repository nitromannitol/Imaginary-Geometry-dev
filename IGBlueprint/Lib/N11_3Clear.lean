import IGBlueprint.Rectangles

/-!
# A gate clause with a free length of the conformal rectangle

The frozen `Gate.clear` reads a gate as a conformal rectangle of the fixed shape
of `rect`. `clearStretched` lets the rectangle be `(-4a, 4a) × (0, 1)` with
`a ∈ [min δ 1, 1]`, read in the same frame `withRails`. This is the correction
proposed for node 11.3; it is under its own name, nothing uses it yet, and the
frozen clause is unchanged. `clearStretched_of_clear`: every gate in the frozen
sense is one in the new sense.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N11_3

/-- From the rectangle of half length `4 * a` to the fixed frame. -/
def stretchRe (a : ℝ) (z : ℂ) : ℂ := ⟨z.re / a, z.im⟩

/-- `Gate.clear` with a conformal rectangle of free length. -/
def clearStretched (g : Gate) (d : ChordData) (δ : ℝ) :=
  ContinuousOn g withRails ∧ InjOn g withRails ∧ MapsTo g rect half ∧
  (∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    g z = realPt x ∧ x ∉ d.w.marks) ∧
  ∃ a ∈ Icc (min δ 1) 1, 0 < a ∧
    DifferentiableOn ℂ (value ∘ g ∘ stretchRe a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    let F := value ∘ d.f ∘ g ∘ stretchRe a
    δ ≤ ‖deriv F rCenter‖ / ‖F rCenter‖

theorem stretchRe_one : stretchRe 1 = id := by
  funext z
  simp [stretchRe]

theorem clearStretched_of_clear {g : Gate} {d : ChordData} {δ : ℝ} (h : Gate.clear g d δ) :
    clearStretched g d δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h5, 1, ⟨min_le_right _ _, le_rfl⟩, one_pos, ?_, ?_⟩
  · have e : {z : ℂ | |z.re| < 4 * 1 ∧ z.im ∈ Ioo 0 1} = rect := by
      rw [mul_one]
      rfl
    rw [e, stretchRe_one]
    exact h4
  · rw [stretchRe_one]
    exact h6

end IGBlueprint.Lib.N11_3
