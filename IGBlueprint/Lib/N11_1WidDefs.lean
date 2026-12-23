import IGBlueprint.Lib.N11_1RepDefs

/-!
 # Node 11.1 for wider gates: the definitions

`Gate.clear` of `IGBlueprint.Rectangles` asks that the gate is holomorphic on `|re| < 4`, `0 < im < 1`, so every
gate has the shape `8 : 1`. In `Gate.clear'` the gate is holomorphic after the change `stretch a` of the
longitudinal unit, with `min δ 1 ≤ a ≤ 1`: it has the shape `8 a : 1`. The case `a = 1` is `Gate.clear`.
`Partition.valid'` and `Comparison.valid'` are `Partition.valid` and `Comparison.valid` with this one change. 
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_1Wid

open IGBlueprint

def Gate.clear' (g : Gate) (d : ChordData) (δ : ℝ) :=
  ContinuousOn g withRails ∧ InjOn g withRails ∧ MapsTo g rect half ∧
  (∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    g z = realPt x ∧ x ∉ d.w.marks) ∧
  ∃ a ∈ Icc (min δ 1) 1, 0 < a ∧
    DifferentiableOn ℂ (value ∘ g ∘ stretch a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    let F := value ∘ d.f ∘ g ∘ stretch a
    δ ≤ ‖deriv F rCenter‖ / ‖F rCenter‖

variable {n : ℕ}

def Partition.valid' (P : Partition n) (N : ℕ) (B δ : ℝ) : Prop :=
  P.d.good ∧ P.d.bounded N B ∧
  (∀ i, Gate.clear' (P.gate i) P.d δ) ∧
  (∀ i j, i ≠ j → Disjoint (P.gate i '' withRails) (P.gate j '' withRails)) ∧
  StripChart P.core P.common (pt 0) (P.core pole) ∧ IsComp (half \ P.wall) P.common ∧
  (∀ i, ∀ z ∈ rect, P.gate i z ∈ P.common ↔ z.re < 0)

def Comparison.valid' (C : Comparison n) (N : ℕ) (B δ : ℝ) :=
  C.S.Valid ∧ MeasurableSet C.keep ∧ C.sameCore ∧
  (∀ t, Partition.valid' (C.A t) N B δ) ∧
  (∀ i, EqOn (C.before.place i) (C.alt.place i) withRails) ∧
  (∀ i, ∀ z ∈ withRails \ rect,
    C.before.d.sameReading C.alt.d (C.before.gate i z) (C.alt.gate i z))

/-- The statement of node 11.1 for the wider gates. It is the statement which is proved for `Gate.clear` in
`N11_1Rep.n11_1_rep` (with the bank means and the bank matches), with `Comparison.valid'` for `Comparison.valid`. -/
def Wide (k δ B : ℝ) (n N : ℕ) : Prop :=
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, Comparison.valid' C N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      N11_1Rep.bankMeans C k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, Comparison.valid' C N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, Comparison.valid' E N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, N11_1Rep.bankMatch k (C.before.nearby R) (C.A t) (E.A t) c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε

/-! ### The present clause is the case `a = 1` -/

theorem stretch_one : stretch 1 = id := by
  funext z; exact Complex.ext (div_one z.re) rfl

/-- The case `a = 1`. -/
theorem clear_of {g : Gate} {d : ChordData} {δ : ℝ} (h1 : ContinuousOn g withRails) (h2 : InjOn g withRails)
    (h3 : MapsTo g rect half) (h4 : DifferentiableOn ℂ (value ∘ g) rect)
    (h5 : ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray, g z = realPt x ∧ x ∉ d.w.marks)
    (h6 : δ ≤ ‖deriv (value ∘ d.f ∘ g) rCenter‖ / ‖(value ∘ d.f ∘ g) rCenter‖) : Gate.clear g d δ := by
  refine ⟨h1, h2, h3, h5, 1, ⟨min_le_right _ _, le_rfl⟩, one_pos, ?_, ?_⟩
  · rw [stretch_one, Function.comp_id, mul_one]; exact h4
  · rw [stretch_one, Function.comp_id]; exact h6

theorem Gate.clear.wide {g : Gate} {d : ChordData} {δ : ℝ} (h : Gate.clear g d δ) : Gate.clear' g d δ := h

theorem Partition.valid.wide {P : Partition n} {N : ℕ} {B δ : ℝ} (h : P.valid N B δ) :
    Partition.valid' P N B δ :=
  ⟨h.1, h.2.1, fun i => Gate.clear.wide (h.2.2.1 i), h.2.2.2⟩

theorem Comparison.valid.wide {C : Comparison n} {N : ℕ} {B δ : ℝ} (h : C.valid N B δ) :
    Comparison.valid' C N B δ :=
  ⟨h.1, h.2.1, h.2.2.1, fun t => Partition.valid.wide (h.2.2.2.1 t), h.2.2.2.2⟩

end IGBlueprint.Lib.N11_1Wid
