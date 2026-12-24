import IGBlueprint.S81EndsData

/-!
# Node 77.0: the named statements of the root of `Constant`

From `77.0/ConstantRoot.lean` of the other group, with its text, names and name space. `T81_2`, `T77_5` are the texts of the nodes 81.2 and 77.5, `T81_3` is the
last clause of 81.3. This file imports no module which states a node of 77 to 81.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QConst

abbrev Obs := Curve × Curve × ℤ

/-! ### Node texts, word for word -/

def T81_2 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (_ : fixedEnds p j P),
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))

/-- The last clause of 81.3. -/
def T81_3 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ),
    let R := twoCanonicalEnds p j
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c

def T77_5 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (P : Measure DirectedPair)
    (_ : OrderedResampling p P) (F : DirectedPair → ℝ) (_ : commonVariable P F),
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F

/-- `Constant` of Lib/N77_0Root.lean. -/
def Constant : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
  fixedEnds p j P → ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c

/-! ### Named pieces -/

/-- The observation at the integer level `m`. -/
abbrev level (O : ℝ → ℝ → Curve → Obs) (m : ℕ) (A : Curve) : Obs := O (-(m : ℝ)) (-(m : ℝ)) A

/-- The observation carries the two stubs of `retainedPair`. -/
def Stubs (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ s t A, (O s t A).1 = orderedPrefix A s ∧ (O s t A).2.1 = orderedPrefix (invertedReverse A) t

/-- `O` gives `retainedPair` where both tips are single, and the observation at an early level
determines it at every earlier level by a measurable map `Φ`, which serves the canonical rays too. -/
def Nest (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs)
    (Φ : ℕ → ℝ → ℝ → Obs → Obs) (T : ℝ → ℝ → Obs → Obs) : Prop :=
  (∀ m s t, Measurable (Φ m s t)) ∧ (∀ s t, Measurable (T s t)) ∧
  (∀ P, fixedEnds p j P → ∀ᵐ x ∂P,
    (∀ s t : ℚ, singleEnds x.1 s t → retainedPair x.1 s t = T s t (O s t x.1)) ∧
    ∀ (m : ℕ) (s t : ℚ), (s : ℝ) ≤ -(m : ℝ) → (t : ℝ) ≤ -(m : ℝ) →
      O s t x.1 = Φ m s t (level O m x.1)) ∧
  ∀ᵐ x ∂twoCanonicalEnds p j, ∀ m m' : ℕ, m ≤ m' →
    stubWithInteger p m' x = Φ m (-(m' : ℝ)) (-(m' : ℝ)) (stubWithInteger p m x)

/-- The selection step of cor:commontail: rational levels read off the observation at one FIXED
level `m` at which, for all large `n`, both tips are singly visited. -/
def Selection (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ P, fixedEnds p j P → ∀ m : ℕ,
    ∃ σ τ : ℕ → Obs → ℚ, (∀ n, Measurable (σ n)) ∧ (∀ n, Measurable (τ n)) ∧
      (∀ n o, (σ n o : ℝ) ≤ -(n : ℝ) ∧ (τ n o : ℝ) ≤ -(n : ℝ)) ∧
      ∀ᵐ x ∂P, ∀ᶠ n in atTop,
        singleEnds x.1 (σ n (level O m x.1)) (τ n (level O m x.1))

/-- Measurability of the observations. Without the first clause 81.2 says nothing
(`Measure.map` of a map that is not a.e. measurable is zero). -/
def Measurability (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ m : ℕ,
    (∀ P, fixedEnds p j P → AEMeasurable (fun x => tailStubObservation m x.1) P ∧
      AEMeasurable (fun x => level O m x.1) P) ∧
    (∀ β : ℝ, AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
      (wpLaw p.q p.ρ (-β/Real.sqrt p.q))) ∧
    AEMeasurable (stubWithInteger p m) (twoCanonicalEnds p j)

def Pieces : Prop := ∀ (p : PairParameters), p.good → ∀ j : ℝ × ℝ,
  ∃ O Φ T, Stubs O ∧ Nest p j O Φ T ∧ Selection p j O ∧ Measurability p j O

end IGBlueprint.QConst
