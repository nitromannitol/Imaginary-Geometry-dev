import IGBlueprint.Lib.PrintedP4Full2

/-! IG IV Theorem 1.8, full form, version 3: the record, the traces and the hypotheses. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The record of the pieces. -/
abbrev Rec2 (N : ℕ) : Type :=
  Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))

def rec2 (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (z : Fin q → ℂ)
    (γ : Fin q → Ω → Ray) (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q)
    (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal) (ω : Ω) : Rec2 N := fun j =>
  Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
    (fun i => .inr (ρ j ω, if ρ j ω = ⊤ then rayWhole (z i) (γ i) k (θ i) ω
      else if ρ j ω = ⊥ then 0
      else rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω)) (ξ j)

def seen2 (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (j : Fin N) (ω : Ω) : Set ℂ :=
  Sum.elim (fun i => lineSeen (η i) (σ j) ω)
    (fun i => if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
      else if ρ j ω = ⊥ then ∅
      else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ j ω).toReal) ω) (ξ j)

def rest2 (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (ω : Ω) : Set ℂ :=
  H \ ⋃ j, seen2 η z γ k θ ξ σ ρ j ω

def others2 (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (j : Fin N) (ω : Ω) : Set ℂ :=
  ⋃ (l) (_ : ξ l ≠ ξ j), seen2 η z γ k θ ξ σ ρ l ω

/-- The hypotheses of version 3, narrow gaps. -/
structure Full2Hyp (P : Measure Ω) (k : ℝ) (b : Steps) (h : Ω → HField) (x φ : Fin p → ℝ)
    (z : Fin q → ℂ) (θ : Fin q → ℝ) (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (γ : Fin q → Ω → Ray) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞)
    (ρ : Fin N → Ω → EReal) : Prop where
  hk : flowing k
  hb : b.valid
  hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes
  hlaw : HasLawOn P h b.law
  hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)
  hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)
  hind : IndependentOver P h (fun ω i => γ i ω)
  hnar : BoundaryNarrow x φ
  hm : ∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P
  hζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω
  hmono : ∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω
  hzero : ∀ j i, ξ j = .inr i → Known P (observed (fun ω (l : {l : Fin N // l < j}) =>
    rec2 η ζ z γ k θ ξ σ ρ ω l.1)) {ω | ρ j ω = ⊥}
  hsl : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P (observed (fun ω =>
    ((fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1),
      linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}
  hsr : ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P (observed (fun ω =>
    ((fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1),
      rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ (t : EReal)}

variable {k : ℝ} {b : Steps} {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
  {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
  {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}

end IGBlueprint.PrintedIV
