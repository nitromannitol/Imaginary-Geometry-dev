/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aEnds

/-!
# Two boundary flow lines which do not cross have far sides

A side of a line which the other line does not enter is called a far side. `lines_miss_sides`: lines
which do not cross have far sides. A component of the complement of both traces on a far side is a
component of the complement of one trace together with the initial piece of the other one. Every other
component is between the two lines.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper renaming H → uhp
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (IsPiecewiseConstantBoundaryData HasOrderedProperCompletions AgreeAsCurvesAfter)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open P8a

/-- A set which has no point in the upper half plane has an empty side. -/
theorem sides_of_real {A : Set ℂ} {u : ℝ} (hA : A ⊆ {(u : ℂ)}) : Sides A ∅ H := by
  have h0 : A ∩ QuantumZipper.H = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have h1 : (0 : ℝ) < z.im := hz.2
    rw [hA hz.1] at h1
    simp at h1
  refine ⟨isOpen_empty, isOpen_H, empty_disjoint _, ?_, by simp [h0], by simp [h0]⟩
  rw [empty_union]
  refine Subset.antisymm (fun z hz => ⟨hz, fun h => ?_⟩) sdiff_subset
  exact (h0.subset ⟨h, hz⟩ : z ∈ (∅ : Set ℂ))

/-- A set on the real line lies on no side. -/
theorem misses_of_real {A B L R : Set ℂ} {u : ℝ} (hA : A ⊆ {(u : ℂ)}) (hB : Sides B L R) :
    Misses B A := by
  refine ⟨L, R, hB, disjoint_left.2 fun z hz hzL => ?_⟩
  have h1 : z ∈ H \ B := hB.union ▸ Or.inl hzL
  have h2 : (0 : ℝ) < z.im := h1.1
  rw [hA hz] at h2
  simp at h2

/-- The trace of a line of zero lifetime is its starting point, and every trace has two sides. -/
theorem trace_cases {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x θ κ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ}
    (h : LineData η ζ x θ κ b J) :
    (¬ 0 < ζ → trace η ζ ⊆ {(x : ℂ)}) ∧ ∃ L R, Sides (trace η ζ) L R := by
  have hpt : ¬ 0 < ζ → trace η ζ ⊆ {(x : ℂ)} := by
    rintro h0 _ ⟨t, ht, rfl⟩
    have hζ0 : ζ = 0 := by simpa using h0
    have h' : (t : ℝ≥0∞) ≤ 0 := hζ0 ▸ ht
    have : t = 0 := by exact_mod_cast le_antisymm h' zero_le
    rw [this]
    exact InteractingSLE.Sec7.IsPathGood.zero h.path
  refine ⟨hpt, ?_⟩
  by_cases h0 : 0 < ζ
  · have hg := goodLine h h0
    obtain ⟨E, hE, hEη, hEr, -⟩ := hg.exists_proper
    exact ⟨_, _, sides_of_proper hg hE hEη fun s hs => (hEr s hs).choose_spec.2.1⟩
  · exact ⟨_, _, sides_of_real (hpt h0)⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Lines which do not cross** almost surely have far sides: each one misses a side of the other. -/
theorem lines_miss_sides (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hord : (x < y → φ ≤ θ) ∧ (y < x → θ ≤ φ)) :
    ∀ᵐ ω ∂P, Misses (trace (η ω) (ζ ω)) (trace (η' ω) (ζ' ω)) ∧
      Misses (trace (η' ω) (ζ' ω)) (trace (η ω) (ζ ω)) := by
  have hb' : IsPiecewiseConstantBoundaryData b.value b.changes := hb
  have hlt : ∀ᵐ ω ∂P, θ ≠ φ →
      (φ < θ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ' ω → (c : ℝ≥0∞) < ζ ω →
          HasOrderedProperCompletions (η' ω) a (η ω) c) ∧
        (θ < φ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ ω → (c : ℝ≥0∞) < ζ' ω →
          HasOrderedProperCompletions (η ω) a (η' ω) c) := by
    rcases lt_trichotomy θ φ with hθ | hθ | hθ
    · have hxy : y ≤ x := not_lt.1 fun h => (hord.1 h).not_gt hθ
      filter_upwards [(InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hk hk4 hb' hxy hθ hh
        hη hη').1] with ω hω _
      exact ⟨fun h => absurd h hθ.not_gt, fun _ => hω⟩
    · exact Eventually.of_forall fun _ h => absurd hθ h
    · have hxy : x ≤ y := not_lt.1 fun h => (hord.2 h).not_gt hθ
      filter_upwards [(InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hk hk4 hb' hxy hθ hh
        hη' hη).1] with ω hω _
      exact ⟨fun _ => hω, fun h => absurd h hθ.not_gt⟩
  have heq : ∀ᵐ ω ∂P, θ = φ →
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (t : ℝ≥0∞) ≤ ζ' ω → η ω s = η' ω t →
        AgreeAsCurvesAfter (η ω) (ζ ω) s (η' ω) (ζ' ω) t := by
    by_cases he : θ = φ
    swap
    · exact Eventually.of_forall fun _ h => absurd h he
    subst he
    rcases le_total y x with hxy | hxy
    · filter_upwards [InteractingSLE.AuditFix.mergesUponContact_holds hk hk4 b.value b.changes hb'
        hxy hh hη hη'] with ω hω _ using hω
    · filter_upwards [InteractingSLE.AuditFix.mergesUponContact_holds hk hk4 b.value b.changes hb'
        hxy hh hη' hη] with ω hω _ s t hs ht he
      exact agreeAsCurvesAfter_symm (hω t s ht hs he.symm)
  filter_upwards [ae_line P k x θ hk hk4 b hb h hh η ζ hη,
    ae_line P k y φ hk hk4 b hb h hh η' ζ' hη', hlt, heq] with ω hL hL' hO hE
  obtain ⟨hpt, L, R, hS⟩ := trace_cases hL
  obtain ⟨hpt', L', R', hS'⟩ := trace_cases hL'
  by_cases hζ : 0 < ζ ω
  swap
  · exact ⟨⟨∅, H, sides_of_real (hpt hζ), disjoint_empty _⟩, misses_of_real (hpt hζ) hS'⟩
  by_cases hζ' : 0 < ζ' ω
  swap
  · exact ⟨misses_of_real (hpt' hζ') hS, ⟨∅, H, sides_of_real (hpt' hζ'), disjoint_empty _⟩⟩
  rcases lt_trichotomy θ φ with hθ | hθ | hθ
  · have hxy : y ≤ x := not_lt.1 fun h => (hord.1 h).not_gt hθ
    exact (misses_both_of_lt hk hk4 hb' hL' hL hζ' hζ hxy hθ ((hO hθ.ne).2 hθ)).symm
  · have hm := hE hθ
    subst hθ
    refine ⟨misses_of_equal hk hk4 hb' hL hL' hζ hζ' fun s t hs ht he => ?_,
      misses_of_equal hk hk4 hb' hL' hL hζ' hζ fun s t hs ht he => hm s t hs ht he⟩
    exact agreeAsCurvesAfter_symm (hm t s ht hs he.symm)
  · have hxy : x ≤ y := not_lt.1 fun h => (hord.2 h).not_gt hθ
    exact misses_both_of_lt hk hk4 hb' hL hL' hζ hζ' hxy hθ ((hO hθ.ne').1 hθ)

end IGBlueprint.PrintedIV
