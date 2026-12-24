/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aSide
import IGBlueprint.Lib.PrintedP8aEndPoint
import IGBlueprint.Lib.PrintedP8aEndsMore

/-!
# Two crossing lines do not cross back

After the first common point each of two crossing boundary flow lines stays out of one of the two
sides of the other one. The crossing theorem of `InteractingSLE` says this in a chart of the domain
which remains after the two initial pieces; here it is carried over to the whole traces in the half
plane. The one fact which is not yet proved is that a line does not pass through the real end point
of the other one (`lines_miss_end_point`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open InteractingSLE InteractingSLE.Supp9B
open QuantumZipper renaming H → uhp

namespace IGBlueprint.PrintedIV

open P8a

variable {Ω : Type} [MeasurableSpace Ω]

/-- After the first common point each line stays out of a side of the other one. -/
theorem lines_far_after (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hxy : x < y) (hθφ : θ < φ) (hφθ : φ < θ + Real.pi) :
    ∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0,
      InteractingSLE.IsFirstContact (η' ω) (ζ' ω) (η ω) (ζ ω) t₀ s₀ →
        (∃ L R, Sides (trace (η ω) (ζ ω)) L R ∧ trace (η' ω) (ζ' ω) ∩ L ⊆ η' ω '' Iic t₀) ∧
          ∃ L R, Sides (trace (η' ω) (ζ' ω)) L R ∧ trace (η ω) (ζ ω) ∩ L ⊆ η ω '' Iic s₀ := by
  have hb' : InteractingSLE.IsPiecewiseConstantBoundaryData b.value b.changes := hb
  filter_upwards [ae_line P k x θ hk hk4 b hb h hh η ζ hη,
    ae_line P k y φ hk hk4 b hb h hh η' ζ' hη',
    InteractingSLE.AuditFix.crossesUponContact_holds hk hk4 b.value b.changes hb' hxy hθφ hφθ hh
      hη' hη,
    lines_miss_end_point P k x y θ φ hk hk4 b hb h hh η ζ hη η' ζ' hη' hxy hθφ hφθ]
    with ω hL hL' hcon hend
  intro s₀ t₀ hfc
  obtain ⟨hend₁, hend₂⟩ := hend s₀ t₀ hfc
  obtain ⟨ht₀, hs₀, he, hmin⟩ := hfc
  -- a line of zero lifetime is a point of the real line
  have hpoint : ∀ {A L R B : Set ℂ} {w : ℝ}, Sides A L R → B ⊆ {(w : ℂ)} → B ∩ L = ∅ := by
    intro A L R B w hS hB
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have hzH : z ∈ uhp \ A := hS.union ▸ Or.inl hz.2
    have h0 : (0 : ℝ) < z.im := hzH.1
    rw [hB hz.1] at h0
    simp at h0
  have hsides : ∀ {A : Set ℂ} {w : ℝ}, A ⊆ {(w : ℂ)} → Sides A ∅ uhp := by
    intro A w hA
    have hAH : ∀ z ∈ uhp, z ∉ A := by
      intro z hz hzA
      have h0 : (0 : ℝ) < z.im := hz
      rw [hA hzA] at h0
      simp at h0
    refine ⟨isOpen_empty, isOpen_lt continuous_const Complex.continuous_im, empty_disjoint _,
      ?_, fun z hz => absurd hz.1 (hAH z hz.2), fun z hz => absurd hz.1 (hAH z hz.2)⟩
    rw [empty_union]
    exact Subset.antisymm (fun z hz => ⟨hz, hAH z hz⟩) fun z hz => hz.1
  by_cases hζ : 0 < ζ ω
  swap
  · have hA := (trace_cases hL).1 hζ
    obtain ⟨L, R, hS⟩ := (trace_cases hL').2
    refine ⟨⟨∅, uhp, hsides hA, by simp⟩, L, R, hS, ?_⟩
    rw [hpoint hS hA]
    exact empty_subset _
  by_cases hζ' : 0 < ζ' ω
  swap
  · have hB := (trace_cases hL').1 hζ'
    obtain ⟨L, R, hS⟩ := (trace_cases hL).2
    refine ⟨⟨L, R, hS, ?_⟩, ∅, uhp, hsides hB, by simp⟩
    rw [hpoint hS hB]
    exact empty_subset _
  have hX := goodLine hL hζ
  have hY := goodLine hL' hζ'
  have hfirst : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (t : ℝ≥0∞) ≤ ζ' ω → η ω s = η' ω t →
      s₀ ≤ s ∧ t₀ ≤ t := fun s t hs ht e =>
    ⟨(hmin t s ht hs e.symm).2, (hmin t s ht hs e.symm).1⟩
  -- the crossing at the first contact, in the chart
  have hchart : (s₀ : ℝ≥0∞) < ζ ω → (t₀ : ℝ≥0∞) < ζ' ω →
      CrossesFromRightAt (η' ω) (ζ' ω) t₀ (η ω) (ζ ω) s₀ := by
    intro hs ht
    obtain ⟨t₁, s₁, ⟨ht₁, hs₁, he₁, hmin₁⟩, hcr⟩ := hcon t₀ s₀ ht₀ hs₀ he
    have h1 := hmin₁ t₀ s₀ ht₀ hs₀ he
    have h2 := hmin t₁ s₁ ht₁ hs₁ he₁
    obtain rfl : t₁ = t₀ := le_antisymm h1.1 h2.1
    obtain rfl : s₁ = s₀ := le_antisymm h1.2 h2.2
    exact hcr ht hs
  have hdom : IsClosed (InteractingSLE.Restart.prefixSet (η' ω) t₀ (η ω) s₀) :=
    ((hY.compact_Icc ht₀).union (hX.compact_Icc hs₀)).isClosed
  have hdom' : activeDomain (η' ω) t₀ (η ω) s₀
      = uhp \ InteractingSLE.fillH (η' ω '' Icc 0 t₀ ∪ η ω '' Icc 0 s₀) :=
    InteractingSLE.Restart.activeDomain_eq hdom
  -- the images of the two lines in the chart, which start at zero
  have hzero : ∀ {D : Set ℂ} {p : ℂ} {φ : ℂ → ℂ} {z : ℂ}, IsActiveChart D p φ → p ∈ closure D →
      Tendsto φ (𝓝[D] p) (𝓝 z) → z = 0 := by
    intro D p φ z hφ hp hz
    have : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    exact tendsto_nhds_unique hz hφ.2.2.1
  constructor
  · refine lines_one_side hX hY hs₀ ht₀ he.symm hfirst hend₁ fun hs ht => ?_
    obtain ⟨φc, hφ, γ₁, γ₂, h₁, h₂, hord⟩ := hchart hs ht
    rw [hdom', union_comm] at hφ h₁ h₂
    have h20 := h₂ 0 (by rwa [add_zero])
    rw [add_zero] at h20
    have hγ20 : γ₂ 0 = 0 := hzero hφ (he ▸ h20.1) (he ▸ h20.2)
    refine ⟨leftSide, Or.inl rfl, φc, he ▸ hφ, γ₂, γ₁, h₂, h₁, fun u v hu hv => ?_⟩
    obtain ⟨α', β', hα', hβ', hsub⟩ := hord v u hv hu
    have hα'0 : (α' 0).im = 0 := by rw [hα'.2.2.2.2 0 zero_le, hγ20, Complex.zero_im]
    have hP := isProperCurve_of_isProperCompletion hα'
    refine ⟨α', hα', fun w hw => ?_⟩
    rw [← hβ'.2.2.2.2 w hw]
    rcases hsub ⟨w, rfl⟩ with h | h
    · exact subset_closure h
    · exact seedRayClosure_subset_closure_leftSide hP hα'0 h
  · refine lines_one_side hY hX ht₀ hs₀ he (fun t s ht hs e => (hfirst s t hs ht e.symm).symm)
      hend₂ fun ht hs => ?_
    obtain ⟨φc, hφ, γ₁, γ₂, h₁, h₂, hord⟩ := hchart hs ht
    rw [hdom'] at hφ h₁ h₂
    have h10 := h₁ 0 (by rwa [add_zero])
    rw [add_zero] at h10
    have hγ10 : γ₁ 0 = 0 := hzero hφ h10.1 h10.2
    have h20 := h₂ 0 (by rwa [add_zero])
    rw [add_zero] at h20
    have hγ20 : γ₂ 0 = 0 := hzero hφ (he ▸ h20.1) (he ▸ h20.2)
    refine ⟨rightSide, Or.inr rfl, φc, hφ, γ₁, γ₂, h₁, h₂, fun u v hu hv => ?_⟩
    obtain ⟨α', β', hα', hβ', hsub⟩ := hord u v hu hv
    have hα'0 : (α' 0).im = 0 := by rw [hα'.2.2.2.2 0 zero_le, hγ20, Complex.zero_im]
    have hβ'0 : (β' 0).im = 0 := by rw [hβ'.2.2.2.2 0 zero_le, hγ10, Complex.zero_im]
    have hPα := isProperCurve_of_isProperCompletion hα'
    have hPβ := isProperCurve_of_isProperCompletion hβ'
    have hseed : (β' 0).re ≤ (α' 0).re := by
      rw [hβ'.2.2.2.2 0 zero_le, hα'.2.2.2.2 0 zero_le, hγ10, hγ20]
    have hdual := range_subset_closedRightSide hPα hPβ hα'0 hβ'0 hseed hsub
    refine ⟨β', hβ', fun w hw => ?_⟩
    rw [← hα'.2.2.2.2 w hw]
    rcases hdual ⟨w, rfl⟩ with h | h
    · exact subset_closure h
    · exact seedRayClosure_subset_closure_rightSide hPβ hβ'0 h

end IGBlueprint.PrintedIV
