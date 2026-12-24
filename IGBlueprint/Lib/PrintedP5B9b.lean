import IGBlueprint.Lib.PrintedP5A3Closed

/-!
# Theorem 1.7 of Imaginary Geometry IV: the outer boundary clause for a set which need not lie in the domain

The use of `offOuter_of_splitMean_closed`: the set of the two lines is a closure in the plane, so it may contain
boundary points of the domain. In the plane the clause is harmonicity of the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- The clause for the part of the set which lies in the domain gives the clause for the set. -/
theorem offOuter_of_inter {U : Window} {m : ℂ → ℝ} {K : Set ℂ} {M : Fld U}
    (h : offOuter U m (K ∩ points U) M) : offOuter U m K M := by
  have e : points U \ (K ∩ points U) = points U \ K := by rw [inter_comm, sdiff_self_inter]
  unfold offOuter at h ⊢
  rw [e] at h
  refine ⟨h.1, fun hUt g hg hc ⟨V, hVo, hKV, hgV⟩ => h.2 hUt g hg hc ⟨V, hVo, ?_, hgV⟩⟩
  exact (closure_mono inter_subset_left).trans hKV

/-- The use for the whole set of the two lines, which need not lie in the domain. -/
theorem offOuter_of_splitMean_whole {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hUt : U ≠ ⊤)
    (hm : Harmonic (points U) m) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {X : Type} [MeasurableSpace X] {S : Ω → X}
    {A : Ω → Window} (hM : SplitMean (Background.proper U m) P (readSigma P S) h A M) {K : Ω → Set ℂ}
    (hK : ∀ᵐ x ∂P, points (A x) = points U \ K x) :
    ∀ᵐ x ∂P, offOuter U m (K x) (M x) := by
  have h1 := offOuter_of_splitMean_closed hU hUt hm hh hM (K := fun x => K x ∩ points U)
    (hK.mono fun x hx => ⟨inter_subset_right, by rw [hx, inter_comm, sdiff_self_inter]⟩)
  exact h1.mono fun x hx => offOuter_of_inter hx

/-- In the plane the clause is harmonicity of the mean. -/
theorem offOuter_plane {m : ℂ → ℝ} {K : Set ℂ} {M : Fld (⊤ : Window)}
    (h : HarmonicDist M (points (⊤ : Window) \ K)) : offOuter ⊤ m K M :=
  ⟨h, fun h0 => absurd rfl h0⟩

end IGBlueprint.PrintedP5
