import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N42_1FinCov
import IGBlueprint.Lib.N21_2FinPull

/-!
# Pulling back through a chart onto a piece of an open set never increases the Green function

Let `f` map the half plane conformally onto a set `C` which is closed and open in `Ω' ⊆ H`. Then the pullback of a
field through `f`, tested against `φ`, is the field tested against a test whose Green function in any open `V ⊆ Ω'`
is at most that of `φ` in the half plane.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Function
open scoped ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_1Field LQGMetric
  InteractingSLE.GFF QuantumZipper
open InteractingSLE (upperHalfPlaneOpens)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

namespace IGBlueprint.PrintedIV

/-- A measure which does not see `D` has no dual norm on `D`. -/
theorem dualNormSq_eq_zero {D : Set ℂ} {μ : Measure ℂ} (h : μ D = 0) : dualNormSq D (zeroSpace D) μ = 0 := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) zero_le
  have h0 : ∫ x, f x ∂μ = 0 := by
    refine integral_eq_zero_of_ae (measure_mono_null (fun x hx => ?_) h)
    exact hf.1.2.2 (subset_tsupport f hx)
  simp [h0]

/-- A test which vanishes on `D` has no variance on `D`. -/
theorem gc_eq_zero {D : Set ℂ} (hD : IsOpen D) {ψ : HTest} (h : ∀ z ∈ D, ψ z = 0) : gc D ψ ψ = 0 := by
  have hp : testMeasPos ψ D = 0 := by
    rw [testMeasPos, withDensity_apply _ hD.measurableSet]
    exact (setLIntegral_congr_fun hD.measurableSet fun z hz => by simp [h z hz]).trans lintegral_zero
  have hn : testMeasNeg ψ D = 0 := by
    rw [testMeasNeg, withDensity_apply _ hD.measurableSet]
    exact (setLIntegral_congr_fun hD.measurableSet fun z hz => by simp [h z hz]).trans lintegral_zero
  have h2 : ∀ {μ ν : Measure ℂ}, μ D = 0 → ν D = 0 → dualCov D (zeroSpace D) μ ν = 0 := fun hμ hν => by
    unfold dualCov
    rw [dualNormSq_eq_zero hμ, dualNormSq_eq_zero hν,
      dualNormSq_eq_zero (by rw [Measure.add_apply, hμ, hν, add_zero])]
    simp
  show zeroGFFTestCov D ψ ψ = 0
  unfold zeroGFFTestCov
  rw [h2 hp hp, h2 hp hn, h2 hn hp, h2 hn hn]
  ring

/-- **The pulled back test.** -/
theorem exists_pull_test {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H IGBlueprint.H) {Ω' V : Set ℂ} (hΩ : IsOpen Ω') (hΩH : Ω' ⊆ IGBlueprint.H)
    (hC : f '' IGBlueprint.H ⊆ Ω') (hcl : closure (f '' IGBlueprint.H) ∩ Ω' ⊆ f '' IGBlueprint.H)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω') (φ : HTest) :
    ∃ ψ : HTest, (∀ g : HField, pullAdd hWin f (fun _ => 0) g φ = g ψ) ∧
      gc V ψ ψ ≤ greenCov (points hWin) φ φ := by
  have hd' : DifferentiableOn ℂ f (hWin : Opens ℂ) := hd
  have hi' : InjOn f (hWin : Opens ℂ) := hi
  have hm' : MapsTo f (hWin : Opens ℂ) QuantumZipper.H := hm
  let ψ : HTest := pushH hWin hd' hi' φ
  have hψ : ⇑ψ = ⇑(confPushTest (conf_image hWin hd' hi') φ) := coe_pushH hd' hi' hm' φ
  refine ⟨ψ, fun g => ?_, ?_⟩
  · obtain ⟨Q, hQ, -, hf⟩ := N21_2Fin.pullAdd_formula_with_testValues (U := hWin) (V := hWin) hd hi hm
    rw [hf (fun _ => 0) continuousOn_const g φ]
    have e : Q φ = ψ := by
      refine DFunLike.ext _ _ fun y => ?_
      rw [hQ φ y, hψ]
      rfl
    rw [e]
    simp
  · have hCo : IsOpen (f '' IGBlueprint.H) := (imageOpens hWin hd' hi').isOpen
    have hCH : f '' IGBlueprint.H ⊆ IGBlueprint.H := image_subset_iff.2 hm
    have hRo : IsOpen (Ω' \ closure (f '' IGBlueprint.H)) := hΩ.sdiff isClosed_closure
    have hdis : Disjoint (f '' IGBlueprint.H) (Ω' \ closure (f '' IGBlueprint.H)) :=
      Set.disjoint_left.2 fun z hz h => h.2 (subset_closure hz)
    have hU : (f '' IGBlueprint.H) ∪ (Ω' \ closure (f '' IGBlueprint.H)) = Ω' := by
      refine Subset.antisymm (union_subset hC diff_subset) fun z hz => ?_
      by_cases h : z ∈ closure (f '' IGBlueprint.H)
      · exact Or.inl (hcl ⟨h, hz⟩)
      · exact Or.inr ⟨hz, h⟩
    have h0 : gc (Ω' \ closure (f '' IGBlueprint.H)) ψ ψ = 0 := by
      refine gc_eq_zero hRo fun z hz => ?_
      refine image_eq_zero_of_notMem_tsupport fun h => hz.2 (subset_closure ?_)
      have h1 : tsupport ψ ⊆ f '' IGBlueprint.H := by
        rw [show tsupport ψ = tsupport (confPushTest (conf_image hWin hd' hi') φ) by rw [hψ]]
        exact (confPushTest (conf_image hWin hd' hi') φ).tsupport_subset
      exact h1 h
    have h2 : gc (f '' IGBlueprint.H) ψ ψ = greenCov (points hWin) φ φ := by
      have h3 := cov_push (m := hWin) (R := hWin) hd' hi' le_rfl φ
      show zeroGFFTestCov (f '' IGBlueprint.H) ψ ψ = zeroGFFTestCov IGBlueprint.H φ φ
      rw [hψ]
      exact h3
    have h4 : gc Ω' ψ ψ = gc (f '' IGBlueprint.H) ψ ψ + gc (Ω' \ closure (f '' IGBlueprint.H)) ψ ψ := by
      have h5 := N4_1Field.cov_union hCo hRo hdis (by rw [hU]; exact hΩH) ψ
      rwa [hU] at h5
    calc gc V ψ ψ ≤ gc Ω' ψ ψ := cov_mono hV hΩ hVΩ hΩH ψ
      _ = greenCov (points hWin) φ φ := by rw [h4, h0, add_zero, h2]

end IGBlueprint.PrintedIV
