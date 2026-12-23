import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N26_3FinProb
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N30_2Around

/-!
# Node 26.3: moving the seed to the origin

* `move_apply`: the centred field on a test.
* `trace_translate`, `capacity_translate`: traces and capacities under a translation.
* `restrict_full`: an event which holds almost surely for the sample carries the whole law, without
  any measurability of the event.
* `Rd.of_law`: reading under the law of a sample is reading from the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {U W : Window} {a : ℂ}

theorem move_apply (hW : points W = (· + a) ⁻¹' points U) (c : ℝ) (h : Fld U) (φ : Test W)
    (ψ : Test U) (hψ : ∀ w, ψ (w + a) = φ w) : moveField W a c h φ = h ψ + c * mass φ := by
  set f : ℂ → ℂ := fun w => w + a with hf
  have hi : InjOn f (points W) := fun x _ y _ h => add_right_cancel h
  have hd : DifferentiableOn ℂ f (points W) := (differentiable_id.add_const a).differentiableOn
  have hm : MapsTo f (points W) (points U) := fun w hw => by rw [hW] at hw; exact hw
  obtain ⟨Q, h1, -, h2⟩ := PlaneTurn.pullAdd_formula_with_testValues hd hi hm
  have e : Q φ = ψ := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [h1]
    by_cases hy : y ∈ f '' points W
    · obtain ⟨w, hw, rfl⟩ := hy
      have hinv : ∀ v ∈ points W, Function.invFunOn f (points W) (f v) = v :=
        fun v hv => hi.leftInvOn_invFunOn hv
      have hderiv : deriv (Function.invFunOn f (points W)) (f w) = 1 := by
        have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv W.isOpen hd hi hinv ⟨w, hw, rfl⟩
        rw [hinv w hw, show deriv f w = 1 by simp [hf]] at h
        simpa using h.deriv
      rw [indicator_of_mem (show f w ∈ f '' points W from ⟨w, hw, rfl⟩), hderiv, hinv w hw, norm_one, one_pow, one_mul]
      exact (hψ w).symm
    · rw [indicator_of_notMem hy]
      have h3 : φ (y - a) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        hy ⟨y - a, φ.tsupport_subset hs, sub_add_cancel _ _⟩
      have h4 := hψ (y - a)
      rw [sub_add_cancel, h3] at h4
      exact h4.symm
  unfold moveField
  rw [h2 _ continuousOn_const, e, integral_const_mul]
  rfl

theorem trace_translate (c : Curve) (z : ℂ) :
    (c.map (translate z)).finiteTrace = (· + z) '' c.finiteTrace := by
  unfold Curve.finiteTrace
  rw [N30_2Trace.trace_map c (N30_2Trace.continuous_translate z)]
  ext w
  constructor
  · rintro ⟨x, hx, he⟩
    induction x using OnePoint.rec with
    | infty => exact absurd he.symm (OnePoint.coe_ne_infty _)
    | coe v =>
      have : v + z = w := OnePoint.coe_injective he
      exact ⟨v, hx, this⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨pt v, hv, rfl⟩

theorem energies_sub (hW : points W = (· + a) ⁻¹' points U) {K K' : Set ℂ}
    (hK : K = (· + a) ⁻¹' K') :
    {c | ∃ g, plateau K' U g 1 ∧ c = energy (points U) g} ⊆
      {c | ∃ g, plateau K W g 1 ∧ c = energy (points W) g} := by
  rintro _ ⟨g, ⟨h1, h2, h3, O, hO, hKO, hgO⟩, rfl⟩
  have hts := N30_2Around.tsupport_translate g a
  have hsub : tsupport (fun w => g (w + a)) ⊆ points W := by
    rw [hts, hW]; exact preimage_mono h3
  refine ⟨fun w => g (w + a), ⟨h1.comp (contDiff_id.add contDiff_const),
    h2.comp_homeomorph (Homeomorph.addRight a), hsub, (· + a) ⁻¹' O,
    hO.preimage (continuous_id.add continuous_const), hK ▸ preimage_mono hKO,
    fun w hw => hgO hw⟩, ?_⟩
  show QuantumZipper.dirichletEnergyOn _ _ = QuantumZipper.dirichletEnergyOn _ _
  rw [N30_2Around.energy_of_tsupport h3, N30_2Around.energy_of_tsupport hsub,
    N30_2Around.E0_translate]

theorem capacity_translate (hW : points W = (· + a) ⁻¹' points U) (K : Set ℂ) :
    capacity U ((· + a) '' K) = capacity W K := by
  unfold capacity
  congr 1
  refine Subset.antisymm (energies_sub hW ?_) (energies_sub (a := -a) ?_ ?_)
  · rw [preimage_image_eq _ (add_left_injective a)]
  · rw [hW]; ext w; simp
  · ext w; simp

theorem restrict_full {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {J : Measure β} [IsFiniteMeasure J] {F : Ω → β} (hF : HasLawOn P F J) {D : Set β}
    (hD : ∀ᵐ x ∂P, F x ∈ D) : J.restrict D = J := by
  rw [← Measure.restrict_toMeasurable (measure_ne_top J D)]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [← hF.2]
  exact (ae_map_iff hF.1 (measurableSet_toMeasurable _ _)).2
    (hD.mono fun x hx => subset_toMeasurable _ _ hx)

theorem Rd.of_law {Ω β X S : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace X]
    [MeasurableSpace S] {P : Measure Ω} {J : Measure β} {F : Ω → β} (hF : HasLawOn P F J)
    {Z : β → X} {Y : β → S} (h : Rd J Z Y) : Rd P (fun ω => Z (F ω)) fun ω => Y (F ω) := by
  obtain ⟨g, hg, h1⟩ := h
  rw [← hF.2] at h1
  exact ⟨g, hg, ae_of_ae_map hF.1 h1⟩

theorem lintegral_law {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {J : Measure β} {F : Ω → β} (hF : HasLawOn P F J) {f : β → ℝ≥0∞} (hf : AEMeasurable f J) :
    ∫⁻ ω, f (F ω) ∂P = ∫⁻ x, f x ∂J := by
  rw [← hF.2, lintegral_map' (by rw [hF.2]; exact hf) hF.1]

end IGBlueprint.Lib.N26_3Fin
