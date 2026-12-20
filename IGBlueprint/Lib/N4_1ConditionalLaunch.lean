import IGBlueprint.Windows
import IGBlueprint.Lib.N4_6FieldCompose
import LQGMetric.Field.Measurable
import IGBlueprint.Lib.N2_2Cond

/-! Conditional tests of the actual launch field at a recorded driving stop.
The deterministic conformal push of each test also identifies its innovation
sum; the initial lift appears only in the mean. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- Read the actual launch field by deterministic pushed tests. The
geometric input is just the nesting and the conformal launch chart. -/
theorem launch_linear_test_read (q : ℝ) (hN : N.valid) (hA : A.valid N) :
    ∃ push : Test N.middle.inside →ₗ[ℝ] HTest,
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      Measurable (A.localField N q) := by
  have hsub : points N.middle.inside ⊆ points N.outer.inside := by
    intro z hz
    obtain ⟨y,hy,he⟩ := hN.2.2.2.2.2.2.1 ⟨z,hz,rfl⟩
    exact (OnePoint.coe_injective he) ▸ hy
  have hread {z : ℂ} (hz : z ∈ points N.outer.inside) :
      A.embed (pt z) = pt (localCoord A.embed z) ∧ localCoord A.embed z ∈ H := by
    obtain ⟨y,hy,he⟩ := hA.2.2.2.2.1 ⟨z,hz,rfl⟩
    constructor
    · change A.embed (pt z) = pt (value (A.embed (pt z)))
      rw [← he]
      rfl
    · change value (A.embed (pt z)) ∈ H
      rw [← he]
      exact hy
  have hd := hA.2.2.2.2.2.2.1.mono hsub
  have hi : InjOn (localCoord A.embed) (points N.middle.inside) := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.2.1 (subset_closure ⟨z,hsub hz,rfl⟩) (subset_closure ⟨w,hsub hw,rfl⟩)
    rw [(hread (hsub hz)).1,(hread (hsub hw)).1,he]
  have hH : MapsTo (localCoord A.embed) (points N.middle.inside) H := fun _ hz => (hread (hsub hz)).2
  have hg : ContinuousOn (fun z => -chi q * A.arg z) (points N.middle.inside) :=
    continuousOn_const.mul (hA.2.2.2.2.2.2.2.1.1.mono hsub)
  obtain ⟨push,hp,hfield,hchange,hjac⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) hd hi hH hg
  have hlocal (T : HField) (φ : Test N.middle.inside) :
      A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ := hfield T φ
  let L : Test N.middle.inside →ₗ[ℝ] HTest := {
    toFun := push
    map_add' := by
      intro φ ψ
      ext y
      by_cases hy : y ∈ localCoord A.embed '' points N.middle.inside
      · obtain ⟨z,hz,rfl⟩ := hy
        have hn := pow_ne_zero 2 (norm_ne_zero_iff.2 (hA.2.2.2.2.2.2.2.1.2 z (hsub hz)).1)
        apply mul_right_cancel₀ hn
        change push (φ + ψ) (localCoord A.embed z) * ‖deriv (localCoord A.embed) z‖^2 =
          (push φ (localCoord A.embed z) + push ψ (localCoord A.embed z)) * ‖deriv (localCoord A.embed) z‖^2
        rw [hjac _ z hz,add_mul,hjac _ z hz,hjac _ z hz]
        rfl
      · change push (φ + ψ) y = push φ y + push ψ y
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hp _ h)),
          image_eq_zero_of_notMem_tsupport (fun h => hy (hp _ h)),
          image_eq_zero_of_notMem_tsupport (fun h => hy (hp _ h)),zero_add]
    map_smul' := by
      intro c φ
      ext y
      by_cases hy : y ∈ localCoord A.embed '' points N.middle.inside
      · obtain ⟨z,hz,rfl⟩ := hy
        have hn := pow_ne_zero 2 (norm_ne_zero_iff.2 (hA.2.2.2.2.2.2.2.1.2 z (hsub hz)).1)
        apply mul_right_cancel₀ hn
        change push (c • φ) (localCoord A.embed z) * ‖deriv (localCoord A.embed) z‖^2 =
          (c * push φ (localCoord A.embed z)) * ‖deriv (localCoord A.embed) z‖^2
        rw [hjac _ z hz,mul_assoc,hjac _ z hz]
        rfl
      · change push (c • φ) y = c * push φ y
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hp _ h)),
          image_eq_zero_of_notMem_tsupport (fun h => hy (hp _ h)),mul_zero] }
  refine ⟨L,hp,hchange,hlocal,LQGMetric.measurable_distOn_iff.2 fun φ => ?_⟩
  simp only [hlocal]
  exact (LQGMetric.measurable_distOn_apply (push φ)).add_const _

/-- The function-valued form of the actual test reading. -/
theorem launch_test_read (q : ℝ) (hN : N.valid) (hA : A.valid N) :
    ∃ push : Test N.middle.inside → HTest,
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      Measurable (A.localField N q) := by
  obtain ⟨L,h⟩ := launch_linear_test_read q hN hA
  exact ⟨L,h⟩

/-- Simultaneous stopped mean and Gaussian characters of the actual field
in the common middle-cap coordinate, with the original predictable sums. -/
theorem launch_conditional_linear_at (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ (M : Ω → HField) (push : Test N.middle.inside →ₗ[ℝ] HTest),
      Measurable[hτ.measurableSpace] M ∧
      FieldMartAt P B τ (fun ω => chordPoisson (X ω).toDrive) (A.word.mean q)
        (fun ω => H \ (H ∩ (X ω).track (τ ω).toNNReal)) M ∧
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      ∀ φ : Test N.middle.inside,
        P[fun ω => cis (A.localField N q (h ω) φ) | hτ.measurableSpace] =ᵐ[P]
          fun ω => charGaussian (A.localField N q (M ω) φ)
            (greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal)) (push φ) (push φ)) := by
  haveI : IsProbabilityMeasure P := hC.1
  obtain ⟨M, hM, hmean, hcf⟩ := N2_2Integrand.exists_master hC hq hA.1.1 r hτ hτζ
  obtain ⟨push,hp,hchange,hlocal,-⟩ := launch_linear_test_read q hN hA
  refine ⟨M,push,hM,N2_2Integrand.fieldMartAt_of hC r hτ hτζ hmean,hp,hchange,hlocal,?_⟩
  intro φ
  let c := against (fun z => -chi q * A.arg z) φ
  have he : (fun ω => cis (A.localField N q (h ω) φ)) =
      fun ω => cis c * cis (h ω (push φ)) := by
    funext ω
    rw [hlocal]
    change cis (h ω (push φ) + c) = _
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, mul_comm]
  rw [he]
  have hc := N2_2Integrand.greenGiven_of hC r hτ hτζ hM hcf
  -- A deterministic initial correction multiplies the conditional character.
  have hconst : P[fun ω => cis c * cis (h ω (push φ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => cis c * P[fun ω => cis (h ω (push φ)) | hτ.measurableSpace] ω :=
    condExp_smul (cis c) (fun ω => cis (h ω (push φ))) hτ.measurableSpace
  filter_upwards [hconst,hc.2.2 (push φ)] with ω h1 h2
  rw [h1,h2,hlocal]
  unfold charGaussian cis c
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The original function-valued stopped character interface. -/
theorem launch_conditional_at (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ (M : Ω → HField) (push : Test N.middle.inside → HTest),
      Measurable[hτ.measurableSpace] M ∧
      FieldMartAt P B τ (fun ω => chordPoisson (X ω).toDrive) (A.word.mean q)
        (fun ω => H \ (H ∩ (X ω).track (τ ω).toNNReal)) M ∧
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      ∀ φ : Test N.middle.inside,
        P[fun ω => cis (A.localField N q (h ω) φ) | hτ.measurableSpace] =ᵐ[P]
          fun ω => charGaussian (A.localField N q (M ω) φ)
            (greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal)) (push φ) (push φ)) := by
  obtain ⟨M,L,h⟩ := launch_conditional_linear_at hq hN hA hC r hτ hτζ
  exact ⟨M,L,h⟩

end IGBlueprint.Lib.N4_1
