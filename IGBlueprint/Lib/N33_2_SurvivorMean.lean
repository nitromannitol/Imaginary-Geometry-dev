import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N33_2_MeanPhase
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N33_2_Sharp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 25: the mean on tests supported in the survivor is known at the stop. -/

namespace IGBlueprint.Lib.N33_2

theorem SurvivorMean {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U) (hh : GFF P h m) (ht : e.tested P h m) (hu : Greenian U) (hr : Recorded P hs.measurableSpace (e.atTime S)) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (hv : ∀ j, let T := e.cursor j
      let Q := P.restrict {x | T x < e.T x}
      let G := readSigma Q (e.raw T)
      ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂Q,
        tsupport φ ⊆ points (e.atTime T x) →
        condExp G Q (fun y => cis (h y φ)) x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ)) (M : Ω → Fld U)
    (hmk : SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M) :
    ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[hs.measurableSpace] f ∧
      ∀ᵐ x ∂P, tsupport φ ⊆ points (e.atTime S x) →
        M x φ = f x ∧ condExp hs.measurableSpace P (fun y => cis (h y φ)) x =
          charGaussian (f x) (greenCov (points (e.atTime S x)) φ φ) := by
  letI : MeasurableSpace Ω := mΩ
  intro φ
  set ψ : ℕ → Test U := fun n => (((n : ℝ)+1)⁻¹) • φ with hψ
  set X : ℕ → Ω → ℂ := fun n => condExp hs.measurableSpace P (fun y => cis (h y (ψ n))) with hX
  have hsupp : ∀ n, tsupport (ψ n) ⊆ tsupport φ := fun n => by
    refine closure_mono fun z hz => ?_
    simp only [Function.mem_support, ne_eq] at hz ⊢
    intro h0
    exact hz (by change ((n : ℝ)+1)⁻¹ * φ z = 0; rw [h0, mul_zero])
  have hS : ∀ n, ∀ᵐ x ∂P, tsupport (ψ n) ⊆ points (e.atTime S x) →
      X n x = charGaussian (M x (ψ n)) (greenCov (points (e.atTime S x)) (ψ n) (ψ n)) := fun n =>
    Sharp U P e he F hf S hs hl m h hh ht hu hr hk hv M hmk (ψ n)
  have hph : ∀ᵐ x ∂P, x ∈ {x | tsupport φ ⊆ points (e.atTime S x)} → ∀ n : ℕ,
      ∃ a : ℝ, 0 < a ∧ X n x = cis (M x φ / ((n : ℝ)+1)) * (a : ℂ) := by
    filter_upwards [ae_all_iff.2 hS] with x hx hxC n
    refine ⟨Real.exp (-(greenCov (points (e.atTime S x)) (ψ n) (ψ n)) / 2), Real.exp_pos _, ?_⟩
    have hM : M x (ψ n) = M x φ / ((n : ℝ)+1) := by
      rw [hψ]
      simp only
      rw [map_smul, smul_eq_mul, div_eq_inv_mul]
    rw [hx n ((hsupp n).trans hxC), charGaussian_eq_cis_mul, hM]
    congr 1
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  obtain ⟨f, hfm, hfe⟩ := MeanPhase P hs.measurableSpace
    {x | tsupport φ ⊆ points (e.atTime S x)} (fun x => M x φ) X
    (fun n => stronglyMeasurable_condExp.measurable) hph
  refine ⟨f, hfm, ?_⟩
  filter_upwards [hfe, Sharp U P e he F hf S hs hl m h hh ht hu hr hk hv M hmk φ] with x h1 h2 hxC
  have h3 : M x φ = f x := (h1 hxC).symm
  exact ⟨h3, by rw [← h3]; exact h2 hxC⟩

end IGBlueprint.Lib.N33_2
