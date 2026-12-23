import IGBlueprint.Lib.N34_4DiskFactor

/-! Node 34.4, `bandNoise`, `disk_joint`: the factorization for one pair of tests given a
reading of the data, with the geometric conditions on the event needed only almost
surely. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- One pair of tests, conditionally on the data `F`, when the window is a clopen part of
the observed domain containing the first test and missed by the second at almost every
point of the event. -/
theorem disk_factor_pair_ae {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (F : Ω → H) {h M : Ω → PlaneField}
    {B C : Ω → Set ℂ} (hh : AEMeasurable h P)
    (hM : GreenGiven (mΩ := mΩ) P (readSigma P F) h M B) (φ χ : PlaneTest) {E : Set Ω}
    (hE : MeasurableSet[readSigma P F] E)
    (hgood : ∀ᵐ x ∂P, x ∈ E → IsOpen (C x) ∧ IsOpen (B x \ C x) ∧ C x ⊆ B x ∧
      (C x).Nonempty ∧ tsupport φ ⊆ C x ∧ Disjoint (tsupport χ) (closure (C x)))
    {A : Set Ω} (hA : MeasurableSet[readSigma P F] A) (hAE : A ⊆ E) :
    ∫ x in A, cis (h x φ) * cis (h x χ) ∂P
      = ∫ x in A, charGaussian (M x φ) (greenCov (C x) φ φ) * cis (h x χ) ∂P := by
  set bad := toMeasurable P {x | ¬ (x ∈ E → IsOpen (C x) ∧ IsOpen (B x \ C x) ∧
    C x ⊆ B x ∧ (C x).Nonempty ∧ tsupport φ ⊆ C x ∧
    Disjoint (tsupport χ) (closure (C x)))} with hbad
  have h0 : P bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 hgood
  have hae : ∀ᵐ x ∂P, x ∉ bad := measure_eq_zero_iff_ae_notMem.1 h0
  have hN : MeasurableSet[readSigma P F] badᶜ :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨(measurableSet_toMeasurable _ _).compl, univ, @MeasurableSet.univ _ (observed F),
        by
          filter_upwards [hae] with x hx
          simp [hx]⟩
  have hG : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have good : ∀ x ∈ E ∩ badᶜ, IsOpen (C x) ∧ IsOpen (B x \ C x) ∧ C x ⊆ B x ∧
      (C x).Nonempty ∧ tsupport φ ⊆ C x ∧ Disjoint (tsupport χ) (closure (C x)) := by
    intro x hx
    by_contra hn
    exact hx.2 (subset_toMeasurable _ _ fun h => hn (h hx.1))
  have key := disk_factor_pair (mΩ := mΩ) (readSigma P F) hG hh hM φ χ (hE.inter hN)
    (fun x hx => (good x hx).1) (fun x hx => (good x hx).2.1)
    (fun x hx => (good x hx).2.2.1) (fun x hx => (good x hx).2.2.2.1)
    (fun x hx => (good x hx).2.2.2.2.1) (fun x hx => (good x hx).2.2.2.2.2)
    (A := A ∩ badᶜ) (hA.inter hN) (inter_subset_inter_left _ hAE)
  have e : (A ∩ badᶜ : Set Ω) =ᵐ[P] A := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [hae] with x hx
    exact ⟨And.left, fun h => ⟨h, hx⟩⟩
  rwa [setIntegral_congr_set e, setIntegral_congr_set e] at key

end IGBlueprint.Lib.N34_4
