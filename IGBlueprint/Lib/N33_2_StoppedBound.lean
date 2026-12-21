import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N33_2_ReverseChar
import IGBlueprint.Lib.N33_2_Lag
import IGBlueprint.Lib.N33_2_LagBound

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 23: the lower bound at the stop itself. -/

namespace IGBlueprint.Lib.N33_2

theorem StoppedBound {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U) (hh : GFF P h m) (ht : e.tested P h m) (hu : Greenian U) (hr : Recorded P hs.measurableSpace (e.atTime S)) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (hv : ∀ j, let T := e.cursor j
      let Q := P.restrict {x | T x < e.T x}
      let G := readSigma Q (e.raw T)
      ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂Q,
        tsupport φ ⊆ points (e.atTime T x) →
        condExp G Q (fun y => cis (h y φ)) x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ)) (φ : Test U) :
    (∫ x in {x | tsupport φ ⊆ points (e.atTime S x)}, Real.exp (-greenCov (points (e.atTime S x)) φ φ) ∂P) ≤ ∫ x in {x | tsupport φ ⊆ points (e.atTime S x)}, ‖condExp hs.measurableSpace P (fun y => cis (h y φ)) x‖ ^ 2 ∂P := by
  letI : MeasurableSpace Ω := mΩ
  set Yc : Ω → ℂ := fun y => cis (h y φ) with hYc
  have hYm : Measurable Yc :=
    continuous_cis.measurable.comp ((N25_2.measurable_eval φ).comp hh.2.1)
  have hYn : ∀ x, ‖Yc x‖ = 1 := fun x => norm_cis _
  have hY2 : MemLp Yc 2 P :=
    MemLp.of_bound hYm.aestronglyMeasurable 1 (.of_forall fun x => (hYn x).le)
  obtain ⟨J, hJa, hJle, hJi, hJ⟩ := Lag U P e he F hf S hs hl
  have h1 := ReverseChar P J hJa hJle Yc hY2
  rw [hJi] at h1
  obtain ⟨ns, -, hae⟩ := h1.exists_seq_tendsto_ae
  have hb : ∀ M : MeasurableSpace Ω, ∀ᵐ x ∂P, ‖(P[Yc|M]) x‖ ≤ 1 := fun M =>
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := M) (.of_forall fun x => (hYn x).le)
  have hsm : ∀ M : MeasurableSpace Ω, M ≤ mΩ → AEStronglyMeasurable[mΩ] (P[Yc|M]) P :=
    fun M hM => (stronglyMeasurable_condExp.mono hM).aestronglyMeasurable
  have htend : Tendsto (fun i => ∫ x in {x | tsupport φ ⊆ points (e.atTime S x)},
        ‖(P[Yc|J (ns i)]) x‖ ^ 2 ∂P) atTop
      (𝓝 (∫ x in {x | tsupport φ ⊆ points (e.atTime S x)},
        ‖(P[Yc|hs.measurableSpace]) x‖ ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun i => ((hsm _ (hJle _)).norm.pow 2).restrict) (integrable_const _) (fun i => ?_)
      (ae_restrict_of_ae ?_)
    · refine ae_restrict_of_ae ((hb (J (ns i))).mono fun x hx => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) hx
    · exact hae.mono fun x hx => hx.norm.pow 2
  refine ge_of_tendsto' htend fun i => ?_
  have hd : (0 : ℝ≥0) < ((ns i : ℝ≥0) + 1)⁻¹ := inv_pos.2 (by positivity)
  exact LagBound U P e he F hf S hs hl m h hh ht hu hr hk hv _ hd (J (ns i)) (hJ (ns i)) φ

end IGBlueprint.Lib.N33_2
