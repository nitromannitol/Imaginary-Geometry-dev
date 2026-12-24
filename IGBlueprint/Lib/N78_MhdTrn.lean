import IGBlueprint.Lib.N78_MhdWrd
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N56_3Fin

/-!
# Node 78.1, `held_diff`: from the kernels to the sample

`ae_map_of_ae`: a property of `c x` which holds almost surely holds almost surely under the law of `c`, without measurability.
`null_of_slices`: a set which is null in almost every slice of a law, and whose preimage in the sample is measurable, has a null preimage.
`local_null`: for a jointly measurable function the event that it is locally integrable is measurable up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

/-- A property which holds almost surely of `c x` holds almost surely under the law of `c`. -/
theorem ae_map_of_ae {α β : Type} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β] (μ : Measure α)
    [IsFiniteMeasure μ] {c : α → β} (hc : Measurable c) (P : β → Prop) (h : ∀ᵐ x ∂μ, P (c x)) : ∀ᵐ y ∂μ.map c, P y := by
  let _ := upgradeStandardBorel β
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := N36_3.nullMeasurableSet_of_analytic (μ.map c) (htm.compl.analyticSet_image hc)
  have h2 : (μ.map c) (c '' tᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hc.aemeasurable h1.compl]
    refine measure_mono_null (fun x hx => ?_) ht0
    by_contra h3
    exact hx ⟨x, h3, rfl⟩
  have h3 : {y | P y}ᶜ ⊆ (c '' tᶜ)ᶜ := by
    rintro y hy ⟨x, hx, rfl⟩
    exact hy (by by_contra h3; exact hx (hsub h3))
  exact measure_mono_null h3 h2

/-- **From the slices to the sample.** -/
theorem null_of_slices {Ω Z C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace C]
    [StandardBorelSpace C] (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → Z × C} (hφ : Measurable φ) (ρ : Measure Z) [IsFiniteMeasure ρ]
    (K : Z → Measure C) (hK : AEMeasurable K ρ) (hK1 : ∀ z, K z univ ≤ 1)
    (law : ∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B → μ (φ ⁻¹' (A ×ˢ B)) = ∫⁻ z in A, K z B ∂ρ)
    (N : Set (Z × C)) (hN : NullMeasurableSet (φ ⁻¹' N) μ) (h : ∀ᵐ z ∂ρ, K z (Prod.mk z ⁻¹' N) = 0) : μ (φ ⁻¹' N) = 0 := by
  let _ := upgradeStandardBorel (Z × C)
  -- a measurable kernel
  obtain ⟨K₀, hK₀, he⟩ : ∃ K₀ : Kernel Z C, IsFiniteKernel K₀ ∧ ∀ᵐ z ∂ρ, K z = K₀ z := by
    have hm := hK.measurable_mk
    have hs : MeasurableSet {z | hK.mk K z univ ≤ 1} := measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
    let K₀ : Kernel Z C := ⟨fun z => if hK.mk K z univ ≤ 1 then hK.mk K z else 0, Measurable.ite hs hm measurable_const⟩
    have hv : ∀ z, K₀ z = if hK.mk K z univ ≤ 1 then hK.mk K z else 0 := fun z => rfl
    refine ⟨K₀, ⟨⟨1, ENNReal.one_lt_top, fun z => ?_⟩⟩, ?_⟩
    · rw [hv]; split_ifs with h1
      · exact h1
      · simp
    · filter_upwards [hK.ae_eq_mk] with z hz
      rw [hv, ← hz, ite_eq_left (hK1 z)]
  have hlaw : μ.map φ = ρ ⊗ₘ K₀ := by
    refine Measure.ext_prod (fun {A B} hA hB => ?_)
    rw [Measure.map_apply hφ (hA.prod hB), law A B hA hB, Measure.compProd_apply_prod hA hB]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun z hz => congrArg (fun m : Measure C => m B) hz))
  obtain ⟨E, hEN, hE, hEe⟩ := hN.exists_measurable_subset_ae_eq
  have h1 := N36_3.nullMeasurableSet_of_analytic (μ.map φ) (hE.analyticSet_image hφ)
  obtain ⟨F, hFE, hF, hFe⟩ := h1.exists_measurable_subset_ae_eq
  have h2 : (μ.map φ) F = 0 := by
    rw [hlaw, Measure.compProd_apply hF]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hF)).2 ?_
    filter_upwards [h, he] with z h3 h4
    rw [h4] at h3
    refine measure_mono_null (fun c hc => ?_) h3
    obtain ⟨x, hx, hx'⟩ := hFE hc
    show (z, c) ∈ N
    rw [← hx']; exact hEN hx
  have h3 : (μ.map φ) (φ '' E) = 0 := by rw [← measure_congr hFe]; exact h2
  rw [← measure_congr hEe]
  rw [Measure.map_apply₀ hφ.aemeasurable h1] at h3
  exact measure_mono_null (subset_preimage_image φ E) h3

theorem local_iff {g : ℂ → ℝ} (hg : Measurable g) :
    LocallyIntegrable g ↔ ∀ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g x‖ₑ < ∞ := by
  rw [locallyIntegrable_iff]
  constructor
  · exact fun h n => (h _ (isCompact_closedBall (0 : ℂ) (n : ℝ))).2
  · intro h k hk
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have h1 : IntegrableOn g (Metric.closedBall (0 : ℂ) n) := ⟨hg.aestronglyMeasurable, h n⟩
    exact h1.mono_set (hR.trans (Metric.closedBall_subset_closedBall hn))

theorem local_congr {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) (hf : LocallyIntegrable f) : LocallyIntegrable g := fun x => by
  obtain ⟨t, ht, hi⟩ := hf x
  exact ⟨t, ht, hi.congr_fun_ae (ae_restrict_of_ae h)⟩

/-- The event of local integrability is measurable up to null sets. -/
theorem local_null {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {h : Ω → ℂ → ℝ}
    (hh : AEMeasurable (fun a : Ω × ℂ => h a.1 a.2) (μ.prod volume)) : NullMeasurableSet {ω | LocallyIntegrable (h ω)} μ := by
  set g := hh.mk _ with hgd
  have hg : Measurable g := hh.measurable_mk
  have h1 := Measure.ae_ae_of_ae_prod hh.ae_eq_mk
  have hs : MeasurableSet {ω | ∀ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (ω, x)‖ₑ < ∞} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt (hg.enorm.lintegral_prod_right') measurable_const
  refine ⟨_, hs, ?_⟩
  filter_upwards [h1] with ω hω
  have hω : h ω =ᵐ[volume] fun x => g (ω, x) := hω
  have h2 : LocallyIntegrable (h ω) ↔ ∀ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (ω, x)‖ₑ < ∞ := by
    exact Iff.trans ⟨local_congr hω, local_congr hω.symm⟩ (local_iff (g := fun x => g (ω, x)) (hg.comp measurable_prodMk_left))
  exact propext h2

set_option synthInstance.maxSize 1000 in
/-- The cuts form a standard Borel space. -/
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have ho : StandardBorelSpace OuterObservation :=
    N79_1Std.standard_of_observed
      (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
      (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

end IGBlueprint.Lib.N78_Mhd
