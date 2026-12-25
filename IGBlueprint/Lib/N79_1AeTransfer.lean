import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.SetAlgebra
import IGBlueprint.Lib.N79_1ImageAe

/-! Almost sure statements carried through a map and a kernel with null measurable events. -/

namespace IGBlueprint.Lib.N79_1AeTransfer
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A family of probability measures whose values on every event are a.e. measurable is a.e. measurable. -/
theorem aemeasurable_of_apply {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] {R : Measure α} {ν : α → Measure β}
    (hp : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z))
    (h : ∀ B : Set β, MeasurableSet B → ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ᵐ z ∂ R, ν z B = g z) :
    AEMeasurable ν R := by
  by_cases hR : R = 0
  · subst hR; exact aemeasurable_zero_measure
  have : (ae R).NeBot := ae_neBot.2 hR
  obtain ⟨z0, hz0⟩ := hp.exists
  let S := generateSetAlgebra (MeasurableSpace.countableGeneratingSet β)
  have hS : S.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : mβ = MeasurableSpace.generateFrom S := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hmS : ∀ s ∈ S, MeasurableSet s := fun s hs => by
    have := MeasurableSpace.measurableSet_generateFrom hs
    rwa [← hgen] at this
  choose g hg hge using fun s (hs : s ∈ S) => h s (hmS s hs)
  have hall : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    hp.and ((ae_ball_iff hS).2 hge)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  classical
  let G : α → Measure β := fun z => if z ∈ N then ν z0 else ν z
  have hgood : ∀ z, z ∉ N → IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    fun z hz => by_contra fun hc => hz (hN hc)
  have : ∀ z, IsProbabilityMeasure (G z) := fun z => by
    by_cases hz : z ∈ N
    · simp only [G, if_pos hz]; exact hz0
    · simp only [G, if_neg hz]; exact (hgood z hz).1
  have hG : Measurable G := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen
      (fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) fun s hs => ?_
    have e : (fun z => G z s) = fun z => if z ∈ N then ν z0 s else g s hs z := by
      funext z
      by_cases hz : z ∈ N
      · simp only [G, if_pos hz]
      · simp only [G, if_neg hz]; exact (hgood z hz).2 s hs
    rw [e]
    exact Measurable.ite hNm measurable_const (hg s hs)
  refine ⟨G, hG, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
  simp only [G, if_neg hz]

theorem ae_map_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {P : β → Prop} (hf : AEMeasurable f μ) (hP : NullMeasurableSet {y | P y} (μ.map f))
    (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  have hc : NullMeasurableSet {y | ¬ P y} (μ.map f) := hP.compl
  obtain ⟨t, hts, ht, hte⟩ := hc.exists_measurable_subset_ae_eq
  have h0 : μ (f ⁻¹' t) = 0 :=
    measure_mono_null (fun x (hx : f x ∈ t) (hPx : P (f x)) => hts hx hPx) (ae_iff.1 h)
  rw [ae_iff, ← measure_congr hte, Measure.map_apply_of_aemeasurable hf ht, h0]

/-- A null measurable set that holds fibrewise holds for the joint law. -/
theorem ae_compProd_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, (a, b) ∈ s) :
    ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ s := by
  have e := hs.toMeasurable_ae_eq
  have h' := Measure.ae_ae_of_ae_compProd e.mem_iff
  have : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ toMeasurable (μ ⊗ₘ κ) s := by
    refine (Measure.ae_compProd_iff (measurableSet_toMeasurable _ _)).2 ?_
    filter_upwards [h, h'] with a h1 h2
    filter_upwards [h1, h2] with b h3 h4
    exact h4.2 h3
  filter_upwards [this, e.mem_iff] with x h1 h2
  exact h2.1 h1

/-- A null measurable set of the joint law has a measurable set that agrees with it fibrewise. -/
theorem exists_fibre_version {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) :
    ∃ t, MeasurableSet t ∧ ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ((a, b) ∈ t ↔ (a, b) ∈ s) :=
  ⟨_, measurableSet_toMeasurable _ _, Measure.ae_ae_of_ae_compProd hs.toMeasurable_ae_eq.mem_iff⟩

/-- A set whose preimage is null measurable is null measurable for the image. -/
theorem nm_map {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) {s : Set β} (h : NullMeasurableSet (f ⁻¹' s) μ) :
    NullMeasurableSet s (μ.map f) := by
  let _i := upgradeStandardBorel β
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : NullMeasurableSet (g ⁻¹' s) μ := by
    refine h.congr ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    exact congrArg (fun y => y ∈ s) hx
  obtain ⟨B, hBs, hBm, hB⟩ := h'.exists_measurable_subset_ae_eq
  obtain ⟨B', hBs', hBm', hB'⟩ := h'.compl.exists_measurable_subset_ae_eq
  have hd : Disjoint (g '' B) (g '' B') := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have h1 : g x ∈ s := hBs hx
    have h2 : g x' ∉ s := hBs' hx'
    rw [e] at h2
    exact h2 h1
  obtain ⟨C, hC1, hC2, hCm⟩ :=
    (hBm.analyticSet_image hgm).measurablySeparable (hBm'.analyticSet_image hgm) hd
  refine hCm.nullMeasurableSet.congr ?_
  have hae : ∀ᵐ x ∂μ, (g x ∈ C) = (g x ∈ s) := by
    filter_upwards [hB.mem_iff, hB'.mem_iff] with x a b
    refine propext ?_
    by_cases hx : g x ∈ s
    · exact iff_of_true (hC1 ⟨x, a.2 hx, rfl⟩) hx
    · exact iff_of_false (fun hC => Set.disjoint_left.1 hC2 ⟨x, b.2 hx, rfl⟩ hC) hx
  have := IGBlueprint.Lib.N79_1Image.ae_map_of_standard (P := fun y => (y ∈ C) = (y ∈ s))
    hgm.aemeasurable hae
  rw [Measure.map_congr hf.ae_eq_mk]
  exact this

end
end IGBlueprint.Lib.N79_1AeTransfer
