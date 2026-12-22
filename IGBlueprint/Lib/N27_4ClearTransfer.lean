import IGBlueprint.Lib.AeFactor
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Node 27.4: from truly clear caps to visible caps (finding F07)

A cap that looks clear in the observed corridor may meet the unobserved
continuation of the held receiver, so a null test proved with the whole receiver
held is available only on the event `G i` where the cap is truly clear. That event
is not a function of the observation. The support `B i` of the density of the
observed law restricted to `G i` is. On `B i` the observed law is absolutely
continuous with respect to its restriction to `G i`, so both the domination by the
reference law and every almost sure property pass from `G i` to `B i`, while
`G i` is almost surely contained in the preimage of `B i`, so coverage is kept.
-/

set_option autoImplicit false

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.AeFactor

/-- `ae_map_of_ae` for an almost everywhere measurable observation. The property
need not be measurable. -/
theorem ae_map_of_aemeasurable {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C}
    (hπ : AEMeasurable π P) {p : C → Prop} (h : ∀ᵐ ω ∂P, p (π ω)) : ∀ᵐ x ∂P.map π, p x := by
  rw [Measure.map_congr hπ.ae_eq_mk]
  refine ae_map_of_ae hπ.measurable_mk ?_
  filter_upwards [h, hπ.ae_eq_mk] with ω hω he
  rwa [← he]

end IGBlueprint.Lib.AeFactor

namespace IGBlueprint.Lib.N27_4

/-- The set where the density is nonzero carries `ν`, and there `μ ≪ ν`. -/
theorem exists_density_support {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] (h : ν ≪ μ) :
    ∃ W, MeasurableSet W ∧ ν Wᶜ = 0 ∧ μ.restrict W ≪ ν := by
  have hf : Measurable (ν.rnDeriv μ) := Measure.measurable_rnDeriv ν μ
  have hd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ h
  refine ⟨{x | ν.rnDeriv μ x ≠ 0}, (hf (measurableSet_singleton 0)).compl, ?_, ?_⟩
  · rw [← hd, withDensity_apply_eq_zero hf, hd, inter_compl_self, measure_empty]
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [← hd, withDensity_apply_eq_zero hf] at h0
    rwa [Measure.restrict_apply hA, inter_comm]

/-- F07. `G i` is the event of true clearance, `C i` a Borel event on which the
visible construction makes sense, `V i` the validity clauses. -/
theorem exists_visible_of_clear {Ω W Y : Type} {ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace W] [StandardBorelSpace W] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → W} (hT : AEMeasurable T P) {L : Measure Y}
    {G : ι → Set Ω} (hG : ∀ i, MeasurableSet (G i))
    {C : ι → Set W} (hC : ∀ i, MeasurableSet (C i)) (hGC : ∀ i, ∀ᵐ x ∂P, x ∈ G i → T x ∈ C i)
    {obs : ι → W → Y} (hobs : ∀ i, Measurable (obs i)) {V : ι → W → Prop}
    (hnull : ∀ i S, MeasurableSet S → L S = 0 → ∀ᵐ x ∂P, x ∈ G i → obs i (T x) ∉ S)
    (hval : ∀ i, ∀ᵐ x ∂P, x ∈ G i → V i (T x)) :
    ∃ B : ι → Set W, (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ C i) ∧
      (∀ i, ((P.map T).restrict (B i)).map (obs i) ≪ L) ∧
      (∀ i, ∀ᵐ x ∂P, T x ∈ B i → V i (T x)) ∧
      (∀ i, ∀ᵐ x ∂P, x ∈ G i → T x ∈ B i) := by
  have hTG (i : ι) : AEMeasurable T (P.restrict (G i)) := hT.mono_measure Measure.restrict_le_self
  have hac (i : ι) : (P.restrict (G i)).map T ≪ P.map T :=
    Measure.AbsolutelyContinuous.mk fun S hS h0 => by
      rw [Measure.map_apply_of_aemeasurable hT hS] at h0
      rw [Measure.map_apply_of_aemeasurable (hTG i) hS]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0
  choose D hD hDc hDac using fun i => exists_density_support (hac i)
  refine ⟨fun i => D i ∩ C i, fun i => (hD i).inter (hC i), fun i => inter_subset_right,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have hz : (P.restrict (G i)).map T (obs i ⁻¹' S) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hTG i) (hobs i hS)]
      exact measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff' (hG i)).2 (hnull i S hS h0))
    rw [Measure.map_apply (hobs i) hS]
    exact le_antisymm ((Measure.restrict_mono inter_subset_left le_rfl _).trans_eq (hDac i hz))
      zero_le
  · have h1 : ∀ᵐ w ∂(P.restrict (G i)).map T, V i w :=
      AeFactor.ae_map_of_aemeasurable (hTG i) ((ae_restrict_iff' (hG i)).2 (hval i))
    have h2 : ∀ᵐ w ∂P.map T, w ∈ D i → V i w :=
      (ae_restrict_iff' (hD i)).1 ((hDac i).ae_le h1)
    filter_upwards [ae_of_ae_map hT h2] with x hx hB using hx hB.1
  · have h1 : ∀ᵐ x ∂P.restrict (G i), T x ∈ D i := by
      refine ae_of_ae_map (hTG i) (p := fun w => w ∈ D i) ?_
      exact (measure_eq_zero_iff_ae_notMem.1 (hDc i)).mono fun w hw => not_not.1 hw
    filter_upwards [(ae_restrict_iff' (hG i)).1 h1, hGC i] with x hx hc hxG using
      ⟨hx hxG, hc hxG⟩

/-- The domination of `exists_visible_of_clear` in the form used by the corridor
transfer, with the restriction made on the source space. -/
theorem map_restrict_preimage_ac {Ω W Y : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace Y] {P : Measure Ω} {E : Set Ω} {T : Ω → W}
    (hT : AEMeasurable T (P.restrict E)) {B : Set W} (hB : MeasurableSet B) {obs : W → Y}
    (hobs : Measurable obs) {L : Measure Y}
    (h : (((P.restrict E).map T).restrict B).map obs ≪ L) :
    (P.restrict (E ∩ T ⁻¹' B)).map (obs ∘ T) ≪ L := by
  have hTB : NullMeasurableSet (T ⁻¹' B) (P.restrict E) := hT.nullMeasurableSet_preimage hB
  have hr : (P.restrict E).restrict (T ⁻¹' B) = P.restrict (E ∩ T ⁻¹' B) := by
    rw [Measure.restrict_restrict₀ hTB, inter_comm]
  have hT' : AEMeasurable T ((P.restrict E).restrict (T ⁻¹' B)) :=
    hT.mono_measure Measure.restrict_le_self
  rwa [← hr, ← AEMeasurable.map_map_of_aemeasurable hobs.aemeasurable hT',
    ← Measure.restrict_map_of_aemeasurable hT hB]

end IGBlueprint.Lib.N27_4
