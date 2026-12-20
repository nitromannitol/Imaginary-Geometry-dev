import IGBlueprint.Lib.N29_2OrderEvent
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_1Dyadic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- Common translations of the ranges preserve their weak and strict order. -/
theorem lt_iff_of_translated_ranges {f g F G : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F)
    {w : ℂ} (hfr : range F = (fun z => z + w) '' range f)
    (hgr : range G = (fun z => z + w) '' range g) : Lt F G ↔ Lt f g := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight w
  have hU : upSet F = T '' upSet f := by
    ext z
    constructor
    · intro hz
      refine ⟨z-w, ?_, by simp [T]⟩
      apply (sides_translate hf hF hfr (z-w)).1.1
      simpa using hz
    · rintro ⟨x, hx, rfl⟩
      exact (sides_translate hf hF hfr x).1.2 hx
  have hA : Above F G ↔ Above f g := by
    unfold Above
    rw [hU, ← T.image_closure, hgr]
    change T '' range g ⊆ T '' closure (upSet f) ↔ _
    exact Set.image_subset_image_iff T.injective
  have hr : range F = range G ↔ range f = range g := by
    rw [hfr, hgr]
    exact Set.image_eq_image (add_left_injective w)
  exact and_congr hA (not_congr hr)

/-- The field quotient inherits dyadic mixing from the joint entrance coupling. -/
theorem wpField_mixing_of_joint {p : Seed} (hp : p.good) (hT : Mixing (entrance p) (dyadicJoint p)) :
    Mixing (wpField p.r) (dyadicField p) := by
  have hm : Measurable (dyadicField p) :=
    N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  refine ⟨⟨hm.aemeasurable, wpField_map_dyadic hp hT.1⟩, fun A B hA hB => ?_⟩
  have hs : Function.Semiconj Prod.snd (dyadicJoint p) (dyadicField p) := fun _ => rfl
  have hAm : MeasurableSet ((Prod.snd : PlanePair p → WPField p.r) ⁻¹' A) := hA.preimage measurable_snd
  have hBm : MeasurableSet ((Prod.snd : PlanePair p → WPField p.r) ⁻¹' B) := hB.preimage measurable_snd
  have hlim := hT.2 (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' B) hAm hBm
  have he (n : ℕ) : ((dyadicJoint p)^[n]) ⁻¹' (Prod.snd ⁻¹' B) =
      Prod.snd ⁻¹' (((dyadicField p)^[n]) ⁻¹' B) := by
    ext x
    change Prod.snd ((dyadicJoint p)^[n] x) ∈ B ↔ (dyadicField p)^[n] x.2 ∈ B
    rw [hs.iterate_right n x]
  have hmap (S : Set (WPField p.r)) (hS : MeasurableSet S) :
      (entrance p).real (Prod.snd ⁻¹' S) = (wpField p.r).real S := by
    rw [measureReal_def, measureReal_def, ← N24_5.map_snd_entrance hp, Measure.map_apply measurable_snd hS]
  simp only [he, ← preimage_inter, hmap _ (hA.inter (hB.preimage (hm.iterate _))), hmap _ hA, hmap _ hB] at hlim
  exact hlim

/-- The order of a pair of proper measurable log lines is deterministic under mixing and
common translation of their ranges under the mixing map. -/
theorem deterministic_order_of_mixing {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Mixing μ T) (hTm : Measurable T)
    (f g : Ω → ℝ → ℂ) (hfm : ∀ q : ℚ, Measurable fun ω => f ω q)
    (hgm : ∀ q : ℚ, Measurable fun ω => g ω q)
    (hf : ∀ᵐ ω ∂μ, ProperLine (f ω)) (hg : ∀ᵐ ω ∂μ, ProperLine (g ω))
    (htrans : ∀ᵐ ω ∂μ, ∃ w : ℂ,
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧
      range (g (T ω)) = (fun z => z + w) '' range (g ω)) :
    (∀ᵐ ω ∂μ, Lt (f ω) (g ω)) ∨ (∀ᵐ ω ∂μ, ¬ Lt (f ω) (g ω)) := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_lt_of_rational_evals hfm hgm
  have hfT : ∀ᵐ ω ∂μ, ProperLine (f (T ω)) := by
    refine ae_of_ae_map hTm.aemeasurable (p := fun ω => ProperLine (f ω)) ?_
    rwa [hT.1.2]
  have hgT : ∀ᵐ ω ∂μ, ProperLine (g (T ω)) := by
    refine ae_of_ae_map hTm.aemeasurable (p := fun ω => ProperLine (g ω)) ?_
    rwa [hT.1.2]
  have hinv : T ⁻¹' E =ᵐ[μ] E := by
    filter_upwards [hf, hg, hfT, hgT, htrans] with ω hfω hgω hfTω hgTω ht
    obtain ⟨w, h1, h2⟩ := ht
    exact propext ((he (T ω) hfTω hgTω).trans ((lt_iff_of_translated_ranges hfω hfTω h1 h2).trans (he ω hfω hgω).symm))
  rcases mixing_zero_one_ae hT hTm hE hinv with h0 | h1
  · right
    have hnot := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hnot, hf, hg] with ω hn hfω hgω
    exact fun h => hn ((he ω hfω hgω).2 h)
  · left
    have hall : ∀ᵐ ω ∂μ, ω ∈ E := (mem_ae_iff_prob_eq_one hE).2 h1
    filter_upwards [hall, hf, hg] with ω hω hfω hgω using (he ω hfω hgω).1 hω

end IGBlueprint.Lib.N29_2
