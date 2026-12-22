import IGBlueprint.Lib.N43_4FinJsf

/-!
# Node 43.4: a ray and a chord at a contact where the contacts accumulate

`frame_miss`: almost surely, if a ray ends at a real contact of the chord at a time `t₀` at which the earlier contacts accumulate, then the
ray meets the chord in the half-plane before each later time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open QuantumZipper (fwdHull)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {k θ φ : ℝ} {b : Steps} {v : ℂ}

/-- The part of a ray before its end, as a set of the plane. -/
theorem ray_set {h : HField} (o : One k θ b v h) {c : ℝ} (hc : (halfPath k θ b v h).finish = realPt c) :
    IsPreconnected (pt ⁻¹' ((halfPath k θ b v h).run '' Ico 0 1)) ∧ v ∈ pt ⁻¹' ((halfPath k θ b v h).run '' Ico 0 1) ∧
      (c : ℂ) ∈ closure (pt ⁻¹' ((halfPath k θ b v h).run '' Ico 0 1)) := by
  have hi := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
  have hsub : (halfPath k θ b v h).run '' Ico 0 1 ⊆ range pt := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact ⟨v, o.start.symm⟩
    · obtain ⟨z, -, e⟩ := o.inside ⟨t, ⟨h0, ht.2⟩, rfl⟩
      exact ⟨z, e⟩
  have him : pt '' (pt ⁻¹' ((halfPath k θ b v h).run '' Ico 0 1)) = (halfPath k θ b v h).run '' Ico 0 1 :=
    image_preimage_eq_of_subset hsub
  refine ⟨hi.isPreconnected_image.1 ?_, ⟨0, ⟨le_rfl, zero_lt_one⟩, o.start⟩, ?_⟩
  · show IsPreconnected (pt '' _)
    rw [him]
    exact isPreconnected_Ico.image _ (cont _).continuousOn
  · rw [hi.closure_eq_preimage_closure_image]
    show realPt c ∈ closure (pt '' _)
    rw [him, ← hc]
    refine image_closure_subset_closure_image (cont _) ⟨1, ?_, rfl⟩
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩

/-- **A ray and a chord at an accumulation of contacts.** -/
theorem frame_miss (R25 : R25.Repaired25_6) (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hr : (b.word k 0 φ).ready)
    (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < (b.word k 0 φ).cum s |x|) (hv : v ∈ H) (θ : ℝ) :
    ∀ᵐ g ∂b.law, ∀ t₀ T : ℝ≥0, 0 < t₀ → t₀ < T → (T : ℝ≥0∞) < (boundarySample k φ b g).life → ∀ c : ℝ,
      (boundarySample k φ b g).η t₀ = c → (∀ r < t₀, ∃ r' ∈ Ioo r t₀, ((boundarySample k φ b g).η r').im = 0) →
      (halfPath k θ b v g).finish = realPt c →
      (pt '' ((boundarySample k φ b g).η '' Icc 0 T) ∩ (halfPath k θ b v g).trace ∩ half).Nonempty := by
  have h3 := N43_1Fin.ae_sample hk hb hr (Q := fun p => N42_1Fin.Reg (b.word k 0 φ) p.1 ∧ volume {x : ℝ | realPt x ∈ p.1.path.trace} = 0) (by
    have h1 := (N40_1Fin.ae_reg hk hr).and (null_contacts hk hr hc)
    rw [← N15_6.coupled_fst hk.1 hr.1] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun p hp => ⟨hp.1.1, hp.2⟩)
  filter_upwards [cut_miss R25 hk hk2 hb hr hc hv θ, h3, ae_one (θ := θ) hk hk2 hb hv] with g g1 ⟨g2, g3⟩ o t₀ T ht0 htT hT c hcη hac hf
  set a := boundarySample k φ b g with ha
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : ∀ p ∈ (halfPath k θ b v g).trace, p ∈ half → p ∉ pt '' (a.η '' Icc 0 T) := fun p h1 h2 h3 => by
    have : p ∈ pt '' (a.η '' Icc 0 T) ∩ (halfPath k θ b v g).trace ∩ half := ⟨⟨h3, h1⟩, h2⟩
    rw [hne] at this; exact this
  obtain ⟨q1, q2, q3⟩ := ray_set o hf
  have hsub : ∀ z ∈ pt ⁻¹' ((halfPath k θ b v g).run '' Ico 0 1), z ∈ H ∧ z ∉ a.η '' Icc 0 T := by
    rintro z ⟨t, ht, e⟩
    have h1 : pt z ∈ half := by
      show pt z ∈ half
      rw [show pt z = _ from e.symm]
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact ⟨v, hv, o.start.symm⟩
      · exact o.inside ⟨t, ⟨h0, ht.2⟩, rfl⟩
    refine ⟨?_, fun h => hdis (pt z) ⟨t, ⟨ht.1, ht.2.le⟩, e⟩ h1 ⟨z, h, rfl⟩⟩
    obtain ⟨z', hz', e'⟩ := h1
    rw [← OnePoint.coe_injective e']; exact hz'
  have hl0 : (t₀ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htT).trans hT
  have hfree := seed_free g2.gen g2.fr.1 g2.zero (g2.inj.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le) g3 hl0 ht0 hcη hac q1
    (fun z hz => ⟨(hsub z hz).1, fun h => (hsub z hz).2 (image_mono (Icc_subset_Icc_right htT.le) h)⟩) q2 q3
  -- a rational time before the seed is swallowed
  have hsw : ENNReal.ofReal t₀ < QuantumZipper.swallowTime a.toDrive.realDriver v := not_le.1 fun h => hfree.2 ⟨hv, h⟩
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hsw (show ENNReal.ofReal t₀ < T by
    rw [ENNReal.ofReal_coe_nnreal]; exact ENNReal.coe_lt_coe.2 htT))
  have e1 : ((q : ℝ).toNNReal : ℝ≥0∞) = ENNReal.ofReal q := rfl
  have hq1' : t₀ < (q : ℝ).toNNReal := by
    rw [ENNReal.ofReal_coe_nnreal] at hq1; exact ENNReal.coe_lt_coe.1 hq1
  have hq2' : (q : ℝ).toNNReal < T := ENNReal.coe_lt_coe.1 (hq2.trans_le (min_le_right _ _))
  refine g1 q (ht0.trans hq1') ((ENNReal.coe_lt_coe.2 hq2').trans hT) ⟨hv, fun h => ?_⟩ ?_ ?_
  · have h1 := h.2
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)] at h1
    exact absurd (hq2.trans_le (min_le_left _ _)) (not_lt.2 h1)
  · rw [hf]
    exact ⟨_, ⟨t₀, ⟨zero_le, hq1'.le⟩, rfl⟩, by rw [hcη]; rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht, e⟩
    exact hdis (pt z) ⟨t, ⟨ht.1.le, ht.2.le⟩, e⟩ (by rw [← show _ = pt z from e]; exact o.inside ⟨t, ht, rfl⟩)
      ⟨z, image_mono (Icc_subset_Icc_right hq2'.le) hz, rfl⟩

end IGBlueprint.Lib.N43_4Fin
