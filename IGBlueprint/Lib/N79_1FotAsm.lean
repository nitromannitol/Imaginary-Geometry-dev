import IGBlueprint.Lib.N79_1FoaMea
import IGBlueprint.Lib.N79_1FotTxt

/-!
# Node 79.1, second line: the assembly of `ForePathStep` with the time of the exit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foa

open IGBlueprint IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N79_1Fom (Flow)

/-- **`ForePathStep`** from the open parts, with the time of the exit. The proof is that of `forePathStep_of`. -/
theorem forePathStep_of_late (g1 : GeoStepL) (g2 : DriveStep) (g3 : ThinStepL) (g4 : EdgeStep) (g5 : FlowMeasStep) : ForePathStep := by
  intro p hp v
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  obtain ⟨c, hcm, hc⟩ := g1 p hp v
  obtain ⟨W, hWm, hW⟩ := g2 (wpField (ps p).r) v c hcm (hc.mono fun _ h => h.2.1)
  have hE : ∀ᵐ k ∂wpField (ps p).r, (∃ V, ∀ T, Flow (W k) V v T) ∧ ∃ V, ∀ T, Flow (W k) V (v + 2 * π) T := by
    filter_upwards [hc, hW, g3 p hp v] with k a1 a2 a3
    have := g4 (W k) a2.cont a2.gen a2.tip fun s => a3 (c k) (W k) a1.2.1 a1.2.2 a2 s
    rwa [a2.start] at this
  have hM : ∀ᵐ k ∂wpField (ps p).r, ∃ V, ∀ T, Flow (W k) V (v + gap p k) T := by
    filter_upwards [hc, hW, hE] with k a1 a2 a3
    obtain ⟨⟨V₀, b0⟩, V₂, b2⟩ := a3
    exact middle a2.cont (by rw [a2.start]; exact b0) (by rw [a2.start]; exact b2) (by rw [a2.start, add_sub_cancel_left]; exact a1.1)
  obtain ⟨V₀, m0, f0⟩ := g5 _ W (fun _ => v) hWm measurable_const (by filter_upwards [hW, hE] with k a1 a2 using ⟨a1.cont, a2.1⟩)
  obtain ⟨V₁, m1, f1⟩ := g5 _ W (fun k => v + gap p k) hWm ((measurable_gap hp).const_add v) (by filter_upwards [hW, hM] with k a1 a2 using ⟨a1.cont, a2⟩)
  obtain ⟨V₂, m2, f2⟩ := g5 _ W (fun _ => v + 2 * π) hWm measurable_const (by filter_upwards [hW, hE] with k a1 a2 using ⟨a1.cont, a2.2⟩)
  have hall : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k)) := by
    filter_upwards [hc, hW, f0, f1, f2] with k a1 a2 b0 b1 b2
    refine ⟨a1.1, marked_of hp a1.1 a2.cont a2.start b0 b1 b2, a2.gen, ?_⟩
    obtain ⟨T, t1, t2, t3⟩ := a1.2.2.reads
    obtain ⟨σ, s1, s2, s3, s4⟩ := a2.eq
    have hσ : ∀ t : ℝ≥0, 0 < t → 0 < σ t := fun t ht => s3 ▸ s2 ht
    refine ⟨fun t => T (σ t), t1.comp s1.continuousOn fun t ht => hσ t ht, fun t ht u hu h => t2 (hσ t ht) (hσ u hu) (s2 h), fun t ht hD => ?_⟩
    have e : radialTip (W k) t = c k (σ t) := s4 t
    change radialTip (W k) t ∈ D \ {0} at hD
    change chart p v k (radialTip (W k) t) = _
    rw [e] at hD ⊢
    exact t3 _ (hσ t ht) hD
  -- a measurable set of full measure on which the path is continuous
  set N : Set (Smp p) := toMeasurable (wpField (ps p).r) {k | ¬ Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k))} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : wpField (ps p).r N = 0 := by rw [hN, measure_toMeasurable]; exact hall
  have hNs : ∀ k ∉ N, Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k)) := fun k hk => by_contra fun h => hk (subset_toMeasurable _ _ h)
  set o : Radial := ⟨fun _ => 0, fun _ _ => 0, ⊤⟩ with ho
  set Y : Smp p → Radial := fun k => if k ∈ N then o else mk (W k) (V₀ k) (V₁ k) (V₂ k) with hY
  refine ⟨Y, ?_, ?_⟩
  · have hcon : ∀ k, Continuous (Y k).W ∧ ∀ i, Continuous ((Y k).V i) := fun k => by
      by_cases hk : k ∈ N
      · simp only [hY, ite_eq_left hk]; exact ⟨continuous_const, fun _ => continuous_const⟩
      · simp only [hY, ite_eq_right hk]; exact ⟨(hNs k hk).marked.1.1, (hNs k hk).marked.1.2.1⟩
    have hWY : Measurable fun k => (Y k).W := Measurable.of_eval fun t => by
      have : (fun k => (Y k).W t) = fun k => if k ∈ N then 0 else W k t := funext fun k => by
        by_cases hk : k ∈ N <;> simp [hY, hk, ho, mk]
      rw [this]; exact Measurable.ite hNm measurable_const (hWm t)
    have hVY : Measurable fun k => (Y k).V := Measurable.of_eval fun i => Measurable.of_eval fun t => by
      have : (fun k => (Y k).V i t) = fun k => if k ∈ N then 0 else (mk (W k) (V₀ k) (V₁ k) (V₂ k)).V i t := funext fun k => by
        by_cases hk : k ∈ N <;> simp [hY, hk, ho]
      rw [this]
      refine Measurable.ite hNm measurable_const ?_
      match i with
      | 0 => exact m0 t
      | 1 => exact m1 t
      | 2 => exact (m2 t).sub_const _
      | _ + 3 => exact measurable_const
    have hlY : ∀ k, (Y k).life = ⊤ := fun k => by by_cases hk : k ∈ N <;> simp [hY, hk, ho, mk]
    refine measurable_comap_iff.2 (hWY.prodMk (hVY.prodMk (Measurable.prodMk ?_ ?_)))
    · simp only [hlY]; exact measurable_const
    · have : (fun k => decide (Continuous (Y k).W ∧ ∀ i, Continuous ((Y k).V i))) = fun _ => true := funext fun k => by simpa using hcon k
      rw [this]; exact measurable_const
  · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hN0)] with k hk
    simp only [hY, ite_eq_right hk]
    exact hNs k hk

end IGBlueprint.Lib.N79_1Foa
