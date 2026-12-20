import IGBlueprint.Lib.N35_2Localize
import IGBlueprint.Lib.N35_2StoppedLyapunov

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint.Lib.LbMean

/-- A uniform mean bound on escaping localizers rules out paths
which remain strictly positive forever. -/
theorem hit_of_uniform_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℕ → Ω → ℝ≥0} (hm : ∀ n, Measurable (σ n))
    (hb : ∀ n x, σ n x ≤ n) {S : ℝ≥0 → Ω → ℝ} {G : Set Ω}
    (hG : ∀ᵐ x ∂P, x ∈ G)
    (hnonneg : ∀ x ∈ G, ∀ t, 0 ≤ S t x)
    (hesc : ∀ x ∈ G, (∀ t, 0 < S t x) → Tendsto (fun n => σ n x) atTop atTop)
    {M : ℝ} (hM : ∀ n, (∫ x, (σ n x:ℝ) ∂P) ≤ M) :
    ∀ᵐ x ∂P, ∃ t, S t x = 0 := by
  have hmeas (n : ℕ) : Measurable (fun x => (σ n x:ℝ≥0∞)) := measurable_coe_nnreal_ennreal.comp (hm n)
  have hmean (n : ℕ) : (∫⁻ x, (σ n x:ℝ≥0∞) ∂P) ≤ ENNReal.ofReal M := by
    have hi : Integrable (fun x => (σ n x:ℝ)) P :=
      Integrable.mono' (integrable_const (n:ℝ)) (measurable_coe_nnreal_real.comp (hm n)).aestronglyMeasurable
        (ae_of_all _ fun x => by simpa [abs_of_nonneg (σ n x).coe_nonneg] using (NNReal.coe_le_coe.2 (hb n x)))
    have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (σ n x).coe_nonneg)
    simp only [ENNReal.ofReal_coe_nnreal] at he
    rw [←he]
    exact ENNReal.ofReal_le_ofReal (hM n)
  have hfinite : (∫⁻ x, liminf (fun n => (σ n x:ℝ≥0∞)) atTop ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_liminf_le hmeas).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hmean)))
  filter_upwards [hG,ae_lt_top (Measurable.liminf hmeas) hfinite] with x hx hfin
  by_contra hno
  push_neg at hno
  have hp : ∀ t, 0 < S t x := fun t => lt_of_le_of_ne (hnonneg x hx t) (Ne.symm (hno t))
  have ht := hesc x hx hp
  have ht' : Tendsto (fun n => (σ n x:ℝ≥0∞)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_coe_nhds_top.2 ht
  rw [ht'.liminf_eq] at hfin
  exact (lt_irrefl _ hfin)

end IGBlueprint.Lib.N35_2
