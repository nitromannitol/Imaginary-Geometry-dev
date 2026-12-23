import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N28_4FinCoal
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 31.3: continuity in the seed, in the plane

`traceShift : TraceShift`. The curve `X z g` read from the field `g` at the seed `z` is jointly measurable. For a fixed field,
`z ↦ X z g` is a measurable map into a separable metric space, so its translations by `u j → 0` converge in Lebesgue measure on
the unit ball (`tendsto_shift`). The law of the field is invariant under translations, so the probability that
`X (v j)` and `X w` are at distance at least `ε` equals the average over the ball of the same probability at
the seeds `y + (v j - w)` and `y`, and this average goes to zero. A subsequence converges almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

attribute [-instance] curveTopology

/-- Translations of a measurable map into the space of curves converge in measure. -/
theorem tendsto_shift {H : ℂ → Curve} (hH : Measurable H) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => volume (ball (0 : ℂ) 1 ∩ {y | ε ≤ dist (H (y + u j)) (H y)})) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq Curve
  have h1 := tendsto_label (B := fun n => H ⁻¹' ball (c n) (ε / 2)) (fun n => hH measurableSet_ball)
    (ae_of_all _ fun y => hc.exists_dist_lt (H y) (half_pos hε)) hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j => ?_
  refine measure_mono (inter_subset_inter_right _ fun y hy n hn => ?_)
  have h2 : dist (H y) (c n) < ε / 2 := hn.1
  have h3 : dist (H (y + u j)) (c n) < ε / 2 := hn.2
  have h4 := dist_triangle_right (H (y + u j)) (H y) (c n)
  exact absurd (show ε ≤ dist (H (y + u j)) (H y) from hy) (not_le.2 (by linarith))

/-- A random curve with a stationary dependence on the seed is continuous in probability. -/
theorem tendsto_prob {Y : Type} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q] {X : ℂ → Y → Curve}
    (hXm : Measurable fun q : ℂ × Y => X q.1 q.2) {T : ℂ → Y → Y} (hT : ∀ a, MeasurePreserving (T a) Q Q)
    (hmove : ∀ q a g, X q (T a g) = X (q + a) g) {w : ℂ} {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 w)) :
    TendstoInMeasure Q (fun j => X (v j)) atTop (X w) := by
  have hsc : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  let u : ℕ → ℂ := fun j => v j - w
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using hv.sub_const w
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  let ν : Measure ℂ := volume.restrict (ball 0 1)
  have hν1 : ν univ ≠ ∞ := by
    show volume.restrict _ univ ≠ ∞
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
  have hν0 : ν univ ≠ 0 := by
    show volume.restrict _ univ ≠ 0
    rw [Measure.restrict_apply_univ]; exact (measure_ball_pos _ _ one_pos).ne'
  have hνf : IsFiniteMeasure ν := ⟨hν1.lt_top⟩
  let E : ℕ → Set (ℂ × Y) := fun j => {q | ε ≤ dist (X (q.1 + u j) q.2) (X q.1 q.2)}
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_le measurable_const
      ((hXm.comp ((measurable_fst.add_const (u j)).prodMk measurable_snd)).dist hXm)
  -- the probability does not depend on the seed
  have hinv : ∀ (j : ℕ) (y : ℂ), Q (Prod.mk y ⁻¹' E j) = Q {g | ε ≤ dist (X (v j) g) (X w g)} := fun j y => by
    rw [← (hT (w - y)).measure_preimage (measurable_prodMk_left (hE j)).nullMeasurableSet]
    congr 1
    ext g
    show ε ≤ dist (X (y + u j) (T (w - y) g)) (X y (T (w - y) g)) ↔ ε ≤ dist (X (v j) g) (X w g)
    rw [hmove, hmove, show y + u j + (w - y) = v j by simp only [u]; ring, show y + (w - y) = w by ring]
  have h1 : ∀ j, (ν.prod Q) (E j) = ν univ * Q {g | ε ≤ dist (X (v j) g) (X w g)} := fun j => by
    rw [Measure.prod_apply (hE j)]
    simp only [hinv]
    rw [lintegral_const, mul_comm]
  -- the other order of integration
  have h2 : Tendsto (fun j => (ν.prod Q) (E j)) atTop (𝓝 0) := by
    have h3 : ∀ j, (ν.prod Q) (E j) = ∫⁻ g, ν ((fun y => (y, g)) ⁻¹' E j) ∂Q := fun j => Measure.prod_apply_symm (hE j)
    simp_rw [h3]
    have h4 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂Q := by rw [lintegral_zero]
    rw [h4]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ν univ)
      (fun j => measurable_measure_prodMk_right (hE j)) (fun j => ae_of_all _ fun g => measure_mono (subset_univ _)) ?_
      (ae_of_all _ fun g => ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    · have h5 : Measurable fun y => X y g := hXm.comp (measurable_id.prodMk measurable_const)
      refine (tendsto_shift h5 hu hε).congr fun j => ?_
      show _ = volume.restrict _ _
      rw [Measure.restrict_apply (measurable_prodMk_right (hE j)), inter_comm]
      rfl
  have h5 := ENNReal.Tendsto.const_mul (a := (ν univ)⁻¹) h2 (Or.inr (ENNReal.inv_ne_top.2 hν0))
  rw [mul_zero] at h5
  refine h5.congr fun j => ?_
  rw [h1, ← mul_assoc, ENNReal.inv_mul_cancel hν0 hν1, one_mul]

/-- **Continuity in the seed, in the plane.** -/
theorem traceShift : TraceShift := by
  intro p hp B G hG c w v hv
  have hprob := isProb_plaw hp
  have hr := N21_2.seed_r_pos hp
  have hX : ∀ z g, G (lf p ⊤ B z c g) = G ((nf p.r z c g).part B) := fun z g => by
    have h : around ⊤ z = ⊤ := ite_eq_left rfl
    unfold lf
    rw [h, part_nf hr]
  have hXm : Measurable fun q : ℂ × PlaneField => G ((nf p.r q.1 c q.2).part B) :=
    hG.comp ((N22_1Fin.measurable_part hr B).comp (measurable_nf_joint p.r c))
  have hT : ∀ a : ℂ, MeasurePreserving (fun g : PlaneField => (nf p.r a 0 g).rep) (plaw p) (plaw p) := fun a =>
    ⟨(N21_2.measurable_rep hr).comp (measurable_nf _ _ _), law_rep_nf hp _ 0⟩
  obtain ⟨φ, hφ, hae⟩ := (tendsto_prob (X := fun z g => G ((nf p.r z c g).part B)) hXm hT
    (fun q a g => by rw [nf_nf hr]) hv).exists_seq_tendsto_ae
  refine ⟨φ, hφ, hae.mono fun g hg => ?_⟩
  simp only [hX]
  exact (CurveMeas.directedLimit_iff _ _).2 hg

end IGBlueprint.Lib.N31_3Fin
