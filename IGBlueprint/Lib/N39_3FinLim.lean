import IGBlueprint.Lib.N39_3FinRes
import IGBlueprint.Lib.N39_3FinAsm

/-!
# Node 39.3: the field pinned in finitely many coordinates

`mix_bound`: the probability of an event of the field in `U`, on the event that `X` is small. `limStep : LimStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D W U : Window}

theorem Lp_one_le (hD : ZBAdmissible D) {H : Type} [NormedAddCommGroup H] (R : Lp H 2 (gffLaw D 0)) :
    ∫⁻ h, ‖R h‖ₑ ∂gffLaw D 0 ≤ ‖R‖ₑ := by
  have hp := prob_zero hD
  rw [Lp.enorm_def, ← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable R)

theorem sh_le {m : ℕ} (y : Fin m → EH W) (R : Lp (EH W) 2 (gffLaw D 0)) (h : Fld D) {x : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r) : ‖sh y R h x‖ₑ ≤ ‖R h‖ₑ + ENNReal.ofReal (r * ∑ l, ‖y l‖) := by
  have h1 : ‖∑ l, x l • y l‖ ≤ r * ∑ l, ‖y l‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x l).trans (mem_closedBall_zero_iff.1 hx)) (norm_nonneg _)
  refine (enorm_add_le (R h) (∑ l, x l • y l)).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h1

theorem mix_bound (hD : Bornology.IsBounded (points D)) (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (hU : U ≤ W)
    {m : ℕ} (y : Fin m → EH W) (R : Lp (EH W) 2 (gffLaw D 0)) {ε r : ℝ} (hR : ‖R‖ ≤ ε / 8) 
    (hr : r * ∑ l, ‖y l‖ ≤ ε / 8) (g : Fld U) {Q : Set (Fld U)} (hQ : MeasurableSet Q) :
    (((gffLaw W 0).prod (gffLaw D 0)).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
      {p | mx hW hn U y R p + g ∈ Q ∧ p.2 ∈ closedBall 0 r} ≤
      (gffLaw W 0 {k | restrictField U k + g ∈ Q} + ENNReal.ofReal ε) * gb m r := by
  have p1 := prob_zero (adm_bdd hD)
  have p2 := prob_zero (adm_bdd hW)
  have hS : MeasurableSet {k : Fld W | restrictField U k + g ∈ Q} :=
    ((N25_2.measurable_add_fld g).comp (N2_3R.measurable_restrictField hU)) hQ
  have hm : MeasurableSet {p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m) | mx hW hn U y R p + g ∈ Q ∧ p.2 ∈ closedBall 0 r} :=
    (((N25_2.measurable_add_fld g).comp (meas_mx hW hn hU y R)) hQ).inter (measurable_snd measurableSet_closedBall)
  have hε : 0 ≤ ε := by linarith [norm_nonneg R]
  rw [Measure.prod_apply_symm hm]
  have key : ∀ x : EuclideanSpace ℝ (Fin m), ((gffLaw W 0).prod (gffLaw D 0))
      ((fun q => (q, x)) ⁻¹' {p | mx hW hn U y R p + g ∈ Q ∧ p.2 ∈ closedBall 0 r}) ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin m)) r).indicator
        (fun _ => gffLaw W 0 {k | restrictField U k + g ∈ Q} + ENNReal.ofReal ε) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r
    swap
    · rw [indicator_of_notMem hx]
      refine le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)
      exact fun q hq => hx hq.2
    rw [indicator_of_mem hx, Measure.prod_apply_symm (measurable_prodMk_right hm)]
    calc _ ≤ ∫⁻ h, (gffLaw W 0 {k | restrictField U k + g ∈ Q} + 2 * (‖R h‖ₑ + ENNReal.ofReal (ε / 8))) ∂gffLaw D 0 := by
          refine lintegral_mono fun h => ?_
          refine (measure_mono (t := {k | k + cv hW hn (sh y R h x) ∈ {k : Fld W | restrictField U k + g ∈ Q}}) fun k hk => hk.1).trans ?_
          refine (mix_le hW hn _ hS).trans ?_
          gcongr
          exact (sh_le y R h hx).trans (by gcongr)
      _ = gffLaw W 0 {k | restrictField U k + g ∈ Q} + 2 * (∫⁻ h, ‖R h‖ₑ ∂gffLaw D 0 + ENNReal.ofReal (ε / 8)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ gffLaw W 0 {k | restrictField U k + g ∈ Q} + 2 * (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) := by
          gcongr
          refine (Lp_one_le (adm_bdd hD) R).trans ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hR
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (lintegral_mono key).trans ?_
  rw [lintegral_indicator_const measurableSet_closedBall]
  exact le_rfl

/-- **The field pinned in finitely many coordinates.** -/
theorem limStep : LimStep := by
  intro D E N U hD hE hN hEN hUc hUE hUn ε hε
  have hA := adm_bdd hD
  set W : Window := win (points D \ E) with hWd
  have hWp : points W = points D \ E := win_sdiff D hE.isClosed
  have hWD : W ≤ D := fun x hx => (hWp ▸ (show x ∈ points W from hx) : x ∈ points D \ E).1
  have hUW : closure (points U) ⊆ points W := hWp ▸ hUE
  have hU : U ≤ W := subset_closure.trans hUW
  have hn : (points W).Nonempty := hUn.mono hU
  have hnD : (points D).Nonempty := hn.mono hWD
  have hW : Bornology.IsBounded (points W) := hD.subset hWD
  obtain ⟨m, e, y, R, q, he, heM, hR, h1, h2⟩ := residual hD hn hWD hUW hUc hWp (show 0 < ε / 8 by positivity)
  obtain ⟨ψ, s1, s2, s3, s4⟩ := sel hD hnD hWD hE hN hEN hWp he heM
  obtain ⟨X, x1, x2, x3⟩ := exists_X hA hnD s4
  have hB : 0 ≤ ∑ l, ‖y l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let r : ℝ := min 1 (ε / 8 / (∑ l, ‖y l‖ + 1))
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hrB : r * ∑ l, ‖y l‖ ≤ ε / 8 := by
    calc r * ∑ l, ‖y l‖ ≤ ε / 8 / (∑ l, ‖y l‖ + 1) * (∑ l, ‖y l‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε / 8 := div_mul_cancel₀ _ (by positivity)
  refine ⟨m, X, ψ, r, hr0, min_le_left _ _, x1, X_law hA hnD he x1 (x3.mono fun _ h => h.2), s1, s2, s3, fun i => ?_, x2,
    x3.mono fun h hh => ⟨_, hh.1⟩, fun f hf Q hQ => ?_⟩
  · have g1 : ∀ p : ℕ × ℕ, greenCov (points D) (ψ p.1 i - ψ p.2 i : Test D) (ψ p.1 i - ψ p.2 i : Test D) = ‖rz (ψ p.1 i) - rz (ψ p.2 i)‖ ^ 2 := fun p => by
      rw [cov_eq hA, real_inner_self_eq_norm_sq]
      congr 2
      exact (rzL hA hnD).map_sub _ _
    have g2 : Tendsto (fun j => rz (ψ j i)) atTop (𝓝 (e i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun j => s4 j i) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have g3 : Tendsto (fun p : ℕ × ℕ => ‖rz (ψ p.1 i) - rz (ψ p.2 i)‖ ^ 2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (((g2.comp tendsto_fst).sub (g2.comp tendsto_snd)).norm).pow 2
    exact g3.congr fun p => (g1 p).symm
  · have hfW : LocallyIntegrableOn f (points W) := hf.mono_set hWD
    have hmeas : MeasurableSet {p : Fld U × EuclideanSpace ℝ (Fin m) | p.1 + regular U f ∈ Q ∧ p.2 ∈ closedBall 0 r} :=
      (((N25_2.measurable_add_fld (regular U f)).comp measurable_fst) hQ).inter (measurable_snd measurableSet_closedBall)
    have hm1 : Measurable fun h : Fld D => (restrictField U h, X h) := (N2_3R.measurable_restrictField (hU.trans hWD)).prodMk x1
    have hm2 : Measurable fun p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m) => (mx hW hn U y R p, p.2) :=
      (meas_mx hW hn hU y R).prodMk measurable_snd
    have e1 := congrArg (fun μ => μ {p : Fld U × EuclideanSpace ℝ (Fin m) | p.1 + regular U f ∈ Q ∧ p.2 ∈ closedBall 0 r})
      (mix_law hD hW hn hnD hU hWD y R q h1 h2 x1 (x3.mono fun _ h => h.2))
    simp only [Measure.map_apply hm1 hmeas, Measure.map_apply hm2 hmeas] at e1
    refine (le_of_eq e1).trans ((mix_bound hD hW hn hU y R hR.le hrB (regular U f) hQ).trans (le_of_eq ?_))
    congr 2
    rw [← law_shift (adm_bdd hW) hfW]
    refine Eq.trans ?_ (Measure.map_apply (N25_2.measurable_add_fld _) ((N2_3R.measurable_restrictField hU) hQ)).symm
    congr 1
    ext k
    change restrictField U k + regular U f ∈ Q ↔ restrictField U (k + regular W f) ∈ Q
    rw [restrict_shift hU hfW]

end IGBlueprint.Lib.N39_3Fin
