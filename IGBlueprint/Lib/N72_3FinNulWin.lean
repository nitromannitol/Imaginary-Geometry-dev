import IGBlueprint.Lib.N72_3FinNulNll
import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N35_2FinDriftProc
import IGBlueprint.Lib.ChartGirs

/-!
# Node 72.3, `NullStep`: the null set for the driver of the marked word

While all gaps to the marks keep away from `0` and `2π`, the drift of the driver is a bounded continuous function of the past, so by Girsanov the driver
is there a Brownian motion under an equivalent measure, and `vol_Zn` applies on both sides: `win_null`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N21_1Pair

variable {a : CircleWord} {q μ δ : ℝ} {r : Radial} {B : Angle}

theorem Zn_congr {w w' : ℝ → ℝ} {τ : ℝ} (h : ∀ u ∈ Icc 0 τ, w u = w' u) : Zn w τ = Zn w' τ := by
  have key : ∀ {w w' : ℝ → ℝ}, (∀ u ∈ Icc 0 τ, w u = w' u) → Zn w τ ⊆ Zn w' τ := by
    rintro w w' h y ⟨s, hs, g, k, ⟨⟨g1, g2, g3⟩, g4⟩, ⟨⟨k1, k2, k3⟩, k4⟩, h5, h6⟩
    have e : ∀ b ∈ Ioo s τ, ∀ t ∈ Icc b τ, w t = w' t ∧ w b = w' b := fun b hb t ht =>
      ⟨h t ⟨by linarith [hs.1, hb.1, ht.1], ht.2⟩, h b ⟨by linarith [hs.1, hb.1], hb.2.le⟩⟩
    refine ⟨s, hs, g, k, ⟨⟨g1, g2, fun b hb t ht => ?_⟩, g4⟩, ⟨⟨k1, k2, fun b hb t ht => ?_⟩, k4⟩, h5, h6⟩
    · rw [← (e b hb t ht).1, ← (e b hb t ht).2]; exact g3 b hb t ht
    · have := k3 b hb t ht
      simp only at this ⊢
      rwa [← (e b hb t ht).1, ← (e b hb t ht).2]
  exact (key h).antisymm (key fun u hu => (h u hu).symm)

/-- The drift of the driver, cut off near the ends. -/
def Yd (a : CircleWord) (q μ δ : ℝ) (r : Radial) (t : ℝ≥0) : ℝ := (q * μ - ∑ i : a.Idx, a.ρ i / 2 * gDrift 1 0 δ (r.gap a i t)) / √q

theorem Yd_cont (hδ : 0 < δ) (hδπ : δ < π) (hg : ∀ i, Continuous (r.gap a i)) : Continuous (Yd a q μ δ r) :=
  (continuous_const.sub (continuous_finsetSum _ fun i _ => ((continuous_gDrift zero_le_one hδ hδπ).comp (hg i)).const_mul _)).div_const _

theorem Yd_bdd (a : CircleWord) (q μ : ℝ) (hδ : 0 < δ) (hδπ : δ < π) : ∃ M, ∀ r t, |Yd a q μ δ r t| ≤ M := by
  obtain ⟨-, M, hM⟩ := adm1 hδ hδπ
  refine ⟨(|q * μ| + ∑ i : a.Idx, |a.ρ i / 2| * M) / √q, fun r t => ?_⟩
  unfold Yd
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg q)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))) (Real.sqrt_nonneg q)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

/-- **The increments of the driver in a window.** -/
theorem win_incr (hq : 0 < q) (hδ : 0 < δ) (hδπ : δ < π) (hs : r.solves q μ a B) (hl : r.life = ⊤) (hg : ∀ i, Continuous (r.gap a i)) {s t : ℝ≥0} (hst : s ≤ t)
    (hw : ∀ u ∈ Icc s t, ∀ i, r.gap a i u ∈ Icc δ (2 * π - δ)) :
    r.W t - r.W s = √q * ((B t - B s) + ∫ v in (s : ℝ)..t, Yd a q μ δ r v.toNNReal) := by
  have hsq : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hl]; exact le_top
  have hc : ∀ i (t : ℝ≥0), IntervalIntegrable (fun u : ℝ => Real.cot (r.gap a i u.toNNReal / 2)) volume 0 t := fun i t =>
    GapContraction.intervalIntegrable_cot (hg i) ((hs.2 t (hle t)).2.2.1 i).1
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have e : ∀ i, cotInt (r.gap a i) t - cotInt (r.gap a i) s = ∫ v in (s : ℝ)..t, gDrift 1 0 δ (r.gap a i v.toNNReal) := fun i => by
    unfold cotInt
    rw [intervalIntegral.integral_interval_sub_left (hc i t) (hc i s)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hst'] at hv
    have h1 := hw v.toNNReal ⟨NNReal.le_toNNReal_of_coe_le hv.1, Real.toNNReal_le_iff_le_coe.2 hv.2⟩ i
    rw [gDrift_of_mem h1, one_mul, sub_zero]
  have hi : ∀ i, IntervalIntegrable (fun v : ℝ => gDrift 1 0 δ (r.gap a i v.toNNReal)) volume (s : ℝ) t := fun i =>
    ((continuous_gDrift zero_le_one hδ hδπ).comp ((hg i).comp continuous_real_toNNReal)).intervalIntegrable _ _
  have h2 : ∫ v in (s : ℝ)..t, Yd a q μ δ r v.toNNReal =
      (q * μ * (t - s) - ∑ i : a.Idx, a.ρ i / 2 * ∫ v in (s : ℝ)..t, gDrift 1 0 δ (r.gap a i v.toNNReal)) / √q := by
    unfold Yd
    have hS : IntervalIntegrable (fun v : ℝ => ∑ i : a.Idx, a.ρ i / 2 * gDrift 1 0 δ (r.gap a i v.toNNReal)) volume (s : ℝ) t :=
      (continuous_finsetSum _ fun i _ => ((continuous_gDrift zero_le_one hδ hδπ).comp ((hg i).comp continuous_real_toNNReal)).const_mul
        (a.ρ i / 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hS, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_finsetSum fun i _ => (hi i).const_mul _, mul_comm ((t : ℝ) - s)]
    simp only [intervalIntegral.integral_const_mul]
  have h3 : ∑ i : a.Idx, a.ρ i / 2 * ∫ v in (s : ℝ)..t, gDrift 1 0 δ (r.gap a i v.toNNReal) =
      (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t) / 2 - (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) s) / 2 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [← e i]; ring
  rw [h2, h3, (hs.2 t (hle t)).2.2.2, (hs.2 s (hle s)).2.2.2]
  field_simp
  ring

/-- **The null set for the driver in a window.** -/
theorem win_null (hq : 4 < q) (ha : a.ordered) (hk : ¬a.killed) (hδ : 0 < δ) (hδπ : δ < π) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ r ∂radial q μ a, r.life = ⊤ → (∀ u ∈ Icc s t, ∀ i, r.gap a i u ∈ Icc δ (2 * π - δ)) →
      volume (Zn (fun u => -(r.W (s + u.toNNReal) - r.W s)) (t - s : ℝ≥0)) = 0 ∧
      volume (Zn (fun u => r.W (s + u.toNNReal) - r.W s) (t - s : ℝ≥0)) = 0 := by
  have hq0 : 0 < q := by linarith
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq0 ha hk
  rw [← hL]
  refine ae_radial_of_experiment hX.2.1 hXc ?_
  obtain ⟨M, hM⟩ := Yd_bdd a q μ hδ hδπ
  have hgc : ∀ c i, Continuous ((X c).gap a i) := fun c i => (((hXc c).2 _).add continuous_const).sub (hXc c).1
  have hYm : ∀ t, Measurable[F t] fun c => Yd a q μ δ (X c) t := fun t => by
    have h1 : ∀ i, Measurable[F t] fun c => (X c).gap a i t := fun i => by
      obtain ⟨G, hG, he⟩ := N35_2Fin.measurable_gap_past a i (le_refl t)
      simp only [he]
      exact hG.comp (hX.2.2.2.1 t)
    unfold Yd
    exact (measurable_const.sub (Finset.measurable_sum _ fun i _ => (((continuous_gDrift zero_le_one hδ hδπ).measurable.comp (h1 i)).const_mul _))).div_const _
  obtain ⟨Q, hQ, βt, hβ, hβc, hgir⟩ := ChartGirs.exists_girsanov hX.2.2.1 continuous_codeNoise hYm (fun c => Yd_cont hδ hδπ (hgc c))
    (F := fun y => max (-M) (min M y)) (M := |M|) (by fun_prop) (fun y => abs_le.2 ⟨(neg_le_neg (le_abs_self M)).trans (le_max_left _ _),
      max_le (neg_le_abs M) ((min_le_left _ _).trans (le_abs_self M))⟩) t
  have : IsProbabilityMeasure Q := hQ.isProb
  obtain ⟨b, hbm, hbc, hb0, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hβ.1
  have hsh := hbB.toIsPreBrownianReal.shift s
  have hbm' : ∀ r, Measurable (Bs b s r) := Bs_meas hbm s
  have h1 := vol_Zn hsh hbm' (Bs_cont hbc s) hq (t - s)
  have h2 := vol_Zn hsh.neg (fun r => (hbm' r).neg) (fun c => (Bs_cont hbc s c).neg) hq (t - s)
  filter_upwards [hQ.ac'.ae_le h1, hQ.ac'.ae_le h2, hQ.ac'.ae_le hbe, hX.2.2.2.2] with c h1 h2 h3 h4 hl hw
  have key : ∀ u ∈ Icc (0 : ℝ) (t - s : ℝ≥0), (X c).W (s + u.toNNReal) - (X c).W s = √q * (b (s + u.toNNReal) c - b s c) := fun u hu => by
    have hut : s + u.toNNReal ≤ t := by
      have : u.toNNReal ≤ t - s := Real.toNNReal_le_iff_le_coe.2 hu.2
      exact (add_le_add le_rfl this).trans (add_tsub_cancel_of_le hst).le
    rw [win_incr hq0 hδ hδπ h4 hl (hgc c) (le_add_right le_rfl) fun v hv => hw v ⟨hv.1, hv.2.trans hut⟩, h3, h3, hgir c _ hut, hgir c _ hst]
    have hY : Continuous fun v : ℝ => Yd a q μ δ (X c) v.toNNReal := (Yd_cont hδ hδπ (hgc c)).comp continuous_real_toNNReal
    have e : ∀ v : ℝ, max (-M) (min M (Yd a q μ δ (X c) v.toNNReal)) = Yd a q μ δ (X c) v.toNNReal := fun v => by
      have := abs_le.1 (hM (X c) v.toNNReal)
      rw [min_eq_right this.2, max_eq_right this.1]
    simp only [e]
    rw [← intervalIntegral.integral_interval_sub_left (hY.intervalIntegrable 0 _) (hY.intervalIntegrable 0 _)]
    ring
  have hr : ∀ u ∈ Icc (0 : ℝ) (t - s : ℝ≥0), -((X c).W (s + u.toNNReal) - (X c).W s) = wm q (Bs b s) c u := fun u hu => by
    rw [key u hu]; simp only [wm, Bs]; ring
  have hr' : ∀ u ∈ Icc (0 : ℝ) (t - s : ℝ≥0), (X c).W (s + u.toNNReal) - (X c).W s = wm q (-Bs b s) c u := fun u hu => by
    rw [key u hu]; simp only [wm, Bs, Pi.neg_apply]; ring
  rw [Zn_congr hr, Zn_congr hr']
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N72_3Fin
