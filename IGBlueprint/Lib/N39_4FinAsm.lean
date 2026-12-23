import IGBlueprint.Lib.N39_4FinDefs
import IGBlueprint.Lib.N39_1Thin
import IGBlueprint.Lib.N26_3Fin
import IGBlueprint.Lib.N26_1Final
import IGBlueprint.Lib.N21_2FinFull
import IGBlueprint.Lib.N39_3FinShift

/-!
# Node 39.4: the assembly

`zero_low`: without mean the ray is almost surely not low, by the estimate `EntryStep`, the paths of `PathStep` and the thin set of 39.1.
`diverge_of_steps`: the first half of 39.4. The second half follows by 26.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib

/-- Covers of small content. -/
theorem exists_cov {F : Set ℂ} {p : ℝ} (hF : μH[p] F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ t : ℕ → Set ℂ, F ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ δ) ∧ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ p < ε := by
  rw [Measure.hausdorffMeasure_apply] at hF
  have h1 := le_of_eq hF
  have h2 := (iSup₂_le_iff.1 h1) δ hδ
  have h3 := lt_of_le_of_lt h2 hε
  simp only [iInf_lt_iff] at h3
  obtain ⟨t, h4, h5, h6⟩ := h3
  exact ⟨t, h4, h5, h6⟩

/-- **Without mean the ray is not low.** -/
theorem zero_low (hE : EntryStep) (hP : PathStep) (θ : ℝ) (U : Window) (hb : Bornology.IsBounded (points U)) (hU : properMean U 0)
    (z : ℂ) (hz : z ∈ points U) : ∀ᵐ h ∂gffLaw U 0, ¬ Low θ U z h := by
  obtain ⟨F, hFs, hFd, hF⟩ := N39_1Thin.thin U z
  let Ev : ℕ → ℂ → ℝ → Set (Fld U) := fun M x ρ => {h | ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ ¬ Disjoint K (closedBall x ρ)}
  let G : ℕ → Set (Fld U) := fun M => {h | ∃ w ∈ F, ∀ ρ : ℝ, 0 < ρ → h ∈ Ev M w ρ}
  have hG : ∀ M, gffLaw U 0 (G M) = 0 := by
    intro M
    obtain ⟨C, p, ρ₀, hC, hp, hρ₀, hent⟩ := hE θ U hb hU z hz M
    have hH : μH[p] F = 0 := by
      have := hausdorffMeasure_of_dimH_lt (s := F) (d := p.toNNReal) (by rw [hFd]; exact_mod_cast Real.toNNReal_pos.2 hp)
      rwa [Real.coe_toNNReal _ hp.le] at this
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    -- the constant of the cover
    obtain ⟨a, ha0, ha⟩ := ENNReal.exists_pos_sum_of_countable (ε := (ε / 2 : ℝ≥0∞)) (by simpa using hε.ne') ℕ
    have hB : (ENNReal.ofReal (C * 4 ^ p)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hB0 : (ENNReal.ofReal (C * 4 ^ p)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨t, h1, h2, h3⟩ := exists_cov hH (ε := (ε / 2 : ℝ≥0∞) / ENNReal.ofReal (C * 4 ^ p))
      (ENNReal.div_pos (by simpa using hε.ne') hB) (δ := ENNReal.ofReal (ρ₀ / 8)) (ENNReal.ofReal_pos.2 (by positivity))
    -- radii
    have hrad : ∀ n, ∃ σ : ℝ, 0 < σ ∧ σ < ρ₀ / 4 ∧ C * (2 * σ) ^ p ≤ a n := by
      intro n
      have hlim : Tendsto (fun σ : ℝ => C * (2 * σ) ^ p) (𝓝[>] 0) (𝓝 (C * (2 * 0) ^ p)) := by
        refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
        exact continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hp.le)
      rw [mul_zero, Real.zero_rpow hp.ne', mul_zero] at hlim
      have e1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < a n by exact_mod_cast ha0 n))
      have e2 : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ∈ Ioo 0 (ρ₀ / 4) := Ioo_mem_nhdsGT (by positivity)
      obtain ⟨σ, h4, h5⟩ := (e1.and e2).exists
      exact ⟨σ, h5.1, h5.2, h4.le⟩
    choose σ hσ0 hσ1 hσ2 using hrad
    have hfin : ∀ n, ediam (t n) ≠ ⊤ := fun n => ((h2 n).trans_lt ENNReal.ofReal_lt_top).ne
    have hdm : ∀ n, (ediam (t n)).toReal ≤ ρ₀ / 8 := fun n => ENNReal.toReal_le_of_le_ofReal (by positivity) (h2 n)
    -- the events of the cover
    have hone : ∀ n, gffLaw U 0 {h | ∃ w ∈ F ∩ t n, ∀ ρ : ℝ, 0 < ρ → h ∈ Ev M w ρ} ≤
        ENNReal.ofReal (C * 4 ^ p) * (⨆ _ : (t n).Nonempty, ediam (t n) ^ p) + a n := by
      intro n
      by_cases hne : (F ∩ t n).Nonempty
      · obtain ⟨x, hxF, hxt⟩ := hne
        set D := (ediam (t n)).toReal with hD
        have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
        have hsub : {h | ∃ w ∈ F ∩ t n, ∀ ρ : ℝ, 0 < ρ → h ∈ Ev M w ρ} ⊆ Ev M x (D + σ n) := by
          rintro h ⟨w, ⟨-, hwt⟩, hw⟩
          obtain ⟨K, k1, k2, k3⟩ := hw (σ n) (hσ0 n)
          refine ⟨K, k1, k2, fun hd => k3 (hd.mono_right (closedBall_subset_closedBall' ?_))⟩
          have : dist w x ≤ D := by
            rw [dist_edist]
            exact ENNReal.toReal_mono (hfin n) (edist_le_ediam_of_mem hwt hxt)
          linarith
        refine (measure_mono hsub).trans ((hent x (hFs hxF) (D + σ n) ⟨by linarith [hσ0 n], by linarith [hσ1 n, hdm n]⟩).trans ?_)
        have hsup : (⨆ _ : (t n).Nonempty, ediam (t n) ^ p) = ENNReal.ofReal (D ^ p) := by
          rw [iSup_pos ⟨x, hxt⟩, hD, ← ENNReal.ofReal_rpow_of_nonneg hD0 hp.le, ENNReal.ofReal_toReal (hfin n)]
        rw [hsup, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal (p := a n), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total D (σ n) with hle | hle
        · have h6 : (D + σ n) ^ p ≤ (2 * σ n) ^ p := Real.rpow_le_rpow (by linarith [hσ0 n]) (by linarith) hp.le
          have h7 : 0 ≤ C * 4 ^ p * D ^ p := by positivity
          nlinarith [hσ2 n, mul_le_mul_of_nonneg_left h6 hC.le]
        · have h6 : (D + σ n) ^ p ≤ (4 * D) ^ p := Real.rpow_le_rpow (by linarith [hσ0 n]) (by linarith) hp.le
          rw [Real.mul_rpow (by norm_num) hD0] at h6
          have h7 : (0 : ℝ) ≤ a n := (a n).2
          nlinarith [mul_le_mul_of_nonneg_left h6 hC.le]
      · have : {h | ∃ w ∈ F ∩ t n, ∀ ρ : ℝ, 0 < ρ → h ∈ Ev M w ρ} = ∅ := by
          ext h
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨w, hw, -⟩
          exact hne ⟨w, hw⟩
        rw [this, measure_empty]
        exact zero_le
    have hcov : G M ⊆ ⋃ n, {h | ∃ w ∈ F ∩ t n, ∀ ρ : ℝ, 0 < ρ → h ∈ Ev M w ρ} := by
      rintro h ⟨w, hwF, hw⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (h1 hwF)
      exact mem_iUnion.2 ⟨n, w, ⟨hwF, hn⟩, hw⟩
    calc gffLaw U 0 (G M) ≤ ∑' n, _ := (measure_mono hcov).trans (measure_iUnion_le _)
      _ ≤ ∑' n, (ENNReal.ofReal (C * 4 ^ p) * (⨆ _ : (t n).Nonempty, ediam (t n) ^ p) + a n) := ENNReal.tsum_le_tsum hone
      _ = ENNReal.ofReal (C * 4 ^ p) * ∑' n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ p) + ∑' n, (a n : ℝ≥0∞) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ ha.le
          calc _ ≤ ENNReal.ofReal (C * 4 ^ p) * ((ε / 2 : ℝ≥0∞) / ENNReal.ofReal (C * 4 ^ p)) := mul_le_mul_right h3.le _
            _ = ε / 2 := ENNReal.mul_div_cancel hB0 hB
      _ = ε := ENNReal.add_halves _
  have hall : ∀ᵐ h ∂gffLaw U 0, ∀ M, h ∉ G M := ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (hG M)
  filter_upwards [hall, hP θ U hb hU z hz] with h h1 h2 hL
  obtain ⟨b, hbc, hb0, hbr, ⟨w, hw, hcl⟩, M, hM⟩ := h2 hL
  have hmem : ∀ (s : ℝ≥0) (K : Set ℂ), b '' Icc 0 s ⊆ K → b s ∈ K := fun s K hK => hK ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  have hwF : w ∈ F := by
    exact hF b ⟨hbc, hb0, hbr, M, fun s => (hM s).1⟩ w hw hcl
  refine h1 M ⟨w, hwF, fun ρ hρ => ?_⟩
  obtain ⟨s, hs⟩ := (hcl.frequently (ball_mem_nhds w hρ)).exists
  obtain ⟨-, K, k1, k2, k3⟩ := hM s
  exact ⟨K, k1, k2, fun hd => disjoint_left.1 hd (hmem s K k3) (ball_subset_closedBall hs)⟩

/-- **The capacities diverge.** -/
theorem diverge_of_steps (hE : EntryStep) (hP : PathStep) (hM : MeanStep) (hG : GeoStep) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U) (hb : Bornology.IsBounded (points U)) (hu : properMean U m)
    (hm : ∃ C, ∀ z ∈ points U, |m z| ≤ C) (z : ℂ) (γ : Ω → Ray) (hs : ordinarySample P (.proper U m) 2 z θ h γ) :
    ∀ᵐ x ∂P, Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop := by
  have h0 : properMean U 0 := ⟨hu.1, hu.2.1, hu.2.2.1, fun _ _ => InnerProductSpace.harmonicAt_const 0⟩
  have hz : z ∈ points U := hs.2.2.1
  have h1 := hM θ U m hb hu hm z hz (zero_low hE hP θ U hb h0 z hz)
  have h2 : HasLawOn P h (gffLaw U m) := by
    have := hs.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hu.2.1] at this
  rw [← h2.2] at h1
  filter_upwards [ae_of_ae_map h2.1 h1, hG P U m θ h hb hu z γ hs] with x h3 h4
  exact h4 h3

/-- **39.4 from the steps.** -/
theorem n39_4_of_steps (hE : EntryStep) (hP : PathStep) (hM : MeanStep) (hG : GeoStep) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U) (hb : Bornology.IsBounded (points U)) (hu : properMean U m)
    (hm : ∃ C, ∀ z ∈ points U, |m z| ≤ C) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ → Recovers P (fun x => geometries U z (γ x)) h := by
  refine ⟨fun z γ hs => diverge_of_steps hE hP hM hG P U m θ h hb hu hm z γ hs, fun z γ hd => ?_⟩
  obtain ⟨-, hl, hS⟩ := hd
  obtain ⟨-, h1, -, h2, h3⟩ := id hS
  refine (N26_3Fin.n26_3_of N21_2Fin.n21_2 N22_1Fin.n22_1_of (N26_1Fin.n26_1_of N21_2Fin.n21_2) (.proper U m) 2 P z θ h γ hl hS).1 (Or.inr ?_)
  exact ae_all_iff.2 fun i => diverge_of_steps hE hP hM hG P U m θ h hb hu hm (z i) (fun x => γ x i) ⟨h1, h2, h3 i⟩

end IGBlueprint.Lib.N39_4Fin
