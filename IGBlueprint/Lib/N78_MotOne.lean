import IGBlueprint.Lib.N78_MotGen
import InteractingSLE.Spec.Ito.ExhaustMart
import InteractingSLE.Spec.Coupling.AnnounceLifetime
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.WangWu.CouplingMainZ
import QuantumZipper.Proofs.Thm11.AddendumAreaBound

/-!
# Node 78.1, `ContThinStep`: the one-point estimate

`one_point`: for every line of parameter less than `4` with any force points and weights, the probability that the conformal radius seen from `z` ever falls
below `δ Im z` is at most `C δ ^ a`, with `a` and `C` which do not depend on `z` (`N78_MotGen.gen_F` and Markov's inequality).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex InteractingSLE InteractingSLE.Ito QuantumZipper QuantumZipper.FwdClock
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mot

variable {nL nR : ℕ} {κ : ℝ}

/-- The conformal radius decreases along the driver. -/
theorem anti_lcr {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) {z : ℂ} (hz : 0 < z.im)
    (hs : ∃ v, IsForwardSol (rpath w) z T v) {t : ℝ≥0} (h : t ≤ T) : fwdLogCR (rpath w) T z ≤ fwdLogCR (rpath w) t z := by
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc : Continuous (frozenDrive w T) := continuous_frozenDrive_of_lt hw (by simpa using hT)
  have he : EqOn (rpath w) (frozenDrive w T) (Icc 0 (T : ℝ)) := fun r hr => (frozenDrive_eq hr).symm
  have hs' : ∃ v, IsForwardSol (frozenDrive w T) z T v := hs.imp fun v hv => (isForwardSol_iff_of_eqOn he v).1 hv
  have h1 : ∀ s ∈ Icc (0 : ℝ) T, fwdLogCR (rpath w) s z = fwdLogCR (frozenDrive w T) s z := fun s hs => by
    unfold fwdLogCR
    rw [fwdMap_congr_of_eqOn_of_le he hs.2, logDerivFwd_congr_of_eqOn he hs.1 hs.2]
  have htT : (t : ℝ) ≤ T := by exact_mod_cast h
  rw [h1 T ⟨hT0, le_rfl⟩, h1 t ⟨t.coe_nonneg, htT⟩]
  exact Thm11Area.antitoneOn_fwdLogCR hc hz hs' ⟨t.coe_nonneg, htT⟩ ⟨hT0, le_rfl⟩ htT

theorem lcr_coordAt (z : ℂ) (w : ℝ≥0 → ℝ) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) :
    lcr κ ((coordAt κ z w vL vR b t, b t) : Coord nL nR × ℝ) = fwdLogCR (rpath w) t z := by
  rw [lcr, coordF_coordAt]; rfl

theorem lcr_zero {z : ℂ} {w : ℝ≥0 → ℝ} (h0 : w 0 = 0) (hz : 0 < z.im) : fwdLogCR (rpath w) 0 z = Real.log z.im := by
  have h1 : fwdMap (rpath w) 0 z = z := by
    rw [WangWu.fwdMap_zero_eq_sub _ (fun h => by rw [h] at hz; simp at hz)]; simp [rpath, h0]
  simp [fwdLogCR, h1, logDerivFwd]

/-- **The drift along a path is almost everywhere nonpositive.** -/
theorem drift_path (h0 : 0 < κ) (h4 : κ < 4) {a : ℝ} (ha : 0 ≤ a) {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (ha' : 4 * a * top ρL ρR ≤ min (4 - κ) (κ / 2))
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {T : ℝ≥0} {z : ℂ}
    (hP : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ) (hT : (T : ℝ≥0∞) < ζ) (hz : 0 < z.im) (hsol : ∃ u, IsForwardSol (rpath w) z T u) :
    ∫ s in (0 : ℝ)..T, itoGen (F κ a ρL ρR) (coordAt κ z w vL vR b s.toNNReal, b s.toNNReal) (densityAt z ρL ρR w vL vR s) ≤ 0 := by
  obtain ⟨-, -, -, -, -, -, -, hLw, hwR, -, -, -, -, -, -, hcolL, hcolR, -⟩ := id hP
  have hL : ∀ i, ∀ᵐ s : ℝ, ¬ (0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vL i s.toNNReal) := fun i => measure_eq_zero_iff_ae_notMem.1 (hcolL i)
  have hR : ∀ i, ∀ᵐ s : ℝ, ¬ (0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vR i s.toNNReal) := fun i => measure_eq_zero_iff_ae_notMem.1 (hcolR i)
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  refine integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
  filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s hsL hsR hs
  have hs0 : 0 ≤ s := hs.1.le
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
  have hsζ : (s.toNNReal : ℝ≥0∞) < ζ := lt_of_le_of_lt (by exact_mod_cast hsT) hT
  have hmem := mem_obsRegion_coordAt (κ := κ) hP hT hz hsol hsT
  have hdens : densityAt z ρL ρR w vL vR s = coordDensity ρL ρR (fun i => vL i s.toNNReal - w s.toNNReal) (fun i => vR i s.toNNReal - w s.toNNReal)
      (coordF κ ((coordAt κ z w vL vR b s.toNNReal, b s.toNNReal) : Coord nL nR × ℝ)) := by
    rw [coordF_coordAt, Real.coe_toNNReal _ hs0]; rfl
  rw [hdens]
  refine gen_F h0 h4 ha ρL ρR ha' hmem (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [coordF_coordAt]; rfl
  · rw [coordF_coordAt]; rfl
  · exact sub_neg.2 (lt_of_le_of_ne (hLw _ hsζ i) fun h => hsL i ⟨hs0, hsζ, h.symm⟩)
  · exact sub_pos.2 (lt_of_le_of_ne (hwR _ hsζ i) fun h => hsR i ⟨hs0, hsζ, h⟩)

/-- A bound for all late events is a bound for the event that they hold for all late times. -/
theorem ev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω} {c : ℝ≥0∞} (h : ∀ n, P (E n) ≤ c) : P {ω | ∀ᶠ n in atTop, ω ∈ E n} ≤ c := by
  have e : {ω | ∀ᶠ n in atTop, ω ∈ E n} = ⋃ N : ℕ, ⋂ n ≥ N, E n := by
    ext ω; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  have hm : Monotone fun N : ℕ => ⋂ n ≥ N, E n := fun N N' hN => biInter_subset_biInter_left fun n hn => le_trans hN hn
  rw [e, hm.measure_iUnion]
  exact iSup_le fun N => (measure_mono (biInter_subset_of_mem (le_refl N))).trans (h N)

/-- The exponent. -/
def expo (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ := min (4 - κ) (κ / 2) / (4 * top ρL ρR)

theorem expo_pos (h0 : 0 < κ) (h4 : κ < 4) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : 0 < expo κ ρL ρR :=
  div_pos (lt_min (by linarith) (by linarith)) (by linarith [top_pos ρL ρR])

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **The one-point estimate.** -/
theorem one_point (h0 : 0 < κ) (h4 : κ < 4) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) {z : ℂ} (hz : 0 < z.im) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω ∧ (∃ v, IsForwardSol (rpath (W · ω)) z t v) ∧ fwdLogCR (rpath (W · ω)) t z ≤ Real.log (δ * z.im)} ≤
      ENNReal.ofReal (top ρL ρR * δ ^ expo κ ρL ρR) := by
  set a := expo κ ρL ρR with ha
  have ha0 : 0 < a := expo_pos h0 h4 ρL ρR
  have ht0 : 0 < top ρL ρR := by linarith [top_pos ρL ρR]
  have ha' : 4 * a * top ρL ρR ≤ min (4 - κ) (κ / 2) := by rw [ha, expo]; exact le_of_eq (by field_simp)
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := Coupling.exists_isAnnouncingSeq hE h0 hseed
  obtain ⟨ρ, -, -, hmono, hprot, hex, hM⟩ := exists_localizing_coordObs hE hz hS1 hS2 hS3
  have hF : ContDiffOn ℝ 3 (F κ a ρL ρR) (obsRegion κ) := fun p hp => ((cd_E a hp).mul (cd_G ρL ρR hp)).contDiffWithinAt
  set E : ℕ → Set Ω := fun n => {ω | fwdLogCR (rpath (W · ω)) (min (n : ℝ≥0) (ρ n ω) : ℝ≥0) z ≤ Real.log (δ * z.im)} with hEd
  -- the estimate at the times of the sequence
  have hn : ∀ n, P (E n) ≤ ENNReal.ofReal (top ρL ρR * δ ^ a) := fun n => by
    obtain ⟨M, hMm, hMe⟩ := hM n _ hF
    have hge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.exp (-a * fwdLogCR (rpath (W · ω)) (min t (ρ n ω) : ℝ≥0) z) ≤ M t ω := by
      filter_upwards [hMe, hprot n, hE.2.2.2.2] with ω h1 h2 h3 t
      have hT : ((min t (ρ n ω) : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) h2.1
      have hs : ∃ v, IsForwardSol (rpath (W · ω)) z (min t (ρ n ω) : ℝ≥0) v :=
        h2.2.imp fun v hv => isForwardSol_of_le hv (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right _ _)
      have h4' := drift_path h0 h4 ha0.le ha' h3 hT hz hs
      have hG := (G_mem ρL ρR (mem_obsRegion_coordAt (κ := κ) h3 hT hz hs le_rfl)).1
      rw [h1 t]
      refine le_trans ?_ (le_sub_self_iff _ |>.2 h4')
      unfold F coordProc
      rw [lcr_coordAt]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hG
    have h00 : ∫ ω, M 0 ω ∂P ≤ top ρL ρR * z.im ^ (-a) := by
      have h1 : ∀ᵐ ω ∂P, M 0 ω ≤ top ρL ρR * z.im ^ (-a) := by
        filter_upwards [hMe, hprot n, hE.2.2.2.2] with ω h1 h2 h3
        have hT : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by simp) h2.1
        have hs : ∃ v, IsForwardSol (rpath (W · ω)) z (0 : ℝ≥0) v :=
          h2.2.imp fun v hv => isForwardSol_of_le hv (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
        have hG := (G_mem ρL ρR (mem_obsRegion_coordAt (κ := κ) h3 hT hz hs le_rfl)).2
        rw [h1 0]
        simp only [zero_le, min_eq_left, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
        unfold F coordProc
        rw [lcr_coordAt, NNReal.coe_zero, lcr_zero h3.1 hz, Real.rpow_def_of_pos hz, mul_comm (top ρL ρR), mul_comm (Real.log z.im)]
        exact mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      have h2 := integral_mono_ae (hMm.integrable 0) (integrable_const (top ρL ρR * z.im ^ (-a))) h1
      simpa using h2
    have hconst : ∫ ω, M n ω ∂P = ∫ ω, M 0 ω ∂P := by
      have := hMm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
      simpa using this.symm
    have hsub : E n ≤ᵐ[P] {ω | (δ * z.im) ^ (-a) ≤ M n ω} := by
      filter_upwards [hge] with ω h1 h2
      have h2 : fwdLogCR (rpath (W · ω)) (min (n : ℝ≥0) (ρ n ω) : ℝ≥0) z ≤ Real.log (δ * z.im) := h2
      refine le_trans ?_ (h1 n)
      rw [Real.rpow_def_of_pos (mul_pos hδ hz), Real.exp_le_exp]
      nlinarith
    have hnn : 0 ≤ᵐ[P] M n := hge.mono fun ω h => (Real.exp_pos _).le.trans (h n)
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn (hMm.integrable n) ((δ * z.im) ^ (-a))
    have hp1 : 0 < (δ * z.im) ^ (-a) := Real.rpow_pos_of_pos (mul_pos hδ hz) _
    refine (measure_mono_ae hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_le_mul_iff_right₀ hp1]
    refine hmk.trans ((hconst.trans_le h00).trans (le_of_eq ?_))
    rw [Real.mul_rpow hδ.le hz.le, Real.rpow_neg hδ.le]
    have := (Real.rpow_pos_of_pos hδ a).ne'
    field_simp
  -- the exhaustion
  have hsub : {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω ∧ (∃ v, IsForwardSol (rpath (W · ω)) z t v) ∧ fwdLogCR (rpath (W · ω)) t z ≤ Real.log (δ * z.im)}
      ≤ᵐ[P] {ω | ∀ᶠ n in atTop, ω ∈ E n} := by
    filter_upwards [hS4, hex, ae_all_iff.2 hprot, hE.2.2.2.2] with ω h1 h2 h3 h5 ⟨t, ht, hs, hl⟩
    obtain ⟨j, hj⟩ := h1 t ht
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [h2 j t hj hs, eventually_ge_atTop N] with n hn hnN
    have hT : ((min (n : ℝ≥0) (ρ n ω) : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) (h3 n).1
    have hs' : ∃ v, IsForwardSol (rpath (W · ω)) z (min (n : ℝ≥0) (ρ n ω) : ℝ≥0) v :=
      (h3 n).2.imp fun v hv => isForwardSol_of_le hv (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right _ _)
    exact (anti_lcr h5.2.2.2.1 hT hz hs' (le_min (hN.trans (by exact_mod_cast hnN)) hn)).trans hl
  refine (measure_mono_ae hsub).trans ?_
  exact ev_le hn

end IGBlueprint.Lib.N78_Mot
