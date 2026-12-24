import IGBlueprint.Lib.N78_MopGen
import IGBlueprint.Lib.N78_MotOne
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 78.1, the uniform one-point estimate: the conformal radius

`one_point'`: the estimate of `N78_MotOne.one_point`, with an exponent and a constant which depend only on the parameter and on a bound `M` of the cumulative
weights. The number of force points, their places and how near a cumulative weight is to `-2` do not enter. Force points which start at the same place stay
together (`sides_mono`), so only sums over whole places are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex InteractingSLE InteractingSLE.Ito QuantumZipper QuantumZipper.FwdClock
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mop

open IGBlueprint.Lib.N78_Mot

variable {nL nR : ℕ} {κ : ℝ}

/-- The bound for the function `G`. -/
def Tp (M : ℝ) : ℝ := 2 + π * M

theorem Tp_pos {M : ℝ} (hM : 0 ≤ M) : 0 < Tp M := by unfold Tp; positivity

theorem top_fst {M : ℝ} (hM : 0 ≤ M) : top (fst M nL) (fst M nR) ≤ Tp M := by
  have h1 := mul_le_mul_of_nonneg_left (sum_fst_le (M := M) nL) Real.pi_pos.le
  have h2 := mul_le_mul_of_nonneg_left (sum_fst_le (M := M) nR) Real.pi_pos.le
  rw [abs_of_nonneg hM] at h1 h2
  unfold top base Tp
  linarith

/-- The exponent. -/
def ex (κ M : ℝ) : ℝ := min (4 - κ) (κ / 2) / (4 * Tp M)

theorem ex_pos (h0 : 0 < κ) (h4 : κ < 4) {M : ℝ} (hM : 0 ≤ M) : 0 < ex κ M :=
  div_pos (lt_min (by linarith) (by linarith)) (by linarith [Tp_pos hM])

/-- **The order of the force points along the path is the order of their places**, also for points at the same place. -/
theorem sides_mono {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {t : ℝ≥0} (hP : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ) (ht : (t : ℝ≥0∞) < ζ) :
    (∀ i j, xL j ≤ xL i → vL j t ≤ vL i t) ∧ ∀ i j, xR i ≤ xR j → vR i t ≤ vR j t := by
  have ht' : ENNReal.ofReal (t : ℝ) < ζ := by simpa using ht
  have hz : ((0 : ℝ≥0) : ℝ≥0∞) < ζ := lt_of_le_of_lt (by simp) ht
  obtain ⟨-, hL0, hR0, -, -, -, haL, -, -, hmR, -⟩ := id hP
  constructor
  · intro i j hij
    rcases le_total i j with h | h
    · exact haL t ht h
    · have h1 : xL i ≤ xL j := by have := haL 0 hz h; simpa only [hL0] using this
      have e : xL i = xL j := le_antisymm h1 hij
      rw [Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hP ht' le_rfl i, Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hP ht' le_rfl j, e]
  · intro i j hij
    rcases le_total i j with h | h
    · exact hmR t ht h
    · have h1 : xR j ≤ xR i := by have := hmR 0 hz h; simpa only [hR0] using this
      have e : xR i = xR j := le_antisymm hij h1
      rw [Sec7.SideHeight.vR_eq_rightImg_frozenDrive hP ht' le_rfl i, Sec7.SideHeight.vR_eq_rightImg_frozenDrive hP ht' le_rfl j, e]

/-- **The drift along a path is almost everywhere nonpositive.** -/
theorem drift_path' (h0 : 0 < κ) (h4 : κ < 4) {a : ℝ} (ha : 0 ≤ a) {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha' : 4 * a * Tp M ≤ min (4 - κ) (κ / 2))
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {T : ℝ≥0} {z : ℂ}
    (hP : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ) (ho : IsOrderedForceWord xL xR) (hcL : ∀ r, |∑ i, if |xL i| ≤ r then ρL i else 0| ≤ M)
    (hcR : ∀ r, |∑ i, if |xR i| ≤ r then ρR i else 0| ≤ M) (hT : (T : ℝ≥0∞) < ζ) (hz : 0 < z.im) (hsol : ∃ u, IsForwardSol (rpath w) z T u) :
    ∫ s in (0 : ℝ)..T, itoGen (F κ a (fst M nL) (fst M nR)) (coordAt κ z w vL vR b s.toNNReal, b s.toNNReal) (densityAt z ρL ρR w vL vR s) ≤ 0 := by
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
  have hnL : ∀ i, vL i s.toNNReal - w s.toNNReal < 0 := fun i => sub_neg.2 (lt_of_le_of_ne (hLw _ hsζ i) fun h => hsL i ⟨hs0, hsζ, h.symm⟩)
  have hnR : ∀ i, 0 < vR i s.toNNReal - w s.toNNReal := fun i => sub_pos.2 (lt_of_le_of_ne (hwR _ hsζ i) fun h => hsR i ⟨hs0, hsζ, h⟩)
  have h4a : 4 * a * top (fst M nL) (fst M nR) ≤ min (4 - κ) (κ / 2) := (mul_le_mul_of_nonneg_left (top_fst hM) (by positivity)).trans ha'
  refine gen_F' h0 h4 ha (fst M nL) (fst M nR) ρL ρR h4a hmem (fun i => ?_) (fun i => ?_) hnL hnR ?_
  · rw [coordF_coordAt]; rfl
  · rw [coordF_coordAt]; rfl
  · have h1 := drift_le (ρ := ρL) (a := fun i => -(vL i s.toNNReal - w s.toNNReal)) (x := fun i => |xL i|) hM (fun i => neg_pos.2 (hnL i))
      (fun i j hij => by
        have := (sides_mono hP hsζ).1 i j (by rwa [abs_of_nonpos (ho.2.1 i), abs_of_nonpos (ho.2.1 j), neg_le_neg_iff] at hij)
        linarith) (fun i j hij => by
        rw [abs_of_nonpos (ho.2.1 i), abs_of_nonpos (ho.2.1 j)]; exact neg_le_neg (ho.1 hij)) hcL
    have h2 := drift_le (ρ := ρR) (a := fun i => vR i s.toNNReal - w s.toNNReal) (x := fun i => |xR i|) hM hnR
      (fun i j hij => by
        have := (sides_mono hP hsζ).2 i j (by rwa [abs_of_nonneg (ho.2.2.2 i), abs_of_nonneg (ho.2.2.2 j)] at hij)
        linarith) (fun i j hij => by
        rw [abs_of_nonneg (ho.2.2.2 i), abs_of_nonneg (ho.2.2.2 j)]; exact ho.2.2.1 hij) hcR
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [abs_of_neg (hnL i)]
    · simp only [div_neg, Finset.sum_neg_distrib, abs_neg]
      refine h2.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [abs_of_pos (hnR i)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **The one-point estimate.** -/
theorem one_point' (h0 : 0 < κ) (h4 : κ < 4) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {M : ℝ} (hM0 : 0 ≤ M) (ho : IsOrderedForceWord xL xR)
    (hcL : ∀ r, |∑ i, if |xL i| ≤ r then ρL i else 0| ≤ M) (hcR : ∀ r, |∑ i, if |xR i| ≤ r then ρR i else 0| ≤ M)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) {z : ℂ} (hz : 0 < z.im) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω ∧ (∃ v, IsForwardSol (rpath (W · ω)) z t v) ∧ fwdLogCR (rpath (W · ω)) t z ≤ Real.log (δ * z.im)} ≤
      ENNReal.ofReal (Tp M * δ ^ ex κ M) := by
  set a := ex κ M with ha
  have ha0 : 0 < a := ex_pos h0 h4 hM0
  have ht0 : 0 < Tp M := Tp_pos hM0
  have ha' : 4 * a * Tp M ≤ min (4 - κ) (κ / 2) := by rw [ha, ex]; exact le_of_eq (by field_simp)
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := Coupling.exists_isAnnouncingSeq hE h0 hseed
  obtain ⟨ρ, -, -, hmono, hprot, hex, hM⟩ := exists_localizing_coordObs hE hz hS1 hS2 hS3
  have hF : ContDiffOn ℝ 3 (F κ a (fst M nL) (fst M nR)) (obsRegion κ) := fun p hp => ((cd_E a hp).mul (cd_G (fst M nL) (fst M nR) hp)).contDiffWithinAt
  set E : ℕ → Set Ω := fun n => {ω | fwdLogCR (rpath (W · ω)) (min (n : ℝ≥0) (ρ n ω) : ℝ≥0) z ≤ Real.log (δ * z.im)} with hEd
  -- the estimate at the times of the sequence
  have hn : ∀ n, P (E n) ≤ ENNReal.ofReal (Tp M * δ ^ a) := fun n => by
    obtain ⟨Z, hMm, hMe⟩ := hM n _ hF
    have hge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.exp (-a * fwdLogCR (rpath (W · ω)) (min t (ρ n ω) : ℝ≥0) z) ≤ Z t ω := by
      filter_upwards [hMe, hprot n, hE.2.2.2.2] with ω h1 h2 h3 t
      have hT : ((min t (ρ n ω) : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) h2.1
      have hs : ∃ v, IsForwardSol (rpath (W · ω)) z (min t (ρ n ω) : ℝ≥0) v :=
        h2.2.imp fun v hv => isForwardSol_of_le hv (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right _ _)
      have h4' := drift_path' h0 h4 ha0.le hM0 ha' h3 ho hcL hcR hT hz hs
      have hG := (G_mem (fst M nL) (fst M nR) (mem_obsRegion_coordAt (κ := κ) h3 hT hz hs le_rfl)).1
      rw [h1 t]
      refine le_trans ?_ (le_sub_self_iff _ |>.2 h4')
      unfold F coordProc
      rw [lcr_coordAt]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hG
    have h00 : ∫ ω, Z 0 ω ∂P ≤ Tp M * z.im ^ (-a) := by
      have h1 : ∀ᵐ ω ∂P, Z 0 ω ≤ Tp M * z.im ^ (-a) := by
        filter_upwards [hMe, hprot n, hE.2.2.2.2] with ω h1 h2 h3
        have hT : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by simp) h2.1
        have hs : ∃ v, IsForwardSol (rpath (W · ω)) z (0 : ℝ≥0) v :=
          h2.2.imp fun v hv => isForwardSol_of_le hv (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
        have hG := (G_mem (fst M nL) (fst M nR) (mem_obsRegion_coordAt (κ := κ) h3 hT hz hs le_rfl)).2.trans (top_fst hM0)
        rw [h1 0]
        simp only [zero_le, min_eq_left, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
        unfold F coordProc
        rw [lcr_coordAt, NNReal.coe_zero, lcr_zero h3.1 hz, Real.rpow_def_of_pos hz, mul_comm (Tp M), mul_comm (Real.log z.im)]
        exact mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      have h2 := integral_mono_ae (hMm.integrable 0) (integrable_const (Tp M * z.im ^ (-a))) h1
      simpa using h2
    have hconst : ∫ ω, Z n ω ∂P = ∫ ω, Z 0 ω ∂P := by
      have := hMm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
      simpa using this.symm
    have hsub : E n ≤ᵐ[P] {ω | (δ * z.im) ^ (-a) ≤ Z n ω} := by
      filter_upwards [hge] with ω h1 h2
      have h2 : fwdLogCR (rpath (W · ω)) (min (n : ℝ≥0) (ρ n ω) : ℝ≥0) z ≤ Real.log (δ * z.im) := h2
      refine le_trans ?_ (h1 n)
      rw [Real.rpow_def_of_pos (mul_pos hδ hz), Real.exp_le_exp]
      nlinarith
    have hnn : 0 ≤ᵐ[P] Z n := hge.mono fun ω h => (Real.exp_pos _).le.trans (h n)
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

end IGBlueprint.Lib.N78_Mop
