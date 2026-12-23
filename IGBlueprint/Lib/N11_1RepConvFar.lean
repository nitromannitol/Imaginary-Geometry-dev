import IGBlueprint.Lib.N11_1RepConvCalm
import QuantumZipper.Proofs.Loewner.CoreArc3b

/-! # Node 11.1, `Conv`, part (5): the active means near infinity -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap logDerivFwd)

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N4_1Diff (activeMean)

theorem arg_far {f z : ℂ} {p m D ε : ℝ} (hf : 0 < f.im) (hz : 0 < z.im) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h1 : ‖f - z‖ ≤ D) (hp : |p| ≤ D) (hm : |m| ≤ D) (hR : 3 * D / ε + D < ‖z‖) :
    |(f - (p : ℝ)).arg - (z - (m : ℝ)).arg| ≤ 3 / 2 * ε := by
  have h2 : 0 < (z - (m : ℝ)).im := by simpa using hz
  have h3 : 0 < (f - (p : ℝ)).im := by simpa using hf
  have h4 : z - (m : ℝ) ≠ 0 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  have h5 : 3 * D / ε ≤ ‖z - (m : ℝ)‖ := by
    have := norm_sub_norm_le z (m : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  set q := (f - (p : ℝ)) / (z - (m : ℝ)) with hq
  have h6 : ‖q - 1‖ ≤ ε := by
    rw [hq, div_sub_one h4, norm_div, div_le_iff₀ (norm_pos_iff.2 h4)]
    have h7 : ‖f - (p : ℝ) - (z - (m : ℝ))‖ ≤ 3 * D := by
      calc ‖f - (p : ℝ) - (z - (m : ℝ))‖ = ‖(f - z) - (p : ℝ) + (m : ℝ)‖ := by congr 1; ring
        _ ≤ ‖f - z‖ + ‖((p : ℝ) : ℂ)‖ + ‖((m : ℝ) : ℂ)‖ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ 3 * D := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    rw [div_le_iff₀ hε] at h5
    linarith
  have h8 : f - (p : ℝ) = (z - (m : ℝ)) * q := by rw [hq]; field_simp
  rw [h8] at h3 ⊢
  exact arg_mul_close h2 hε1 h6 h3

theorem img_bdd {W : ℝ → ℝ} (hW : Continuous W) (m S : ℝ) : ∃ D, ∀ s ∈ Icc (0 : ℝ) S, |rightImg W m s - W s| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn
    (((continuousOn_rightImg hW m).mono fun s hs => hs.1).sub hW.continuousOn)
  exact ⟨D, fun s hs => by have := hD s hs; rwa [Real.norm_eq_abs] at this⟩

theorem close_far (w : Word) {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) {S : ℝ} (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z ∈ QuantumZipper.H, R < ‖z‖ → ∀ s ∈ Icc 0 S, z ∉ fwdHull W s → Close w W s z ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn hW.continuousOn
  have hL : ∀ i, ∃ D, ∀ s ∈ Icc (0 : ℝ) S, |rightImg (fun s => -W s) (-w.xL i) s - -W s| ≤ D := fun i =>
    img_bdd hW.neg (-w.xL i) S
  choose DL hDL using hL
  choose DR hDR using fun j => img_bdd hW (w.xR j) S
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hS⟩)
  set D := 24 * M + 8 * Real.sqrt S + (∑ i, |DL i| + ∑ i, |w.xL i|) + (∑ j, |DR j| + ∑ j, |w.xR j|) + 1 with hDdef
  have hD0 : 1 ≤ D := by
    have : 0 ≤ 24 * M + 8 * Real.sqrt S + (∑ i, |DL i| + ∑ i, |w.xL i|) + (∑ j, |DR j| + ∑ j, |w.xR j|) := by positivity
    linarith
  have hs1 : ∀ {n : ℕ} (c : Fin n → ℝ) (i : Fin n), |c i| ≤ ∑ i, |c i| := fun c i =>
    Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hp1 : 0 ≤ 24 * M + 8 * Real.sqrt S := by positivity
  have hp2 : 0 ≤ ∑ i, |DL i| := by positivity
  have hp3 : 0 ≤ ∑ i, |w.xL i| := by positivity
  have hp4 : 0 ≤ ∑ i, |DR i| := by positivity
  have hp5 : 0 ≤ ∑ i, |w.xR i| := by positivity
  set θ := min (1 / 2) (ε / 2)
  have hθ : 0 < θ := lt_min (by norm_num) (half_pos hε)
  have hθ2 : 3 / 2 * θ ≤ ε := by have : θ ≤ ε / 2 := min_le_right _ _; linarith
  refine ⟨max (3 * D / θ + D) (max (2 * D) (8 * S / ε)), fun z hz hR s hs hzs => ?_⟩
  have hR1 := (le_max_left _ _).trans_lt hR
  have hR2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR
  have hR3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR
  have hnear : ∀ u ∈ Icc 0 s, ‖fwdMap W u z - z‖ ≤ D := fun u hu => by
    have hzu : z ∈ QuantumZipper.H \ fwdHull W u := ⟨hz, fun h => hzs ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hu.2)⟩⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [Exist.StagedLaw.fwdMap_zero_time h0, sub_self, norm_zero]; linarith
    · have h1 := QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hW h0 hu0 (M := M)
        (fun t ht => by rw [← Real.norm_eq_abs]; exact hM t ⟨ht.1, ht.2.trans (hu.2.trans hs.2)⟩) hzu
      have := Real.sqrt_le_sqrt (hu.2.trans hs.2)
      linarith
  have hF := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs.1 ⟨hz, hzs⟩
  have key : ∀ p m : ℝ, |p| ≤ D → |m| ≤ D → |(fwdMap W s z - (p : ℝ)).arg - (z - (m : ℝ)).arg| ≤ ε := fun p m hp hm =>
    (arg_far hF hz hθ (min_le_left _ _) (hnear s ⟨hs.1, le_rfl⟩) hp hm hR1).trans hθ2
  refine ⟨?_, fun i => key _ _ ?_ ?_, fun j => key _ _ ?_ ?_, ?_⟩
  · simpa using key 0 0 (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith)
  · have h1 := (hDL i s hs).trans (le_abs_self _)
    have h2 := hs1 DL i
    rw [show -rightImg (fun s => -W s) (-w.xL i) s - W s = -(rightImg (fun s => -W s) (-w.xL i) s - -W s) by ring, abs_neg]
    linarith
  · linarith [hs1 w.xL i]
  · linarith [(hDR j s hs).trans (le_abs_self _), hs1 DR j]
  · linarith [hs1 w.xR j]
  · have hz0 : 0 < ‖z‖ := by linarith
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have h1 : ‖logDerivFwd W s z‖ ≤ 8 / ‖z‖ ^ 2 * |s - 0| := by
      rw [logDerivFwd, norm_neg]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le hs.1] at hu
      have h2 : ‖z‖ / 2 ≤ ‖fwdMap W u z‖ := by
        have h3 := norm_sub_norm_le z (fwdMap W u z)
        have h4 := hnear u ⟨hu.1.le, hu.2⟩
        rw [norm_sub_rev] at h4
        linarith
      have h5 : 0 < ‖fwdMap W u z‖ := (half_pos hz0).trans_le h2
      rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (Complex.abs_im_le_norm _).trans (h1.trans ?_)
    rw [sub_zero, abs_of_nonneg hs.1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hR3
    have : ‖z‖ * ε ≤ ε * ‖z‖ ^ 2 := by nlinarith
    linarith [hs.2]

theorem far : Far := by
  intro k w a T hk hw ha hT hTl hp ε hε
  obtain ⟨C, hC, h⟩ := mean_close k w hw.1
  have hT1 : T ≠ ⊤ := fun e => hp ((pole_mem_cut ha hTl).2 e)
  obtain ⟨R, hR⟩ := close_far w (driver_cont ha) (driver_zero ha) T.toReal_nonneg (div_pos hε hC)
  have h1 : ∀ᶠ z in cocompact ℂ, R < ‖z‖ := (tendsto_norm_cocompact_atTop).eventually_gt_atTop R
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right (mem_principal_self _)] with z hz hzo s hs hzs
  have h2 : (s : ℝ) ∈ Icc 0 T.toReal := ⟨s.coe_nonneg, by
    have := ENNReal.toReal_mono hT1 hs.le
    simpa using this⟩
  have := h a s z _ ha (hs.trans_le hTl) hzo.1 hzs (hR z hzo.1 hz s h2 hzs)
  rwa [mul_div_cancel₀ _ hC.ne'] at this

end IGBlueprint.Lib.N11_1Rep
