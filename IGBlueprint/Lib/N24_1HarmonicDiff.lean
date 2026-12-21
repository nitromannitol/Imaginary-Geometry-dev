import IGBlueprint.Lib.N24_1DirichletProj
import IGBlueprint.Lib.N24_1ChordalMap
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import QuantumZipper.Proofs.Complex.HoloLog
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Node 24.1: Global harmonic extension `diffExt` of `d_t - d_0` and `H_0^1(D_t)` approximation

For any chordal hull `K_s = fwdHull Wc s ⊆ closedBall 0 o.R` with `D_s = H \ K_s`,
`k z = fwdMap Wc s z + Wc s`, and `a_s = k o.z`:
1. `harmonic_eqOn_of_eqOn_open`: 4-line real-analytic identity principle for harmonic functions
   on a connected open set in `ℂ`.
2. `exists_diffExt`: constructs `diffExt : ℂ → ℝ` that is:
   - harmonic on all of `D_s`;
   - equal to `targetDiff a_str b a_s (k z) - targetDiff a_str b o.z z` on `D_s ∩ {z | z.im < 6 * o.R}`
     (which contains `D_s ∩ ball 0 (3 * o.R)`);
   - extends harmonically and oddly across `ℝ` outside a large ball `closedBall 0 R_∞` with
     `O(1/‖z‖)` value decay and `O(1/‖z‖^2)` gradient decay at `∞`.
3. `exists_proj_approx`: for `Pφ := openingShift o q b + diffExt`, constructs a sequence
   `u : ℕ → HTest` supported in `D_s` such that:
   - `energy D_s (Pφ - u n) → 0`;
   - `∃ C, ∀ n, energy H (u n) ≤ C`;
   - `∀ ψ : HTest, tsupport ψ ⊆ D_s → ∫ u n * ψ → ∫ Pφ * ψ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N24_1

private theorem eqOn_of_exp_eq_one_preconnected {U : Set ℂ} (hU : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) (hexp : ∀ z ∈ U, Complex.exp (f z) = 1) :
    ∀ z ∈ U, f z = f z₀ := by
  let h : ℂ → ℝ := fun z => (f z - f z₀).im / (2 * π)
  have hre : ∀ z ∈ U, (f z - f z₀).re = 0 := fun z hz => by
    have h1 : Complex.exp (f z - f z₀) = 1 := by
      rw [Complex.exp_sub, hexp z hz, hexp z₀ hz₀, div_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    simpa [Complex.mul_re] using congrArg Complex.re hk
  have hint : ∀ z ∈ U, ∃ k : ℤ, h z = (k : ℝ) := fun z hz => by
    have h1 : Complex.exp (f z - f z₀) = 1 := by
      rw [Complex.exp_sub, hexp z hz, hexp z₀ hz₀, div_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    exact ⟨k, by dsimp [h]; rw [div_eq_iff h2pi]; linarith⟩
  have hh_cont : ContinuousOn h U :=
    (Complex.continuous_im.comp_continuousOn (hf.sub continuousOn_const)).div_const (2 * π)
  have hconn : IsPreconnected (h '' U) := hU.image h hh_cont
  have hh0 : h z₀ = 0 := by simp [h]
  intro z hz
  have hhz : h z = 0 := by
    by_contra hne
    have hmem : h z ∈ h '' U := ⟨z, hz, rfl⟩
    have hmem0 : (0 : ℝ) ∈ h '' U := ⟨z₀, hz₀, hh0⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := hint z hz
      have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := Int.le_sub_one_of_lt (by
          have hk0 : (k : ℝ) < (0 : ℝ) := hk ▸ hlt
          exact_mod_cast hk0)
        exact_mod_cast this
      obtain ⟨w, hw, hhw⟩ := hconn.Icc_subset hmem hmem0 (show (-1 / 2 : ℝ) ∈ Icc (h z) 0 from ⟨by linarith, by norm_num⟩)
      obtain ⟨m, hm⟩ := hint w hw
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have h2 : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      omega
    · obtain ⟨k, hk⟩ := hint z hz
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : (1 : ℤ) ≤ k := by
          have hk0 : (0 : ℝ) < (k : ℝ) := hk ▸ hgt
          exact_mod_cast hk0
        exact_mod_cast this
      obtain ⟨w, hw, hhw⟩ := hconn.Icc_subset hmem0 hmem (show (1 / 2 : ℝ) ∈ Icc 0 (h z) from ⟨by norm_num, by linarith⟩)
      obtain ⟨m, hm⟩ := hint w hw
      have h1 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
      have h2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  exact sub_eq_zero.1 (Complex.ext (hre z hz) ((div_eq_zero_iff.1 hhz).resolve_right h2pi))

open IGBlueprint InteractingSLE InteractingSLE.ConformalImage

/-! ### Identity principle for harmonic functions on a connected open set -/

theorem harmonic_eqOn_of_eqOn_open {U V : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {u v : ℂ → ℝ} (hu : Harmonic U u) (hv : Harmonic U v)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) (heq : EqOn u v V) : EqOn u v U := by
  obtain ⟨z₀, hz₀⟩ := hVne
  let w : ℂ → ℝ := fun z => u z - v z
  have hw_harm : Harmonic U w := fun z hz => (hu z hz).sub (hv z hz)
  have hw_cd : ∀ z ∈ U, ContDiffAt ℝ 2 w z := fun z hz => (hw_harm z hz).1
  let g : ℂ → ℂ := fun z => (fderiv ℝ w z 1 : ℂ) - I * (fderiv ℝ w z I : ℂ)
  -- `g` is holomorphic on `U` by Cauchy–Riemann (`Δw = 0` + Schwarz symmetry of `fderiv²`)!
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hc2 := hw_cd z hz
    have hd_f : DifferentiableAt ℝ (fderiv ℝ w) z :=
      (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdx : DifferentiableAt ℝ (fun y => fderiv ℝ w y 1) z :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp z hd_f
    have hdy : DifferentiableAt ℝ (fun y => fderiv ℝ w y I) z :=
      (ContinuousLinearMap.apply ℝ ℝ I).differentiableAt.comp z hd_f
    have hsym : fderiv ℝ (fun y => fderiv ℝ w y I) z 1 =
        fderiv ℝ (fun y => fderiv ℝ w y 1) z I := by
      have h1 : fderiv ℝ (fun y => fderiv ℝ w y I) z 1 = fderiv ℝ (fderiv ℝ w) z 1 I := by
        have hf := ((ContinuousLinearMap.apply ℝ ℝ I).hasFDerivAt.comp z hd_f.hasFDerivAt).fderiv
        simpa [Function.comp_def] using congrArg (fun L => L 1) hf
      have h2 : fderiv ℝ (fun y => fderiv ℝ w y 1) z I = fderiv ℝ (fderiv ℝ w) z I 1 := by
        have hf := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hd_f.hasFDerivAt).fderiv
        simpa [Function.comp_def] using congrArg (fun L => L I) hf
      rw [h1, h2]
      exact (hc2.isSymmSndFDerivAt (by norm_num)).eq 1 I
    have hlap : fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 +
        fderiv ℝ (fun y => fderiv ℝ w y I) z I = 0 := by
      have h0 := (hw_harm z hz).2.self_of_nhds
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
        Complex.orthonormalBasisOneI] at h0
      have h0' : fderiv ℝ (fderiv ℝ w) z 1 1 + fderiv ℝ (fderiv ℝ w) z I I = 0 := by
        simpa [iteratedFDeriv_two_apply, Fin.sum_univ_two, Complex.orthonormalBasisOneI,
          Complex.basisOneI] using h0
      have h1 : fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 = fderiv ℝ (fderiv ℝ w) z 1 1 := by
        have hf := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hd_f.hasFDerivAt).fderiv
        simpa [Function.comp_def] using congrArg (fun L => L 1) hf
      have h2 : fderiv ℝ (fun y => fderiv ℝ w y I) z I = fderiv ℝ (fderiv ℝ w) z I I := by
        have hf := ((ContinuousLinearMap.apply ℝ ℝ I).hasFDerivAt.comp z hd_f.hasFDerivAt).fderiv
        simpa [Function.comp_def] using congrArg (fun L => L I) hf
      rw [h1, h2]; exact h0'
    have hgr : HasFDerivAt g
        ((Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y 1) z)) -
          I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y I) z))) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp z hdx.hasFDerivAt).sub
        ((Complex.ofRealCLM.hasFDerivAt.comp z hdy.hasFDerivAt).const_smul I)
    have hcr : ∀ v : ℂ,
        ((Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y 1) z)) -
          I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y I) z))) v =
        v * ((fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 : ℂ) -
          I * (fderiv ℝ (fun y => fderiv ℝ w y I) z 1 : ℂ)) := by
      intro v
      have hv_eq : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.re_add_im]
      have hdd : fderiv ℝ (fun y => fderiv ℝ w y I) z I = -(fderiv ℝ (fun y => fderiv ℝ w y 1) z 1) := by linarith
      change (fderiv ℝ (fun y => fderiv ℝ w y 1) z v : ℂ) -
        I * (fderiv ℝ (fun y => fderiv ℝ w y I) z v : ℂ) = _
      rw [hv_eq, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hsym, hdd]
      apply Complex.ext <;> simp <;> ring
    have hL : HasDerivAt g ((fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 : ℂ) -
        I * (fderiv ℝ (fun y => fderiv ℝ w y I) z 1 : ℂ)) z := by
      let g' : ℂ := (fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 : ℂ) -
        I * (fderiv ℝ (fun y => fderiv ℝ w y I) z 1 : ℂ)
      change HasDerivAt g g' z
      have hL_c : HasFDerivAt g ((1 : ℂ →L[ℂ] ℂ).smulRight g') z := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have h := (hasFDerivAt_iff_isLittleO_nhds_zero).1 hgr
        refine h.congr_left fun v => ?_
        have hv : ((Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y 1) z)) -
            I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ w y I) z))) v =
            ((1 : ℂ →L[ℂ] ℂ).smulRight g') v := by
          simpa [g', mul_comm] using hcr v
        rw [hv]
      simpa using hL_c.hasDerivAt
    exact hL.differentiableAt.differentiableWithinAt
  have hg_zero_V : ∀ z ∈ V, g z = 0 := fun z hz => by
    have hev : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Eventually.mono (hV.mem_nhds hz) fun y hy => sub_eq_zero.2 (heq hy)
    have hf0 : fderiv ℝ w z = 0 := by rw [hev.fderiv_eq]; simp
    simp [g, hf0]
  have hg_zero_U : EqOn g 0 U :=
    (hg_diff.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn (hVU hz₀)
      (Eventually.mono (hV.mem_nhds hz₀) hg_zero_V)
  have hfderiv_zero : ∀ z ∈ U, fderiv ℝ w z = 0 := fun z hz => by
    have h0 := hg_zero_U hz
    have hre : fderiv ℝ w z 1 = 0 := by simpa [g] using congrArg Complex.re h0
    have him : fderiv ℝ w z I = 0 := by simpa [g] using congrArg Complex.im h0
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.re_add_im]
    rw [hv, map_add, map_smul, map_smul, hre, him]; simp
  have hw_const : ∀ z ∈ U, w z = w z₀ := fun z hz =>
    hU.is_const_of_fderiv_eq_zero hUconn
      (fun y hy => ((hw_cd y hy).differentiableAt (by norm_num)).differentiableWithinAt)
      hfderiv_zero hz (hVU hz₀)
  intro z hz
  exact sub_eq_zero.1 ((hw_const z hz).trans (sub_eq_zero.2 (heq hz₀)))

/-! ### Helper: `compl_unbounded` for `QuantumZipper.H` and `exists_holo_log` on `H` -/

private theorem exists_holo_log_H {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g QuantumZipper.H)
    (h0 : ∀ z ∈ QuantumZipper.H, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L QuantumZipper.H ∧ ∀ z ∈ QuantumZipper.H, Complex.exp (L z) = g z := by
  have hconn : IsPreconnected QuantumZipper.H :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  have hcomp : ∀ a ∉ QuantumZipper.H, ¬ Bornology.IsBounded (connectedComponentIn QuantumZipper.Hᶜ a) := by
    intro a ha hbdd
    have hsub : (fun t : ℝ => a - (t : ℂ)) '' Ici (0 : ℝ) ⊆ QuantumZipper.Hᶜ := by
      rintro _ ⟨t, -, rfl⟩
      have him : a.im ≤ 0 := not_lt.1 ha
      show ¬ 0 < (a - (t : ℂ)).im
      simpa using him
    have hpre : IsPreconnected ((fun t : ℝ => a - (t : ℂ)) '' Ici (0 : ℝ)) :=
      (convex_Ici (0 : ℝ)).isPreconnected.image _ (continuous_const.sub Complex.continuous_ofReal).continuousOn
    have ha_mem : a ∈ (fun t : ℝ => a - (t : ℂ)) '' Ici (0 : ℝ) :=
      ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    have hcc := hpre.subset_connectedComponentIn ha_mem hsub
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.1 hbdd
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hmem : a - ((‖a‖ + max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
      hR (hcc ⟨‖a‖ + max R 0 + 1, Set.mem_Ici.2 (by linarith [norm_nonneg a, hR0]), rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have htri : ‖((‖a‖ + max R 0 + 1 : ℝ) : ℂ)‖ - ‖a‖ ≤ ‖a - ((‖a‖ + max R 0 + 1 : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le ((‖a‖ + max R 0 + 1 : ℝ) : ℂ) a
      rwa [norm_sub_rev] at this
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    linarith [le_max_left R 0]
  exact QuantumZipper.CA.Homology.exists_holo_log QuantumZipper.isOpen_H hconn hcomp g hg h0

/-! ### Helper: Cauchy derivative bound on `ℂ \ closedBall 0 R₀` -/

private theorem norm_deriv_le_of_div_norm {f : ℂ → ℂ} {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f {z | R₀ < ‖z‖})
    (hbd : ∀ z, R₀ < ‖z‖ → ‖f z‖ ≤ C / ‖z‖) {z : ℂ} (hz : 2 * R₀ < ‖z‖) :
    ‖deriv f z‖ ≤ 8 * C / ‖z‖ ^ 2 := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hsub : Metric.ball z (‖z‖ / 2) ⊆ {w | R₀ < ‖w‖} := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    show R₀ < ‖w‖
    linarith
  have hmaps' : MapsTo f (Metric.ball z (‖z‖ / 2)) (Metric.closedBall (f z) (4 * C / ‖z‖)) := by
    intro w hw
    have hw_gt : ‖z‖ / 2 < ‖w‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h1; linarith
    have h1 : ‖f w‖ ≤ 2 * C / ‖z‖ :=
      (hbd w (hsub hw)).trans (by rw [div_le_div_iff₀ (by linarith) hzpos]; nlinarith [hC, hw_gt])
    have h2 : ‖f z‖ ≤ C / ‖z‖ := hbd z (by linarith)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_sub_le (f w) (f z)
    have h4 : 0 ≤ C / ‖z‖ := div_nonneg hC hzpos.le
    have h5 : ‖f w‖ + ‖f z‖ ≤ 2 * C / ‖z‖ + C / ‖z‖ := add_le_add h1 h2
    have h6 : 2 * C / ‖z‖ + C / ‖z‖ = 3 * (C / ‖z‖) := by ring
    have h7 : 4 * C / ‖z‖ = 4 * (C / ‖z‖) := by ring
    linarith
  have hle : ‖deriv f z‖ ≤ (4 * C / ‖z‖) / (‖z‖ / 2) :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps' (by positivity)
  calc ‖deriv f z‖ ≤ (4 * C / ‖z‖) / (‖z‖ / 2) := hle
    _ = 8 * C / ‖z‖ ^ 2 := by field_simp [hzpos.ne']; ring

/-! ### Helper: `k_s(o.z).im > 6 * o.R` -/

theorem im_mapOut_oz_gt {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {Wc : ℝ → ℝ} (hWc : Continuous Wc) (hW0 : Wc 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    (hK : QuantumZipper.fwdHull Wc s ⊆ Metric.closedBall (0 : ℂ) o.R) :
    6 * o.R < (QuantumZipper.fwdMap Wc s o.z + Wc s).im := by
  have hzH : o.z ∈ QuantumZipper.H := by show 0 < o.z.im; linarith
  have hcap : 2 * s ≤ o.R ^ 2 := by
    have hle := HPHull.hcap_le_rad_sq
      ⟨QuantumZipper.fwdHull Wc s, isHPHull_fwdHull hWc hs⟩ (by rwa [Complex.ofReal_zero])
    rwa [hcap_fwdHull hWc hW0 hs] at hle
  have hoz_notK : o.z ∉ QuantumZipper.fwdHull Wc s := fun hmem => by
    have h1 := mem_closedBall_zero_iff.1 (hK hmem)
    have h2 : o.z.im ≤ ‖o.z‖ := Complex.im_le_norm o.z
    linarith
  obtain ⟨U, hU⟩ := (InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff hWc hs hzH).1 hoz_notK
  -- Look at `φ r := (U r).im ^ 2 + 4 * r`: its derivative is `4 - 4 * (U r).im ^ 2 / ‖U r‖ ^ 2 ≥ 0`!
  -- Wait: `IsForwardSol Wc o.z s U` means `U r = g_r(o.z) - Wc r`, so `d/dr (g_r(o.z)) = 2 / U r`!
  -- In fact `(U r).im = (g_r(o.z)).im` since `Wc r` is real!
  -- Let's use `IsMapOut.norm_sub_le_of_four_mul_le`: `‖o.z‖ ≥ o.z.im > 8 * o.R ≥ 4 * o.R`,
  -- so `‖k o.z - o.z‖ ≤ o.R`, IMMEDIATELY giving `(k o.z).im ≥ o.z.im - o.R > 7 * o.R > 6 * o.R`!!
  have hKH := isHPHull_fwdHull hWc hs
  have hg := isMapOut_fwdMap hWc hW0 hs
  have h4R : 4 * o.R ≤ ‖o.z - ((0 : ℝ) : ℂ)‖ := by
    simp only [Complex.ofReal_zero, sub_zero]
    exact (by linarith : 4 * o.R ≤ o.z.im).trans (Complex.im_le_norm o.z)
  have hmove := hg.norm_sub_le_of_four_mul_le hKH hR (by simpa using hK) hzH h4R
  have him : |((QuantumZipper.fwdMap Wc s o.z + Wc s) - o.z).im| ≤ o.R :=
    (Complex.abs_im_le_norm _).trans hmove
  rw [Complex.sub_im, abs_le] at him
  linarith

/-! ### Global harmonic extension `diffExt` on `D_s = H \ fwdHull Wc s` -/

set_option maxHeartbeats 800000 in
/-- Explicit global harmonic extension of `targetDiff a_str b (k o.z) (k z) - targetDiff a_str b o.z z`
to all of `D_s = H \ fwdHull Wc s`, with exact agreement on `D_s ∩ {z | z.im < 6 * o.R}` and
`O(1/‖z‖)` / `O(1/‖z‖^2)` decay at `∞`. -/
theorem exists_diffExt (a_str b : ℝ) {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {Wc : ℝ → ℝ} (hWc : Continuous Wc) (hW0 : Wc 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    (hK : QuantumZipper.fwdHull Wc s ⊆ Metric.closedBall (0 : ℂ) o.R) :
    let D_s := QuantumZipper.H \ QuantumZipper.fwdHull Wc s
    let k : ℂ → ℂ := fun z => QuantumZipper.fwdMap Wc s z + Wc s
    let a_s : ℂ := k o.z
    ∃ (diffExt : ℂ → ℝ) (R_inf C_inf : ℝ),
      4 * o.R < R_inf ∧ 0 < C_inf ∧
      Harmonic D_s diffExt ∧
      EqOn diffExt (fun z => targetDiff a_str b a_s (k z) - targetDiff a_str b o.z z)
        (D_s ∩ {z : ℂ | z.im < 6 * o.R}) ∧
      (∀ z, R_inf < ‖z‖ →
        InnerProductSpace.HarmonicAt diffExt z ∧
        diffExt (star z) = -diffExt z ∧
        |diffExt z| ≤ C_inf / ‖z‖) ∧
      (∀ z, 2 * R_inf < ‖z‖ → ‖fderiv ℝ diffExt z‖ ≤ C_inf / ‖z‖ ^ 2) := by
  intro D_s k a_s
  have hz_pos : 0 < o.z.im := by linarith
  have hKH : IsHPHull (QuantumZipper.fwdHull Wc s) := isHPHull_fwdHull hWc hs
  have hg : IsMapOut (QuantumZipper.fwdHull Wc s) k := isMapOut_fwdMap hWc hW0 hs
  have hD_open : IsOpen D_s := hKH.isOpen
  have ha_im : 6 * o.R < a_s.im := im_mapOut_oz_gt hR hz hWc hW0 hs hK
  have ha_pos : 0 < a_s.im := by linarith
  have hoz_D : o.z ∈ D_s := by
    refine ⟨hz_pos, fun hmem => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hK hmem)
    linarith [Complex.im_le_norm o.z]
  -- Conformal inverse `k_inv : H → D_s`
  let k_inv : ℂ → ℂ := fun w => QuantumZipper.fwdMapInv Wc s (w - Wc s)
  have hk_diff : DifferentiableOn ℂ k D_s := hg.1.1
  have hk_inj : InjOn k D_s := hg.1.2.injOn
  have hk_maps : MapsTo k D_s QuantumZipper.H := hg.1.2.mapsTo
  have hkinv_diff : DifferentiableOn ℂ k_inv QuantumZipper.H := by
    intro w hw
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simpa using (show 0 < w.im from hw)
    have hd := QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0 hs (w - (Wc s : ℂ)) hsub
    exact (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hsub)).comp w
      (differentiableAt_id.sub (differentiableAt_const _)) |>.differentiableWithinAt
  have hkinv_maps : MapsTo k_inv QuantumZipper.H D_s := by
    intro w hw
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simpa using (show 0 < w.im from hw)
    have hmem := QuantumZipper.RS.fwdMapInv_mem_H hWc hW0 hs hsub
    have hnot : k_inv w ∉ QuantumZipper.fwdHull Wc s :=
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWc hW0 hs hsub).2
    exact ⟨hmem, hnot⟩
  have hk_kinv : ∀ w ∈ QuantumZipper.H, k (k_inv w) = w := fun w hw => by
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simpa using (show 0 < w.im from hw)
    dsimp only [k, k_inv]
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0 hs hsub]
    ring
  have hkinv_k : ∀ z ∈ D_s, k_inv (k z) = z := fun z hzD => by
    dsimp only [k, k_inv]
    rw [add_sub_cancel_right]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 hs hzD
  -- Define `F₁ z = dslope k o.z z` and `F₂ z = (k z - star a_s) / (z - star o.z)` on `D_s`!
  let F₁ : ℂ → ℂ := dslope k o.z
  let F₂ : ℂ → ℂ := fun z => (k z - star a_s) / (z - star o.z)
  have hF1_diff : DifferentiableOn ℂ F₁ D_s :=
    (Complex.differentiableOn_dslope (hD_open.mem_nhds hoz_D)).2 hk_diff
  have hF1_ne : ∀ z ∈ D_s, F₁ z ≠ 0 := by
    intro z hzD
    by_cases hzo : z = o.z
    · subst hzo
      dsimp only [F₁]
      rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn hD_open hk_diff hk_inj hoz_D
    · dsimp only [F₁]
      rw [dslope_of_ne _ hzo, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun h => hzo (hk_inj hzD hoz_D h)) (sub_ne_zero.2 hzo)
  have hF2_diff : DifferentiableOn ℂ F₂ D_s := by
    refine (hk_diff.sub (differentiableOn_const _)).div
      (differentiableOn_id.sub (differentiableOn_const _)) fun z hzD => ?_
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith [show 0 < z.im from hzD.1]
  have hF2_ne : ∀ z ∈ D_s, F₂ z ≠ 0 := by
    intro z hzD
    refine div_ne_zero ?_ ?_
    · intro h0
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
      linarith [show 0 < (k z).im from hk_maps hzD]
    · intro h0
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
      linarith [show 0 < z.im from hzD.1]
  -- Pull `F₁, F₂` to `H` via `k_inv`, take holomorphic logs, and normalize so `L₁ z, L₂ z → 0` at `∞`!
  obtain ⟨L1H, hL1H_diff, hL1H_exp⟩ := exists_holo_log_H
    (hF1_diff.comp hkinv_diff hkinv_maps) (fun w hw => hF1_ne _ (hkinv_maps hw))
  obtain ⟨L2H, hL2H_diff, hL2H_exp⟩ := exists_holo_log_H
    (hF2_diff.comp hkinv_diff hkinv_maps) (fun w hw => hF2_ne _ (hkinv_maps hw))
  let L1₀ : ℂ → ℂ := fun z => L1H (k z)
  let L2₀ : ℂ → ℂ := fun z => L2H (k z)
  have hL1₀_diff : DifferentiableOn ℂ L1₀ D_s := hL1H_diff.comp hk_diff hk_maps
  have hL2₀_diff : DifferentiableOn ℂ L2₀ D_s := hL2H_diff.comp hk_diff hk_maps
  have hL1₀_exp : ∀ z ∈ D_s, Complex.exp (L1₀ z) = F₁ z := fun z hzD => by
    dsimp only [L1₀]; rw [hL1H_exp (k z) (hk_maps hzD)]; exact congrArg F₁ (hkinv_k z hzD)
  have hL2₀_exp : ∀ z ∈ D_s, Complex.exp (L2₀ z) = F₂ z := fun z hzD => by
    dsimp only [L2₀]; rw [hL2H_exp (k z) (hk_maps hzD)]; exact congrArg F₂ (hkinv_k z hzD)
  -- Reflected map `G := reflectMapOut k` outside `closedBall 0 o.R`
  let G : ℂ → ℂ := reflectMapOut k
  have hG_diff : ∀ z, o.R < ‖z‖ → DifferentiableAt ℂ G z := fun z hzR =>
    differentiableAt_reflectMapOut hKH hg (by rwa [Complex.ofReal_zero]) (by simpa using hzR)
  have hG_conj : ∀ z, o.R < ‖z‖ → G (star z) = star (G z) := by
    intro z hzR
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · have hpos' : 0 < (star z).im := by simp; linarith
      dsimp only [G]
      rw [reflectMapOut_of_pos k hpos', reflectMapOut_of_neg k hneg, Complex.star_def, conj_conj]
    · have hreal : star z = z := Complex.ext (by simp) (by simp [hzero])
      have him0 : (G z).im = 0 := im_reflectMapOut_eq_zero hKH hg (by rwa [Complex.ofReal_zero]) hzero (by simpa using hzR)
      rw [hreal]; exact (Complex.ext (by simp) (by simp [him0])).symm
    · have hneg' : (star z).im < 0 := by simp; linarith
      dsimp only [G]
      rw [reflectMapOut_of_neg k hneg', reflectMapOut_of_pos k hpos, Complex.star_def, conj_conj]
  -- Quantitative `O(1/‖z‖)` bound for `G z - z` on `4 * o.R ≤ ‖z‖`!
  have hcap_le : HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ ≤ o.R ^ 2 :=
    HPHull.hcap_le_rad_sq _ (by rwa [Complex.ofReal_zero])
  have hcap_nn : 0 ≤ HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ := HPHull.hcap_nonneg _
  have hG_sub_le : ∀ z, 4 * o.R < ‖z‖ → ‖G z - z‖ ≤ 4 * o.R ^ 2 / ‖z‖ := by
    intro z hz4
    have hH_bd : ∀ w ∈ QuantumZipper.H, 4 * o.R ≤ ‖w‖ → ‖k w - w‖ ≤ 4 * o.R ^ 2 / ‖w‖ := by
      intro w hwH hw4
      have h1 := hg.norm_sub_sub_hcap_div_le hKH hR (by rwa [Complex.ofReal_zero]) hwH (by simpa using hw4)
      simp only [Complex.ofReal_zero, sub_zero] at h1
      have htri : ‖k w - w‖ ≤ ‖k w - w - (HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ : ℂ) / w‖ +
          ‖(HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ : ℂ) / w‖ := by
        have := norm_add_le (k w - w - (HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ : ℂ) / w)
          ((HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ : ℂ) / w)
        simpa using this
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcap_nn] at htri
      have hwpos : 0 < ‖w‖ := by linarith
      have h2 : 12 * o.R * HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ / ‖w‖ ^ 2 ≤ 3 * o.R ^ 2 / ‖w‖ := by
        rw [div_le_div_iff₀ (pow_pos hwpos 2) hwpos]
        set c := HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩
        calc 12 * o.R * c * ‖w‖ = (12 * o.R) * (c * ‖w‖) := by ring
          _ ≤ (3 * ‖w‖) * (o.R ^ 2 * ‖w‖) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hcap_le hwpos.le)
                (mul_nonneg hcap_nn hwpos.le) (by linarith)
          _ = 3 * o.R ^ 2 * ‖w‖ ^ 2 := by ring
      have h3 : HPHull.hcap ⟨QuantumZipper.fwdHull Wc s, hKH⟩ / ‖w‖ ≤ o.R ^ 2 / ‖w‖ :=
        div_le_div_of_nonneg_right hcap_le hwpos.le
      have hadd : 3 * o.R ^ 2 / ‖w‖ + o.R ^ 2 / ‖w‖ = 4 * o.R ^ 2 / ‖w‖ := by ring
      linarith
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · have hczH : star z ∈ QuantumZipper.H := by show 0 < (star z).im; simp; linarith
      have hcz4 : 4 * o.R ≤ ‖star z‖ := by rw [norm_star]; exact hz4.le
      have h1 := hH_bd (star z) hczH hcz4
      have heq : G z - z = star (k (star z) - star z) := by
        dsimp only [G]; rw [reflectMapOut_of_neg k hneg]; simp
      calc ‖G z - z‖ = ‖star (k (star z) - star z)‖ := by rw [heq]
        _ = ‖k (star z) - star z‖ := norm_star _
        _ ≤ 4 * o.R ^ 2 / ‖star z‖ := h1
        _ = 4 * o.R ^ 2 / ‖z‖ := by rw [norm_star]
    · obtain ⟨Gloc, -, hGeq, -, hGlim⟩ :=
        exists_eventuallyEq_reflectMapOut hKH hg (by rwa [Complex.ofReal_zero]) hzero (by simpa using (by linarith : o.R < ‖z‖))
      have hlim : Tendsto (fun w => ‖k w - w‖) (𝓝[QuantumZipper.H] z) (𝓝 ‖G z - z‖) := by
        change Tendsto _ _ (𝓝 ‖reflectMapOut k z - z‖)
        rw [hGeq.eq_of_nhds]
        exact (hGlim.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).norm
      have hlimR : Tendsto (fun w => 4 * o.R ^ 2 / ‖w‖) (𝓝[QuantumZipper.H] z) (𝓝 (4 * o.R ^ 2 / ‖z‖)) :=
        ((tendsto_const_nhds.div (continuous_norm.tendsto z) (by linarith : ‖z‖ ≠ 0)).mono_left nhdsWithin_le_nhds)
      have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] z, ‖k w - w‖ ≤ 4 * o.R ^ 2 / ‖w‖ := by
        have hopen : {w : ℂ | 4 * o.R < ‖w‖} ∈ 𝓝 z :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hz4
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw4 hwH
        exact hH_bd w hwH hw4.le
      have hne : (𝓝[QuantumZipper.H] z).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, InteractingSLE.closure_H]; exact hzero.ge
      exact le_of_tendsto_of_tendsto hlim hlimR hev
    · dsimp only [G]; rw [reflectMapOut_of_pos k hpos]; exact hH_bd z hpos hz4.le
  -- Choose `R_inf` large enough that `‖F₁_refl z - 1‖ < 1/2` and `‖F₂_refl z - 1‖ < 1/2` on `R_inf < ‖z‖`!
  let M_as : ℝ := 4 * o.R ^ 2 + ‖a_s - o.z‖ + 1
  let R_inf : ℝ := max (10 * o.R) (max (2 * (‖o.z‖ + ‖a_s‖ + 1)) (8 * M_as))
  have hR_inf_gt : 4 * o.R < R_inf := by
    have h1 : 10 * o.R ≤ R_inf := le_max_left _ _; linarith
  have hR_inf_pos : 0 < R_inf := by linarith
  let F1r : ℂ → ℂ := fun z => (G z - a_s) / (z - o.z)
  let F2r : ℂ → ℂ := fun z => (G z - star a_s) / (z - star o.z)
  have hFr_bd : ∀ z, R_inf < ‖z‖ →
      ‖F1r z - 1‖ ≤ 2 * M_as / ‖z‖ ∧ ‖F2r z - 1‖ ≤ 2 * M_as / ‖z‖ ∧
      ‖F1r z - 1‖ < 1 / 2 ∧ ‖F2r z - 1‖ < 1 / 2 := by
    intro z hzR
    have h10 : 10 * o.R < ‖z‖ := (le_max_left _ _).trans_lt hzR
    have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
    have h8M : 8 * M_as < ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hzR
    have hden1 : ‖z‖ / 2 ≤ ‖z - o.z‖ := by
      have := norm_sub_norm_le z o.z; linarith [norm_nonneg a_s]
    have hden2 : ‖z‖ / 2 ≤ ‖z - star o.z‖ := by
      have := norm_sub_norm_le z (star o.z); rw [norm_star] at this; linarith [norm_nonneg a_s]
    have hGbd := hG_sub_le z (by linarith)
    have hne1 : z - o.z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hne2 : z - star o.z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hnum1 : ‖(G z - z) - (a_s - o.z)‖ ≤ M_as := by
      have h1 : 4 * o.R ^ 2 / ‖z‖ ≤ 4 * o.R ^ 2 := by
        have hz1 : 1 ≤ ‖z‖ := by linarith [norm_nonneg o.z, norm_nonneg a_s]
        exact div_le_self (by positivity) hz1
      calc ‖(G z - z) - (a_s - o.z)‖ ≤ ‖G z - z‖ + ‖a_s - o.z‖ := norm_sub_le _ _
        _ ≤ 4 * o.R ^ 2 / ‖z‖ + ‖a_s - o.z‖ := by linarith
        _ ≤ M_as := by dsimp only [M_as]; linarith
    have hnum2 : ‖(G z - z) - (star a_s - star o.z)‖ ≤ M_as := by
      have he : ‖star a_s - star o.z‖ = ‖a_s - o.z‖ := by
        rw [← star_sub, norm_star]
      have h1 : 4 * o.R ^ 2 / ‖z‖ ≤ 4 * o.R ^ 2 := by
        have hz1 : 1 ≤ ‖z‖ := by linarith [norm_nonneg o.z, norm_nonneg a_s]
        exact div_le_self (by positivity) hz1
      calc ‖(G z - z) - (star a_s - star o.z)‖ ≤ ‖G z - z‖ + ‖star a_s - star o.z‖ := norm_sub_le _ _
        _ ≤ 4 * o.R ^ 2 / ‖z‖ + ‖a_s - o.z‖ := by rw [he]; linarith
        _ ≤ M_as := by dsimp only [M_as]; linarith
    have hb1 : ‖F1r z - 1‖ ≤ 2 * M_as / ‖z‖ := by
      have heq : F1r z - 1 = ((G z - z) - (a_s - o.z)) / (z - o.z) := by
        dsimp only [F1r]; field_simp [hne1]; ring
      rw [heq, norm_div]
      calc ‖(G z - z) - (a_s - o.z)‖ / ‖z - o.z‖
          ≤ M_as / (‖z‖ / 2) := div_le_div₀ (by positivity) hnum1 (by linarith) hden1
        _ = 2 * M_as / ‖z‖ := by ring
    have hb2 : ‖F2r z - 1‖ ≤ 2 * M_as / ‖z‖ := by
      have heq : F2r z - 1 = ((G z - z) - (star a_s - star o.z)) / (z - star o.z) := by
        dsimp only [F2r]; field_simp [hne2]; ring
      rw [heq, norm_div]
      calc ‖(G z - z) - (star a_s - star o.z)‖ / ‖z - star o.z‖
          ≤ M_as / (‖z‖ / 2) := div_le_div₀ (by positivity) hnum2 (by linarith) hden2
        _ = 2 * M_as / ‖z‖ := by ring
    have hlt : 2 * M_as / ‖z‖ < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact ⟨hb1, hb2, hb1.trans_lt hlt, hb2.trans_lt hlt⟩
  -- Normalize `L1₀, L2₀` on `D_s` so they agree with `Complex.log ∘ F1r, Complex.log ∘ F2r` on `H ∩ {R_inf < ‖z‖}`!
  let z_big : ℂ := ((R_inf + 1 : ℝ) : ℂ) * I
  have hzbig_norm : ‖z_big‖ = R_inf + 1 := by
    rw [show ‖z_big‖ = ‖((R_inf + 1 : ℝ) : ℂ)‖ * ‖I‖ from norm_mul _ _, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hzbig_R : R_inf < ‖z_big‖ := by linarith
  have hzbig_D : z_big ∈ D_s := by
    refine ⟨by show 0 < z_big.im; simp [z_big]; linarith, fun hmem => ?_⟩
    have := mem_closedBall_zero_iff.1 (hK hmem); linarith
  let L₁ : ℂ → ℂ := fun z => L1₀ z - L1₀ z_big + Complex.log (F1r z_big)
  let L₂ : ℂ → ℂ := fun z => L2₀ z - L2₀ z_big + Complex.log (F2r z_big)
  have hL1_diff : DifferentiableOn ℂ L₁ D_s := (hL1₀_diff.sub (differentiableOn_const _)).add (differentiableOn_const _)
  have hL2_diff : DifferentiableOn ℂ L₂ D_s := (hL2₀_diff.sub (differentiableOn_const _)).add (differentiableOn_const _)
  have hF1_eq_F1r : ∀ z ∈ D_s, R_inf < ‖z‖ → F₁ z = F1r z := fun z hzD hzR => by
    have hne : z ≠ o.z := fun h => by
      have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
      rw [h] at h2o; linarith [norm_nonneg o.z, norm_nonneg a_s]
    dsimp only [F₁, F1r, G]
    rw [dslope_of_ne _ hne, slope_def_field, reflectMapOut_of_pos k hzD.1]
  have hF2_eq_F2r : ∀ z ∈ D_s, R_inf < ‖z‖ → F₂ z = F2r z := fun z hzD _ => by
    dsimp only [F₂, F2r, G]; rw [reflectMapOut_of_pos k hzD.1]
  have hL1_exp : ∀ z ∈ D_s, Complex.exp (L₁ z) = F₁ z := fun z hzD => by
    dsimp only [L₁]
    rw [Complex.exp_add, Complex.exp_sub, hL1₀_exp z hzD, hL1₀_exp z_big hzbig_D,
      hF1_eq_F1r z_big hzbig_D hzbig_R, Complex.exp_log (by
        intro h0; have := (hFr_bd z_big hzbig_R).2.2.1; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith)]
    have hne : F1r z_big ≠ 0 := fun h0 => by
      have := (hFr_bd z_big hzbig_R).2.2.1; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
    field_simp [hne]
  have hL2_exp : ∀ z ∈ D_s, Complex.exp (L₂ z) = F₂ z := fun z hzD => by
    dsimp only [L₂]
    rw [Complex.exp_add, Complex.exp_sub, hL2₀_exp z hzD, hL2₀_exp z_big hzbig_D,
      hF2_eq_F2r z_big hzbig_D hzbig_R, Complex.exp_log (by
        intro h0; have := (hFr_bd z_big hzbig_R).2.2.2; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith)]
    have hne : F2r z_big ≠ 0 := fun h0 => by
      have := (hFr_bd z_big hzbig_R).2.2.2; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
    field_simp [hne]
  -- On `H ∩ {R_inf < ‖z‖}` (which is connected!), `L₁ = Complex.log ∘ F1r` and `L₂ = Complex.log ∘ F2r`!
  have hOuter_conn : IsPreconnected (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf) := by
    let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * cis p.2
    have hgc : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hset : g '' (Ioi R_inf ×ˢ Ioo (0 : ℝ) π) = QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf := by
      ext w; constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have hr0 : 0 < r := hR_inf_pos.trans hr
        refine ⟨by show 0 < (g (r, θ)).im; dsimp [g, cis]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2), ?_⟩
        simpa [g, cis, Metric.mem_closedBall, dist_zero_right, abs_of_pos hr0] using not_le.2 hr
      · rintro ⟨hwH, hwB⟩
        have hnorm : R_inf < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hwB
        have harg : w.arg ∈ Ioo (0 : ℝ) π :=
          ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (show 0 ≤ w.im from (show 0 < w.im from hwH).le))
             (fun h => by linarith [(Complex.arg_eq_zero_iff.1 h.symm).2, show 0 < w.im from hwH]),
           lt_of_le_of_ne (Complex.arg_le_pi w) fun h => by linarith [(Complex.arg_eq_pi_iff.1 h).2, show 0 < w.im from hwH]⟩
        exact ⟨(‖w‖, w.arg), ⟨hnorm, harg⟩, by simpa [g, cis] using Complex.norm_mul_exp_arg_mul_I w⟩
    rw [← hset]
    exact ((convex_Ioi R_inf).prod (convex_Ioo (0 : ℝ) π)).isPreconnected.image g hgc.continuousOn
  have hOuter_sub_D : QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf ⊆ D_s := fun z ⟨hzH, hzB⟩ => by
    have hnorm : R_inf < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hzB
    refine ⟨hzH, fun hmem => ?_⟩
    have := mem_closedBall_zero_iff.1 (hK hmem); linarith
  have hF1r_slit : ∀ z, R_inf < ‖z‖ → F1r z ∈ slitPlane := fun z hzR => Or.inl (by
    have h := (Complex.abs_re_le_norm (F1r z - 1)).trans_lt (hFr_bd z hzR).2.2.1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h; linarith)
  have hF2r_slit : ∀ z, R_inf < ‖z‖ → F2r z ∈ slitPlane := fun z hzR => Or.inl (by
    have h := (Complex.abs_re_le_norm (F2r z - 1)).trans_lt (hFr_bd z hzR).2.2.2
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h; linarith)
  have hL1_outer : EqOn L₁ (fun z => Complex.log (F1r z)) (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf) := by
    have hF1r_d : DifferentiableOn ℂ F1r {z | R_inf < ‖z‖} := fun z hzR => by
      have h10 : 10 * o.R < ‖z‖ := (le_max_left _ _).trans_lt hzR
      have hne : z - o.z ≠ 0 := norm_ne_zero_iff.1 (by
        have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
        linarith [norm_sub_norm_le z o.z, norm_nonneg a_s])
      exact (((hG_diff z (by linarith)).sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hne).differentiableWithinAt
    have hlog_d : DifferentiableOn ℂ (fun z => Complex.log (F1r z)) (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf) :=
      fun z hz => ((Complex.differentiableAt_log (hF1r_slit z (by simpa [not_le] using hz.2))).comp z
        (hF1r_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (by simpa [not_le] using hz.2)))).differentiableWithinAt
    have hzbig_out : z_big ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf :=
      ⟨hzbig_D.1, by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hzbig_R⟩
    have hdiff_sub := (hL1_diff.mono hOuter_sub_D).sub hlog_d
    have hexp1 : ∀ z ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf,
        Complex.exp (L₁ z - Complex.log (F1r z)) = 1 := fun z hz => by
      have hzR : R_inf < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz.2
      rw [Complex.exp_sub, hL1_exp z (hOuter_sub_D hz), hF1_eq_F1r z (hOuter_sub_D hz) hzR,
        Complex.exp_log (Complex.slitPlane_ne_zero (hF1r_slit z hzR)),
        div_self (Complex.slitPlane_ne_zero (hF1r_slit z hzR))]
    intro z hz
    have heq := eqOn_of_exp_eq_one_preconnected hOuter_conn hzbig_out hdiff_sub.continuousOn hexp1 z hz
    have h0 : L₁ z_big - Complex.log (F1r z_big) = 0 := by dsimp [L₁]; ring
    exact sub_eq_zero.1 (heq.trans h0)
  have hL2_outer : EqOn L₂ (fun z => Complex.log (F2r z)) (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf) := by
    have hF2r_d : DifferentiableOn ℂ F2r {z | R_inf < ‖z‖} := fun z hzR => by
      have h10 : 10 * o.R < ‖z‖ := (le_max_left _ _).trans_lt hzR
      have hne : z - star o.z ≠ 0 := norm_ne_zero_iff.1 (by
        have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
        have := norm_sub_norm_le z (star o.z); rw [norm_star] at this; linarith [norm_nonneg a_s])
      exact (((hG_diff z (by linarith)).sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hne).differentiableWithinAt
    have hlog_d : DifferentiableOn ℂ (fun z => Complex.log (F2r z)) (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf) :=
      fun z hz => ((Complex.differentiableAt_log (hF2r_slit z (by simpa [not_le] using hz.2))).comp z
        (hF2r_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (by simpa [not_le] using hz.2)))).differentiableWithinAt
    have hzbig_out : z_big ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf :=
      ⟨hzbig_D.1, by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hzbig_R⟩
    have hdiff_sub := (hL2_diff.mono hOuter_sub_D).sub hlog_d
    have hexp1 : ∀ z ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf,
        Complex.exp (L₂ z - Complex.log (F2r z)) = 1 := fun z hz => by
      have hzR : R_inf < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz.2
      rw [Complex.exp_sub, hL2_exp z (hOuter_sub_D hz), hF2_eq_F2r z (hOuter_sub_D hz) hzR,
        Complex.exp_log (Complex.slitPlane_ne_zero (hF2r_slit z hzR)),
        div_self (Complex.slitPlane_ne_zero (hF2r_slit z hzR))]
    intro z hz
    have heq := eqOn_of_exp_eq_one_preconnected hOuter_conn hzbig_out hdiff_sub.continuousOn hexp1 z hz
    have h0 : L₂ z_big - Complex.log (F2r z_big) = 0 := by dsimp [L₂]; ring
    exact sub_eq_zero.1 (heq.trans h0)
  -- Define `diffExt` piecewise: on `D_s` by `L₁, L₂`, outside `D_s` (for `‖z‖ > R_inf`) by `Complex.log ∘ F1r, F2r`!
  let diffExt : ℂ → ℝ := fun z =>
    if z ∈ D_s then
      a_str * ((L₁ z).im + (L₂ z).im) + b * ((L₁ z).re - (L₂ z).re)
    else
      a_str * ((Complex.log (F1r z)).im + (Complex.log (F2r z)).im) +
        b * ((Complex.log (F1r z)).re - (Complex.log (F2r z)).re)
  let diffRefl : ℂ → ℝ := fun z =>
    a_str * ((Complex.log (F1r z)).im + (Complex.log (F2r z)).im) +
      b * ((Complex.log (F1r z)).re - (Complex.log (F2r z)).re)
  have hdiff_eq_refl : ∀ z, R_inf < ‖z‖ → diffExt z = diffRefl z := by
    intro z hzR
    dsimp only [diffExt, diffRefl]
    split_ifs with hzD
    · have hzOut : z ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf :=
        ⟨hzD.1, by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hzR⟩
      rw [hL1_outer hzOut, hL2_outer hzOut]
    · rfl
  -- 1. Harmonicity on `D_s`
  have hHarm_D : Harmonic D_s diffExt := by
    intro z hzD
    have ha1 := (hL1_diff.analyticOnNhd hD_open z hzD)
    have ha2 := (hL2_diff.analyticOnNhd hD_open z hzD)
    have hh := ((ha1.harmonicAt_im.add ha2.harmonicAt_im).const_smul (c := a_str)).add
      ((ha1.harmonicAt_re.sub ha2.harmonicAt_re).const_smul (c := b))
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (Eventually.mono (hD_open.mem_nhds hzD) fun w hw => by
        dsimp only [diffExt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact if_pos hw)).2 hh
  -- 2. Exact agreement with `targetDiff a_str b a_s (k z) - targetDiff a_str b o.z z` on `D_s ∩ {z | z.im < 6 * o.R}`!
  have hEq_strip : EqOn diffExt (fun z => targetDiff a_str b a_s (k z) - targetDiff a_str b o.z z)
      (D_s ∩ {z : ℂ | z.im < 6 * o.R}) := by
    -- Show `D_s ∩ {z | z.im < 6 * o.R}` is open; both sides are harmonic on it; and on the outer
    -- strip `S_out := {z ∈ H | R_inf < ‖z‖ ∧ z.im < 6 * o.R}`, `L₁, L₂` match the explicit `Complex.log`s!
    -- Even better: `L₁(z) - (log(I*(k z - a_s)) - log(I*(z - o.z)))` has `exp = 1` on `D_s ∩ {z.im < 6*o.R}`!
    -- Wait: is `D_s ∩ {z.im < 6*o.R}` connected? YES (image of `H` minus a compact set — wait: we can
    -- check directly on EVERY point `z ∈ D_s ∩ {z.im < 6*o.R}` by showing `D_s ∩ {z.im < 6*o.R}` is connected
    -- OR using `g₁(z) := log(I*(k z - a_s)) - log(I*(z - o.z))` on `D_s ∩ {z.im < 6*o.R}`!).
    -- Check connectedness of `D_s ∩ {z.im < 6*o.R}`:
    -- Since `K_s ⊆ closedBall 0 o.R`, `D_s ∩ {z.im < 6*o.R} = (H ∩ {z.im < 6*o.R}) \ K_s`!
    -- Its outer piece `A := {z ∈ H | z.im < 6*o.R ∧ o.R < ‖z‖}` is connected, and if `B` were a clopen
    -- component of `D_s ∩ {z.im < 6*o.R}` disjoint from `A`, then `B ⊆ closedBall 0 o.R ⊂ {z.im < 6*o.R}`,
    -- so `B` would be clopen in `D_s` — contradicting connectedness of `D_s = k_inv '' H`!!
    have hStrip_conn : IsPreconnected (D_s ∩ {z : ℂ | z.im < 6 * o.R}) := by
      have hD_conn : IsPreconnected D_s := by
        have himg : k_inv '' QuantumZipper.H = D_s := by
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩; exact hkinv_maps hw
          · intro hzD; exact ⟨k z, hk_maps hzD, hkinv_k z hzD⟩
        rw [← himg]
        exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image k_inv hkinv_diff.continuousOn
      -- Outer strip `S_out := {z ∈ H | o.R < ‖z‖ ∧ z.im < 6 * o.R}` is preconnected:
      -- every point connects horizontally to `|re| > o.R` and via `{im = 3 * o.R}`!
      have hSout_conn : IsPreconnected {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} := by
        let p0 : ℂ := ((2 * o.R : ℝ) : ℂ) * I
        have hp0 : p0 ∈ {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} := by
          refine ⟨by simp [p0]; linarith, by simp [p0]; linarith, ?_⟩
          simp [p0, abs_of_pos hR]; linarith
        -- Union of three convex rectangles all containing `p0` or meeting each other:
        -- `R_top := {z | 3*o.R/2 < z.im ∧ z.im < 6*o.R}` (contains `p0`!),
        -- `R_right := {z | 0 < z.im ∧ z.im < 6*o.R ∧ o.R < z.re}` (meets `R_top`!),
        -- `R_left := {z | 0 < z.im ∧ z.im < 6*o.R ∧ z.re < -o.R}` (meets `R_top`!),
        -- and `S_out` is the union of `R_top` with `{z ∈ S_out | ...}` — wait: every `z ∈ S_out` has
        -- either `z.im > o.R`, or `z.re > 0` (then `z.re > √(o.R^2 - z.im^2)` so horizontal ray to `+∞` stays in `S_out`!),
        -- or `z.re ≤ 0` (then horizontal ray to `-∞` stays in `S_out`!)!
        intro U V hUo hVo hsub hU hV
        -- Actually even simpler: every `z ∈ S_out` connects in `S_out` to `p0` by a 2-segment path!
        -- Better: use `isPreconnected_of_forall_pair`? Just show `S_out` is path-connected (`JoinedIn`)!
        have hjoin : ∀ z ∈ {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖},
            JoinedIn {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} z p0 := by
          intro z ⟨hz1, hz2, hzR⟩
          let S_o := {w : ℂ | 0 < w.im ∧ w.im < 6 * o.R ∧ o.R < ‖w‖}
          have htop : ∀ w ∈ S_o, 2 * o.R ≤ w.im → JoinedIn S_o w p0 := fun w hw hw2 => by
            refine JoinedIn.of_segment_subset ?_
            intro u hu
            rw [segment_eq_image] at hu
            obtain ⟨t, ht, rfl⟩ := hu
            have him : (1 - t) * w.im + t * (2 * o.R) = ((1 - t) • w + t • p0).im := by simp [p0]
            have h1 : 2 * o.R ≤ ((1 - t) • w + t • p0).im := by
              rw [← him]; nlinarith [ht.1, ht.2, hw2]
            have h2 : ((1 - t) • w + t • p0).im < 6 * o.R := by
              rw [← him]; nlinarith [ht.1, ht.2, hw.2.1]
            exact ⟨by linarith, h2, lt_of_lt_of_le (by linarith) (h1.trans (Complex.im_le_norm _))⟩
          by_cases hre : 0 ≤ z.re
          · let q : ℂ := ((z.re + 2 * o.R : ℝ) : ℂ) + (z.im : ℂ) * I
            let q' : ℂ := ((z.re + 2 * o.R : ℝ) : ℂ) + ((2 * o.R : ℝ) : ℂ) * I
            have h1 : JoinedIn S_o z q := JoinedIn.of_segment_subset fun u hu => by
              rw [segment_eq_image] at hu; obtain ⟨t, ht, rfl⟩ := hu
              have him : ((1 - t) • z + t • q).im = z.im := by simp [q]; ring
              have hre' : ((1 - t) • z + t • q).re = z.re + t * (2 * o.R) := by simp [q]; ring
              have hnsq : ‖z‖ ^ 2 ≤ ‖(1 - t) • z + t • q‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                  Complex.normSq_apply, him, hre']
                have htd : 0 ≤ t * (2 * o.R) := mul_nonneg ht.1 (by linarith)
                nlinarith [sq_nonneg (t * (2 * o.R)), hre, htd]
              have hn : ‖z‖ ≤ ‖(1 - t) • z + t • q‖ :=
                le_of_sq_le_sq hnsq (norm_nonneg _)
              exact ⟨by rw [him]; exact hz1, by rw [him]; exact hz2, hzR.trans_le hn⟩
            have h2 : JoinedIn S_o q q' := JoinedIn.of_segment_subset fun u hu => by
              rw [segment_eq_image] at hu; obtain ⟨t, ht, rfl⟩ := hu
              have hre' : ((1 - t) • q + t • q').re = z.re + 2 * o.R := by simp [q, q']; ring
              have him' : ((1 - t) • q + t • q').im = (1 - t) * z.im + t * (2 * o.R) := by simp [q, q']
              refine ⟨by rw [him']; nlinarith [ht.1, ht.2, hz1, hR],
                by rw [him']; nlinarith [ht.1, ht.2, hz2, hR], ?_⟩
              have := Complex.re_le_norm ((1 - t) • q + t • q')
              rw [hre'] at this; linarith [hre]
            have hq'_norm : o.R < ‖q'‖ := by
              have h1 := Complex.im_le_norm q'
              have h2 : q'.im = 2 * o.R := by simp [q']
              rw [h2] at h1; linarith
            exact (h1.trans h2).trans (htop q' ⟨by simp [q']; linarith, by simp [q']; linarith, hq'_norm⟩ (by simp [q']))
          · push_neg at hre
            let q : ℂ := ((z.re - 2 * o.R : ℝ) : ℂ) + (z.im : ℂ) * I
            let q' : ℂ := ((z.re - 2 * o.R : ℝ) : ℂ) + ((2 * o.R : ℝ) : ℂ) * I
            have h1 : JoinedIn S_o z q := JoinedIn.of_segment_subset fun u hu => by
              rw [segment_eq_image] at hu; obtain ⟨t, ht, rfl⟩ := hu
              have him : ((1 - t) • z + t • q).im = z.im := by simp [q]; ring
              have hre' : ((1 - t) • z + t • q).re = z.re - t * (2 * o.R) := by simp [q]; ring
              have hnsq : ‖z‖ ^ 2 ≤ ‖(1 - t) • z + t • q‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                  Complex.normSq_apply, him, hre']
                have htd : 0 ≤ t * (2 * o.R) := mul_nonneg ht.1 (by linarith)
                nlinarith [sq_nonneg (t * (2 * o.R)), hre, htd]
              have hn : ‖z‖ ≤ ‖(1 - t) • z + t • q‖ := le_of_sq_le_sq hnsq (norm_nonneg _)
              exact ⟨by rw [him]; exact hz1, by rw [him]; exact hz2, hzR.trans_le hn⟩
            have h2 : JoinedIn S_o q q' := JoinedIn.of_segment_subset fun u hu => by
              rw [segment_eq_image] at hu; obtain ⟨t, ht, rfl⟩ := hu
              have hre' : ((1 - t) • q + t • q').re = z.re - 2 * o.R := by simp [q, q']; ring
              have him' : ((1 - t) • q + t • q').im = (1 - t) * z.im + t * (2 * o.R) := by simp [q, q']
              refine ⟨by rw [him']; nlinarith [ht.1, ht.2, hz1, hR],
                by rw [him']; nlinarith [ht.1, ht.2, hz2, hR], ?_⟩
              have := Complex.abs_re_le_norm ((1 - t) • q + t • q')
              rw [hre', abs_of_neg (by linarith [hre])] at this; linarith [hre]
            have hq'_norm : o.R < ‖q'‖ := by
              have h1 := Complex.im_le_norm q'
              have h2 : q'.im = 2 * o.R := by simp [q']
              rw [h2] at h1; linarith
            exact (h1.trans h2).trans (htop q' ⟨by simp [q']; linarith, by simp [q']; linarith, hq'_norm⟩ (by simp [q']))
        have hpc : IsPathConnected {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} :=
          ⟨p0, hp0, fun z hz => (hjoin z hz).symm⟩
        exact hpc.isConnected.isPreconnected U V hUo hVo hsub hU hV
      -- Now deduce `IsPreconnected (D_s ∩ {z | z.im < 6 * o.R})` from `hD_conn` and `hSout_conn`!
      intro U V hUo hVo hsub hU hV
      have hSout_sub : {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} ⊆ D_s ∩ {z : ℂ | z.im < 6 * o.R} :=
        fun z ⟨hz1, hz2, hzR⟩ => ⟨⟨hz1, fun hm => by linarith [mem_closedBall_zero_iff.1 (hK hm)]⟩, hz2⟩
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hSout_disj : ({z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} ∩ (U ∩ V)) = ∅ :=
        Set.subset_eq_empty (inter_subset_inter_left _ hSout_sub) hdisj
      have hSout_one : {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} ⊆ U ∨
          {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} ⊆ V := by
        by_contra hboth
        rw [not_or] at hboth
        obtain ⟨x, hxS, hxnU⟩ := not_subset.1 hboth.1
        obtain ⟨y, hyS, hynV⟩ := not_subset.1 hboth.2
        have hxV : x ∈ V := (hsub (hSout_sub hxS)).resolve_left hxnU
        have hyU : y ∈ U := (hsub (hSout_sub hyS)).resolve_right hynV
        obtain ⟨w, hwS, hwUV⟩ := hSout_conn U V hUo hVo (hSout_sub.trans hsub) ⟨y, hyS, hyU⟩ ⟨x, hxS, hxV⟩
        exact Set.eq_empty_iff_forall_notMem.1 hSout_disj w ⟨hwS, hwUV⟩
      -- WLOG `S_out ⊆ U` (symmetric if `S_out ⊆ V`): then `D_s ∩ {z.im < 6*o.R} ∩ V` is clopen in `D_s`!
      have hcontra : ∀ (A B : Set ℂ), IsOpen A → IsOpen B →
          D_s ∩ {z : ℂ | z.im < 6 * o.R} ⊆ A ∪ B →
          (D_s ∩ {z : ℂ | z.im < 6 * o.R} ∩ (A ∩ B)) = ∅ →
          (D_s ∩ {z : ℂ | z.im < 6 * o.R} ∩ B).Nonempty →
          {z : ℂ | 0 < z.im ∧ z.im < 6 * o.R ∧ o.R < ‖z‖} ⊆ A → False := by
        intro A B hAo hBo hAB hABe hBne hSoutA
        let A' : Set ℂ := A ∪ {z : ℂ | o.R < ‖z‖}
        let B' : Set ℂ := B ∩ {z : ℂ | z.im < 6 * o.R}
        have hA'o : IsOpen A' := hAo.union (isOpen_lt continuous_const continuous_norm)
        have hB'o : IsOpen B' := hBo.inter (isOpen_lt Complex.continuous_im continuous_const)
        have hDsub : D_s ⊆ A' ∪ B' := by
          intro z hzD
          by_cases hz6 : z.im < 6 * o.R
          · rcases hAB ⟨hzD, hz6⟩ with hzA | hzB
            · exact Or.inl (Or.inl hzA)
            · exact Or.inr ⟨hzB, hz6⟩
          · push_neg at hz6
            exact Or.inl (Or.inr (lt_of_lt_of_le (by linarith) (hz6.trans (Complex.im_le_norm z))))
        have hA'ne : (D_s ∩ A').Nonempty := by
          refine ⟨((2 * o.R : ℝ) : ℂ) * I, ⟨by change 0 < (((2 * o.R : ℝ) : ℂ) * I).im; simp; linarith, fun hm => ?_⟩, Or.inr ?_⟩
          · have := mem_closedBall_zero_iff.1 (hK hm); simp [abs_of_pos hR] at this; linarith
          · simp [abs_of_pos hR]; linarith
        have hB'ne : (D_s ∩ B').Nonempty := by
          obtain ⟨z, ⟨hzD, hz6⟩, hzB⟩ := hBne; exact ⟨z, hzD, hzB, hz6⟩
        obtain ⟨z, hzD, hzA', hzB'⟩ := hD_conn A' B' hA'o hB'o hDsub hA'ne hB'ne
        rcases hzA' with hzA | hzR
        · exact Set.eq_empty_iff_forall_notMem.1 hABe z ⟨⟨hzD, hzB'.2⟩, hzA, hzB'.1⟩
        · have hzA : z ∈ A := hSoutA ⟨hzD.1, hzB'.2, hzR⟩
          exact Set.eq_empty_iff_forall_notMem.1 hABe z ⟨⟨hzD, hzB'.2⟩, hzA, hzB'.1⟩
      rcases hSout_one with hU1 | hV1
      · exact hcontra U V hUo hVo hsub hdisj hV hU1
      · exact hcontra V U hVo hUo (by rwa [union_comm]) (by rw [inter_comm V U]; exact hdisj) hU hV1
    -- Define `g₁(z) = log(I*(k z - a_s)) - log(I*(z - o.z))` and `g₂(z) = log(-I*(k z - star a_s)) - log(-I*(z - star o.z))`
    -- on `S6 := D_s ∩ {z | z.im < 6 * o.R}`!
    let S6 : Set ℂ := D_s ∩ {z : ℂ | z.im < 6 * o.R}
    have hS6_open : IsOpen S6 := hD_open.inter (isOpen_lt Complex.continuous_im continuous_const)
    let g₁ : ℂ → ℂ := fun z => Complex.log (I * (k z - a_s)) - Complex.log (I * (z - o.z))
    let g₂ : ℂ → ℂ := fun z => Complex.log (-I * (k z - star a_s)) - Complex.log (-I * (z - star o.z))
    have hslit_k1 : ∀ z ∈ S6, I * (k z - a_s) ∈ slitPlane := fun z ⟨hzD, hz6⟩ => Or.inl (re_I_mul_sub_pos
      ((hg.im_le hKH hzD).trans_lt (hz6.trans ha_im)))
    have hslit_z1 : ∀ z ∈ S6, I * (z - o.z) ∈ slitPlane := fun z ⟨_, hz6⟩ => Or.inl (re_I_mul_sub_pos
      (by change z.im < 6 * o.R at hz6; linarith))
    have hslit_k2 : ∀ z ∈ S6, -I * (k z - star a_s) ∈ slitPlane := fun z ⟨hzD, _⟩ => Or.inl (re_neg_I_mul_sub_star_pos
      (by linarith [show 0 < (k z).im from hk_maps hzD]))
    have hslit_z2 : ∀ z ∈ S6, -I * (z - star o.z) ∈ slitPlane := fun z ⟨hzD, _⟩ => Or.inl (re_neg_I_mul_sub_star_pos
      (by linarith [show 0 < z.im from hzD.1]))
    have hg1_diff : DifferentiableOn ℂ g₁ S6 := fun z hz =>
      (((Complex.differentiableAt_log (hslit_k1 z hz)).comp z
        (((hk_diff.differentiableAt (hD_open.mem_nhds hz.1)).sub (differentiableAt_const _)).const_mul I)).sub
      ((Complex.differentiableAt_log (hslit_z1 z hz)).comp z
        ((differentiableAt_id.sub (differentiableAt_const _)).const_mul I))).differentiableWithinAt
    have hg2_diff : DifferentiableOn ℂ g₂ S6 := fun z hz => by
      have hd1 : DifferentiableAt ℂ (fun y => Complex.log (-I * (k y - star a_s))) z := by
        have h := (Complex.differentiableAt_log (hslit_k2 z hz)).comp z
          (((hk_diff.differentiableAt (hD_open.mem_nhds hz.1)).sub (differentiableAt_const (star a_s))).const_mul (-I))
        exact h
      have hd2 : DifferentiableAt ℂ (fun y => Complex.log (-I * (y - star o.z))) z :=
        (Complex.differentiableAt_log (hslit_z2 z hz)).comp z
          ((differentiableAt_id.sub (differentiableAt_const _)).const_mul (-I))
      exact (hd1.sub hd2).differentiableWithinAt
    have hexp_g1 : ∀ z ∈ S6, Complex.exp (L₁ z - g₁ z) = 1 := fun z hz => by
      have hne_z : z ≠ o.z := fun h => by have hz6 : z.im < 6 * o.R := hz.2; rw [h] at hz6; linarith
      have hne1 : I * (k z - a_s) ≠ 0 := Complex.slitPlane_ne_zero (hslit_k1 z hz)
      have hne2 : I * (z - o.z) ≠ 0 := Complex.slitPlane_ne_zero (hslit_z1 z hz)
      rw [Complex.exp_sub, hL1_exp z hz.1]
      dsimp only [F₁, g₁]
      rw [dslope_of_ne _ hne_z, slope_def_field, Complex.exp_sub, Complex.exp_log hne1, Complex.exp_log hne2]
      have h1 : k z - a_s ≠ 0 := fun h => hne1 (by simp [h])
      have h2 : z - o.z ≠ 0 := sub_ne_zero.2 hne_z
      change (k z - a_s) / (z - o.z) / ((I * (k z - a_s)) / (I * (z - o.z))) = 1
      field_simp [I_ne_zero, h1, h2]
    have hexp_g2 : ∀ z ∈ S6, Complex.exp (L₂ z - g₂ z) = 1 := fun z hz => by
      have hne1 : -I * (k z - star a_s) ≠ 0 := Complex.slitPlane_ne_zero (hslit_k2 z hz)
      have hne2 : -I * (z - star o.z) ≠ 0 := Complex.slitPlane_ne_zero (hslit_z2 z hz)
      rw [Complex.exp_sub, hL2_exp z hz.1]
      dsimp only [F₂, g₂]
      rw [Complex.exp_sub, Complex.exp_log hne1, Complex.exp_log hne2]
      have h1 : k z - star a_s ≠ 0 := fun h => hne1 (by rw [h, mul_zero])
      have h2 : z - star o.z ≠ 0 := fun h => hne2 (by rw [h, mul_zero])
      field_simp [I_ne_zero, h1, h2]
    -- Show `L₁ - g₁ = 0` and `L₂ - g₂ = 0` on `S6` by sending `z = x + o.R * I` with `x → +∞`!
    have hcont1 := ((hL1_diff.mono inter_subset_left).sub hg1_diff).continuousOn
    have hcont2 := ((hL2_diff.mono inter_subset_left).sub hg2_diff).continuousOn
    let ray : ℝ → ℂ := fun x => (x : ℂ) + (o.R : ℂ) * I
    have hray_S6 : ∀ x : ℝ, R_inf < x → ray x ∈ S6 ∧ ray x ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf := by
      intro x hx
      have hnorm : R_inf < ‖ray x‖ := lt_of_lt_of_le hx (by simpa [ray] using Complex.re_le_norm (ray x))
      have hzOut : ray x ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R_inf :=
        ⟨by show 0 < (ray x).im; simp [ray, hR], by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnorm⟩
      exact ⟨⟨hOuter_sub_D hzOut, by simp [ray]; linarith⟩, hzOut⟩
    have hray_lim1 : Tendsto (fun x : ℝ => L₁ (ray x) - g₁ (ray x)) atTop (𝓝 0) := by
      -- Both `L₁ (ray x) = Complex.log (F1r (ray x)) → 0` and `g₁ (ray x) → 0` as `x → +∞`!
      have hL1_to0 : Tendsto (fun x : ℝ => L₁ (ray x)) atTop (𝓝 0) := by
        have hF1_to1 : Tendsto (fun x : ℝ => F1r (ray x)) atTop (𝓝 1) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [eventually_gt_atTop (max R_inf (2 * M_as / ε + 1))] with x hx
          have hxR : R_inf < x := (le_max_left _ _).trans_lt hx
          have hnorm : R_inf < ‖ray x‖ := lt_of_lt_of_le hxR (by simpa [ray] using Complex.re_le_norm (ray x))
          have hx_le : x ≤ ‖ray x‖ := by simpa [ray] using Complex.re_le_norm (ray x)
          rw [dist_eq_norm]
          calc ‖F1r (ray x) - 1‖ ≤ 2 * M_as / ‖ray x‖ := (hFr_bd _ hnorm).1
            _ ≤ 2 * M_as / x := div_le_div_of_nonneg_left (by positivity) (by linarith) hx_le
            _ < ε := by
                have hx2 : 2 * M_as / ε < x := by linarith [(le_max_right _ _).trans_lt hx]
                rw [div_lt_iff₀ (by linarith)]
                rw [div_lt_iff₀ hε] at hx2; linarith
        have hlog1 : Tendsto (fun x : ℝ => Complex.log (F1r (ray x))) atTop (𝓝 0) := by
          have ht := (continuousAt_clog (Or.inl zero_lt_one)).tendsto.comp hF1_to1
          rw [Complex.log_one] at ht
          exact ht
        refine hlog1.congr' ?_
        filter_upwards [eventually_gt_atTop R_inf] with x hx
        exact (hL1_outer (hray_S6 x hx).2).symm
      have hg1_to0 : Tendsto (fun x : ℝ => g₁ (ray x)) atTop (𝓝 0) := by
        -- Write `g₁ (ray x) = log ((I * (k (ray x) - a_s)) / x) - log ((I * (ray x - o.z)) / x)`
        -- and both arguments tend to `I` as `x → +∞`!
        have hdiv : ∀ x > R_inf, g₁ (ray x) =
            Complex.log ((I * (k (ray x) - a_s)) / (x : ℂ)) - Complex.log ((I * (ray x - o.z)) / (x : ℂ)) := by
          intro x hx
          have hxpos : 0 < x := hR_inf_pos.trans hx
          have h1 := hslit_k1 (ray x) (hray_S6 x hx).1
          have h2 := hslit_z1 (ray x) (hray_S6 x hx).1
          -- `log (u / x) = log u - log x` for `x > 0`!
          have hlog_div : ∀ u : ℂ, u ∈ slitPlane →
              Complex.log (u / (x : ℂ)) = Complex.log u - (Real.log x : ℂ) := fun u hu => by
            apply Complex.ext
            · simp [Complex.log_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
                Real.log_div (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hu)) hxpos.ne']
            · simp [Complex.log_im, div_eq_mul_inv, ← Complex.ofReal_inv,
                Complex.arg_mul_real (inv_pos.2 hxpos)]
          dsimp only [g₁]
          rw [hlog_div _ h1, hlog_div _ h2]; ring
        have ht2 : Tendsto (fun x : ℝ => (I * (ray x - o.z)) / (x : ℂ)) atTop (𝓝 I) := by
          have he : ∀ᶠ x : ℝ in atTop, (I * (ray x - o.z)) / (x : ℂ) =
              I + (I * ((o.R : ℂ) * I - o.z)) / (x : ℂ) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
            dsimp only [ray]; field_simp [hx0]; ring
          have h0 : Tendsto (fun x : ℝ => (I * ((o.R : ℂ) * I - o.z)) / (x : ℂ)) atTop (𝓝 0) := by
            have hinv0 : Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 (by
                exact tendsto_id.congr' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun x hx => by
                  change x = ‖(x : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hx])))
            have hmul : Tendsto (fun x : ℝ => (I * ((o.R : ℂ) * I - o.z)) * ((x : ℂ))⁻¹) atTop (𝓝 ((I * ((o.R : ℂ) * I - o.z)) * 0)) :=
              tendsto_const_nhds.mul hinv0
            simpa [div_eq_mul_inv] using hmul
          have hadd : Tendsto (fun x : ℝ => I + (I * ((o.R : ℂ) * I - o.z)) / (x : ℂ)) atTop (𝓝 (I + 0)) :=
            tendsto_const_nhds.add h0
          rw [add_zero] at hadd
          exact hadd.congr' (he.mono fun _ h => h.symm)
        have ht1 : Tendsto (fun x : ℝ => (I * (k (ray x) - a_s)) / (x : ℂ)) atTop (𝓝 I) := by
          -- `k (ray x) - ray x → 0`, so `(I * (k (ray x) - a_s)) / x = (I * (ray x - o.z)) / x + I * ((k(ray x) - ray x) - (a_s - o.z)) / x → I`!
          have hdiff0 : Tendsto (fun x : ℝ => I * ((k (ray x) - ray x) - (a_s - o.z)) / (x : ℂ)) atTop (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [eventually_gt_atTop (max R_inf (M_as / ε + 1))] with x hx
            have hxR : R_inf < x := (le_max_left _ _).trans_lt hx
            have hxpos : 0 < x := hR_inf_pos.trans hxR
            have hnorm : R_inf < ‖ray x‖ := lt_of_lt_of_le hxR (by simpa [ray] using Complex.re_le_norm (ray x))
            have hGbd := hG_sub_le (ray x) (by linarith)
            have hGk : G (ray x) = k (ray x) := reflectMapOut_of_pos k (hray_S6 x hxR).1.1.1
            rw [hGk] at hGbd
            rw [dist_zero_right, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hxpos.le]
            have h1 : 4 * o.R ^ 2 / ‖ray x‖ ≤ 4 * o.R ^ 2 := by
              have : 1 ≤ ‖ray x‖ := by linarith [(le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hnorm, norm_nonneg o.z, norm_nonneg a_s]
              exact div_le_self (by positivity) this
            have hnum : ‖(k (ray x) - ray x) - (a_s - o.z)‖ ≤ M_as := by
              calc ‖(k (ray x) - ray x) - (a_s - o.z)‖ ≤ ‖k (ray x) - ray x‖ + ‖a_s - o.z‖ := norm_sub_le _ _
                _ ≤ 4 * o.R ^ 2 / ‖ray x‖ + ‖a_s - o.z‖ := by linarith
                _ ≤ M_as := by dsimp only [M_as]; linarith
            calc ‖(k (ray x) - ray x) - (a_s - o.z)‖ / x ≤ M_as / x := div_le_div_of_nonneg_right hnum hxpos.le
              _ < ε := by
                  have hx2 : M_as / ε < x := by linarith [(le_max_right _ _).trans_lt hx]
                  rw [div_lt_iff₀ hxpos]; rwa [div_lt_iff₀ hε, mul_comm] at hx2
          have hsum := ht2.add hdiff0
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
          field_simp [hx0]; ring
        have hI_slit : I ∈ slitPlane := Or.inr (by simp)
        have hlim := ((continuousAt_clog hI_slit).tendsto.comp ht1).sub
          ((continuousAt_clog hI_slit).tendsto.comp ht2)
        rw [sub_self] at hlim
        exact hlim.congr' (Eventually.mono (eventually_gt_atTop R_inf) fun x hx => (hdiv x hx).symm)
      simpa using hL1_to0.sub hg1_to0
    have hray_lim2 : Tendsto (fun x : ℝ => L₂ (ray x) - g₂ (ray x)) atTop (𝓝 0) := by
      have hL2_to0 : Tendsto (fun x : ℝ => L₂ (ray x)) atTop (𝓝 0) := by
        have hF2_to1 : Tendsto (fun x : ℝ => F2r (ray x)) atTop (𝓝 1) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [eventually_gt_atTop (max R_inf (2 * M_as / ε + 1))] with x hx
          have hxR : R_inf < x := (le_max_left _ _).trans_lt hx
          have hnorm : R_inf < ‖ray x‖ := lt_of_lt_of_le hxR (by simpa [ray] using Complex.re_le_norm (ray x))
          have hx_le : x ≤ ‖ray x‖ := by simpa [ray] using Complex.re_le_norm (ray x)
          rw [dist_eq_norm]
          calc ‖F2r (ray x) - 1‖ ≤ 2 * M_as / ‖ray x‖ := (hFr_bd _ hnorm).2.1
            _ ≤ 2 * M_as / x := div_le_div_of_nonneg_left (by positivity) (by linarith) hx_le
            _ < ε := by
                have hx2 : 2 * M_as / ε < x := by linarith [(le_max_right _ _).trans_lt hx]
                rw [div_lt_iff₀ (by linarith)]
                rw [div_lt_iff₀ hε] at hx2; linarith
        have hlog1 : Tendsto (fun x : ℝ => Complex.log (F2r (ray x))) atTop (𝓝 0) := by
          have ht := (continuousAt_clog (Or.inl zero_lt_one)).tendsto.comp hF2_to1
          rw [Complex.log_one] at ht
          exact ht
        refine hlog1.congr' ?_
        filter_upwards [eventually_gt_atTop R_inf] with x hx
        exact (hL2_outer (hray_S6 x hx).2).symm
      have hg2_to0 : Tendsto (fun x : ℝ => g₂ (ray x)) atTop (𝓝 0) := by
        have hdiv : ∀ x > R_inf, g₂ (ray x) =
            Complex.log ((-I * (k (ray x) - star a_s)) / (x : ℂ)) -
              Complex.log ((-I * (ray x - star o.z)) / (x : ℂ)) := by
          intro x hx
          have hxpos : 0 < x := hR_inf_pos.trans hx
          have h1 := hslit_k2 (ray x) (hray_S6 x hx).1
          have h2 := hslit_z2 (ray x) (hray_S6 x hx).1
          have hlog_div : ∀ u : ℂ, u ∈ slitPlane →
              Complex.log (u / (x : ℂ)) = Complex.log u - (Real.log x : ℂ) := fun u hu => by
            apply Complex.ext
            · simp [Complex.log_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
                Real.log_div (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hu)) hxpos.ne']
            · simp [Complex.log_im, div_eq_mul_inv, ← Complex.ofReal_inv,
                Complex.arg_mul_real (inv_pos.2 hxpos)]
          dsimp only [g₂]; rw [hlog_div _ h1, hlog_div _ h2]; ring
        have ht2 : Tendsto (fun x : ℝ => (-I * (ray x - star o.z)) / (x : ℂ)) atTop (𝓝 (-I)) := by
          have he : ∀ᶠ x : ℝ in atTop, (-I * (ray x - star o.z)) / (x : ℂ) =
              -I + (-I * ((o.R : ℂ) * I - star o.z)) / (x : ℂ) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
            dsimp only [ray]; field_simp [hx0]; ring
          have h0 : Tendsto (fun x : ℝ => (-I * ((o.R : ℂ) * I - star o.z)) / (x : ℂ)) atTop (𝓝 0) := by
            have hinv0 : Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 (by
                exact tendsto_id.congr' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun x hx => by
                  change x = ‖(x : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hx])))
            have hmul : Tendsto (fun x : ℝ => (-I * ((o.R : ℂ) * I - star o.z)) * ((x : ℂ))⁻¹) atTop (𝓝 ((-I * ((o.R : ℂ) * I - star o.z)) * 0)) :=
              tendsto_const_nhds.mul hinv0
            simpa [div_eq_mul_inv] using hmul
          have hadd : Tendsto (fun x : ℝ => -I + (-I * ((o.R : ℂ) * I - star o.z)) / (x : ℂ)) atTop (𝓝 (-I + 0)) :=
            tendsto_const_nhds.add h0
          rw [add_zero] at hadd
          exact hadd.congr' (he.mono fun _ h => h.symm)
        have ht1 : Tendsto (fun x : ℝ => (-I * (k (ray x) - star a_s)) / (x : ℂ)) atTop (𝓝 (-I)) := by
          have hdiff0 : Tendsto (fun x : ℝ => -I * ((k (ray x) - ray x) - (star a_s - star o.z)) / (x : ℂ)) atTop (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [eventually_gt_atTop (max R_inf (M_as / ε + 1))] with x hx
            have hxR : R_inf < x := (le_max_left _ _).trans_lt hx
            have hxpos : 0 < x := hR_inf_pos.trans hxR
            have hnorm : R_inf < ‖ray x‖ := lt_of_lt_of_le hxR (by simpa [ray] using Complex.re_le_norm (ray x))
            have hGbd := hG_sub_le (ray x) (by linarith)
            have hGk : G (ray x) = k (ray x) := reflectMapOut_of_pos k (hray_S6 x hxR).1.1.1
            rw [hGk] at hGbd
            rw [dist_zero_right, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hxpos.le]
            have h1 : 4 * o.R ^ 2 / ‖ray x‖ ≤ 4 * o.R ^ 2 := by
              have : 1 ≤ ‖ray x‖ := by linarith [(le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hnorm, norm_nonneg o.z, norm_nonneg a_s]
              exact div_le_self (by positivity) this
            have he_st : ‖star a_s - star o.z‖ = ‖a_s - o.z‖ := by rw [← star_sub, norm_star]
            have hnum : ‖(k (ray x) - ray x) - (star a_s - star o.z)‖ ≤ M_as := by
              calc ‖(k (ray x) - ray x) - (star a_s - star o.z)‖ ≤ ‖k (ray x) - ray x‖ + ‖star a_s - star o.z‖ := norm_sub_le _ _
                _ ≤ 4 * o.R ^ 2 / ‖ray x‖ + ‖a_s - o.z‖ := by rw [he_st]; linarith
                _ ≤ M_as := by dsimp only [M_as]; linarith
            calc ‖(k (ray x) - ray x) - (star a_s - star o.z)‖ / x ≤ M_as / x := div_le_div_of_nonneg_right hnum hxpos.le
              _ < ε := by
                  have hx2 : M_as / ε < x := by linarith [(le_max_right _ _).trans_lt hx]
                  rw [div_lt_iff₀ hxpos]; rwa [div_lt_iff₀ hε, mul_comm] at hx2
          have hsum := ht2.add hdiff0
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
          field_simp [hx0]; ring
        have hI_slit : -I ∈ slitPlane := Or.inr (by simp)
        have hlim := ((continuousAt_clog hI_slit).tendsto.comp ht1).sub
          ((continuousAt_clog hI_slit).tendsto.comp ht2)
        rw [sub_self] at hlim
        exact hlim.congr' (Eventually.mono (eventually_gt_atTop R_inf) fun x hx => (hdiv x hx).symm)
      simpa using hL2_to0.sub hg2_to0
    intro z hz
    have h1 : L₁ z = g₁ z := by
      have hconst_ev : ∀ᶠ x : ℝ in atTop, L₁ (ray x) - g₁ (ray x) = L₁ z - g₁ z :=
        Eventually.mono (eventually_gt_atTop R_inf) fun x hx =>
          eqOn_of_exp_eq_one_preconnected hStrip_conn hz hcont1 hexp_g1 (ray x) (hray_S6 x hx).1
      exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hray_lim1)
    have h2 : L₂ z = g₂ z := by
      have hconst_ev : ∀ᶠ x : ℝ in atTop, L₂ (ray x) - g₂ (ray x) = L₂ z - g₂ z :=
        Eventually.mono (eventually_gt_atTop R_inf) fun x hx =>
          eqOn_of_exp_eq_one_preconnected hStrip_conn hz hcont2 hexp_g2 (ray x) (hray_S6 x hx).1
      exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hray_lim2)
    have hne_k1 : ‖k z - a_s‖ ≠ 0 := norm_ne_zero_iff.2 fun h => Complex.slitPlane_ne_zero (hslit_k1 z hz) (by rw [h, mul_zero])
    have hne_k2 : ‖k z - star a_s‖ ≠ 0 := norm_ne_zero_iff.2 fun h => Complex.slitPlane_ne_zero (hslit_k2 z hz) (by rw [h, mul_zero])
    have hne_z1 : ‖z - o.z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => Complex.slitPlane_ne_zero (hslit_z1 z hz) (by rw [h, mul_zero])
    have hne_z2 : ‖z - star o.z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => Complex.slitPlane_ne_zero (hslit_z2 z hz) (by rw [h, mul_zero])
    dsimp only [diffExt]
    rw [if_pos hz.1, h1, h2]
    dsimp only [g₁, g₂, targetDiff]
    simp only [Complex.sub_im, Complex.sub_re, Complex.log_im, Complex.log_re,
      norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [Real.log_div hne_k1 hne_k2, Real.log_div hne_z1 hne_z2]
    ring
  -- 3. Harmonicity, oddness, `O(1/‖z‖)`, and `O(1/‖z‖^2)` gradient bound on `R_inf < ‖z‖`!
  let C_log : ℝ := 4 * M_as
  let C_inf : ℝ := 16 * (|a_str| + |b| + 1) * C_log
  have hC_pos : 0 < C_inf := by dsimp only [C_inf, C_log, M_as]; positivity
  have hF1r_d : DifferentiableOn ℂ F1r {z | R_inf < ‖z‖} := fun z hzR => by
    have hne : z - o.z ≠ 0 := sub_ne_zero.2 fun h => by
      have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
      rw [h] at h2o; linarith [norm_nonneg o.z, norm_nonneg a_s]
    have h10 : 10 * o.R < ‖z‖ := (le_max_left _ _).trans_lt hzR
    exact (((hG_diff z (by linarith)).sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hne).differentiableWithinAt
  have hF2r_d : DifferentiableOn ℂ F2r {z | R_inf < ‖z‖} := fun z hzR => by
    have hne : z - star o.z ≠ 0 := sub_ne_zero.2 fun h => by
      have h2o : 2 * (‖o.z‖ + ‖a_s‖ + 1) < ‖z‖ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR
      rw [h, norm_star] at h2o; linarith [norm_nonneg o.z, norm_nonneg a_s]
    have h10 : 10 * o.R < ‖z‖ := (le_max_left _ _).trans_lt hzR
    exact (((hG_diff z (by linarith)).sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hne).differentiableWithinAt
  have hL1r_d : DifferentiableOn ℂ (fun z => Complex.log (F1r z)) {z | R_inf < ‖z‖} := fun z hzR =>
    ((Complex.differentiableAt_log (hF1r_slit z hzR)).comp z
      (hF1r_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hzR))).differentiableWithinAt
  have hL2r_d : DifferentiableOn ℂ (fun z => Complex.log (F2r z)) {z | R_inf < ‖z‖} := fun z hzR =>
    ((Complex.differentiableAt_log (hF2r_slit z hzR)).comp z
      (hF2r_d.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hzR))).differentiableWithinAt
  -- Bound `‖Complex.log w‖ ≤ 2 * ‖w - 1‖` for `‖w - 1‖ < 1 / 2`!
  have hlog_bd : ∀ w : ℂ, ‖w - 1‖ < 1 / 2 → ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
    intro w hw
    -- By MVT on the segment `[1, w]` in `ball 1 (1/2)` where `‖deriv Complex.log u‖ = ‖u‖⁻¹ ≤ 2`!
    have hconv : Convex ℝ (Metric.ball (1 : ℂ) (1 / 2)) := convex_ball 1 (1 / 2)
    have hdiff : ∀ u ∈ Metric.ball (1 : ℂ) (1 / 2), DifferentiableAt ℂ Complex.log u := fun u hu => by
      have hre : 0 < u.re := by
        have h1 := (Complex.abs_re_le_norm (u - 1)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h1; linarith
      exact Complex.differentiableAt_log (Or.inl hre)
    have hderiv_bd : ∀ u ∈ Metric.ball (1 : ℂ) (1 / 2), ‖deriv Complex.log u‖ ≤ 2 := fun u hu => by
      have hre : 0 < u.re := by
        have h1 := (Complex.abs_re_le_norm (u - 1)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h1; linarith
      have hu_norm : 1 / 2 < ‖u‖ := by
        have h1 := norm_sub_norm_le 1 u; rw [norm_sub_rev, norm_one] at h1
        have h2 : ‖u - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        linarith
      rw [(Complex.hasDerivAt_log (Or.inl hre)).deriv, norm_inv]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hu_norm.le)
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_bd
      (mem_ball_self (by norm_num)) (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    simpa [Complex.log_one] using hmv
  have hL1r_bd : ∀ z, R_inf < ‖z‖ → ‖Complex.log (F1r z)‖ ≤ C_log / ‖z‖ := fun z hzR => by
    have h := (hlog_bd _ (hFr_bd z hzR).2.2.1).trans (mul_le_mul_of_nonneg_left (hFr_bd z hzR).1 (by norm_num))
    calc ‖Complex.log (F1r z)‖ ≤ 2 * (2 * M_as / ‖z‖) := h
      _ = C_log / ‖z‖ := by dsimp only [C_log]; ring
  have hL2r_bd : ∀ z, R_inf < ‖z‖ → ‖Complex.log (F2r z)‖ ≤ C_log / ‖z‖ := fun z hzR => by
    have h := (hlog_bd _ (hFr_bd z hzR).2.2.2).trans (mul_le_mul_of_nonneg_left (hFr_bd z hzR).2.1 (by norm_num))
    calc ‖Complex.log (F2r z)‖ ≤ 2 * (2 * M_as / ‖z‖) := h
      _ = C_log / ‖z‖ := by dsimp only [C_log]; ring
  refine ⟨diffExt, R_inf, C_inf, hR_inf_gt, hC_pos, hHarm_D, hEq_strip, ?_, ?_⟩
  · intro z hzR
    have hopenR : IsOpen {w : ℂ | R_inf < ‖w‖} := isOpen_lt continuous_const continuous_norm
    refine ⟨?_, ?_, ?_⟩
    · have ha1 := hL1r_d.analyticOnNhd hopenR z hzR
      have ha2 := hL2r_d.analyticOnNhd hopenR z hzR
      have hh := ((ha1.harmonicAt_im.add ha2.harmonicAt_im).const_smul (c := a_str)).add
        ((ha1.harmonicAt_re.sub ha2.harmonicAt_re).const_smul (c := b))
      exact (InnerProductSpace.harmonicAt_congr_nhds
        (Eventually.mono (hopenR.mem_nhds hzR) fun w hw => by
          dsimp only [diffRefl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          exact hdiff_eq_refl w hw)).2 hh
    · have hzR' : R_inf < ‖star z‖ := by rwa [norm_star]
      rw [hdiff_eq_refl z hzR, hdiff_eq_refl (star z) hzR']
      have hF1_st : F1r (star z) = star (F2r z) := by
        dsimp only [F1r, F2r]
        rw [hG_conj z (by linarith)]
        simp [map_div₀, map_sub]
      have hF2_st : F2r (star z) = star (F1r z) := by
        dsimp only [F1r, F2r]
        rw [hG_conj z (by linarith)]
        simp [map_div₀, map_sub]
      have hlog_st : ∀ u : ℂ, 0 < u.re → Complex.log (star u) = star (Complex.log u) := fun u hu => by
        rw [Complex.star_def, Complex.log_conj]
        intro harg; linarith [(Complex.arg_eq_pi_iff.1 harg).1]
      have hre1 : 0 < (F1r z).re := by
        have h := (Complex.abs_re_le_norm (F1r z - 1)).trans_lt (hFr_bd z hzR).2.2.1
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h; linarith
      have hre2 : 0 < (F2r z).re := by
        have h := (Complex.abs_re_le_norm (F2r z - 1)).trans_lt (hFr_bd z hzR).2.2.2
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h; linarith
      dsimp only [diffRefl]
      rw [hF1_st, hF2_st, hlog_st _ hre2, hlog_st _ hre1]
      simp only [Complex.star_def, Complex.conj_im, Complex.conj_re]; ring
    · rw [hdiff_eq_refl z hzR]
      dsimp only [diffRefl]
      have h1 := hL1r_bd z hzR
      have h2 := hL2r_bd z hzR
      have hi1 : |(Complex.log (F1r z)).im| ≤ C_log / ‖z‖ := (Complex.abs_im_le_norm _).trans h1
      have hi2 : |(Complex.log (F2r z)).im| ≤ C_log / ‖z‖ := (Complex.abs_im_le_norm _).trans h2
      have hr1 : |(Complex.log (F1r z)).re| ≤ C_log / ‖z‖ := (Complex.abs_re_le_norm _).trans h1
      have hr2 : |(Complex.log (F2r z)).re| ≤ C_log / ‖z‖ := (Complex.abs_re_le_norm _).trans h2
      calc |a_str * ((Complex.log (F1r z)).im + (Complex.log (F2r z)).im) +
              b * ((Complex.log (F1r z)).re - (Complex.log (F2r z)).re)|
          ≤ |a_str * ((Complex.log (F1r z)).im + (Complex.log (F2r z)).im)| +
            |b * ((Complex.log (F1r z)).re - (Complex.log (F2r z)).re)| := abs_add_le _ _
        _ ≤ |a_str| * (|(Complex.log (F1r z)).im| + |(Complex.log (F2r z)).im|) +
            |b| * (|(Complex.log (F1r z)).re| + |(Complex.log (F2r z)).re|) := by
              rw [abs_mul, abs_mul]
              gcongr
              · exact abs_add_le _ _
              · exact abs_sub _ _
        _ ≤ |a_str| * (2 * (C_log / ‖z‖)) + |b| * (2 * (C_log / ‖z‖)) := by gcongr <;> linarith
        _ ≤ C_inf / ‖z‖ := by
            have hzpos : 0 < ‖z‖ := by linarith
            have hCnn : 0 ≤ C_log / ‖z‖ := by dsimp only [C_log, M_as]; positivity
            dsimp only [C_inf]
            rw [show 16 * (|a_str| + |b| + 1) * C_log / ‖z‖ = 16 * (|a_str| + |b| + 1) * (C_log / ‖z‖) by ring]
            nlinarith [abs_nonneg a_str, abs_nonneg b, hCnn]
  · intro z hz2R
    have hopenR : IsOpen {w : ℂ | R_inf < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hzR : R_inf < ‖z‖ := by linarith
    have hev : diffExt =ᶠ[𝓝 z] diffRefl :=
      Eventually.mono (hopenR.mem_nhds hzR) fun w hw => hdiff_eq_refl w hw
    rw [hev.fderiv_eq]
    have hd1 : ‖deriv (fun w => Complex.log (F1r w)) z‖ ≤ 8 * C_log / ‖z‖ ^ 2 :=
      norm_deriv_le_of_div_norm hR_inf_pos (by dsimp [C_log, M_as]; positivity) hL1r_d hL1r_bd hz2R
    have hd2 : ‖deriv (fun w => Complex.log (F2r w)) z‖ ≤ 8 * C_log / ‖z‖ ^ 2 :=
      norm_deriv_le_of_div_norm hR_inf_pos (by dsimp [C_log, M_as]; positivity) hL2r_d hL2r_bd hz2R
    -- Express `fderiv ℝ diffRefl z` in terms of `fderiv ℝ (re/im ∘ log ∘ F_i) z`
    have hf1 : DifferentiableAt ℝ (fun w => Complex.log (F1r w)) z :=
      (hL1r_d.differentiableAt (hopenR.mem_nhds hzR)).restrictScalars ℝ
    have hf2 : DifferentiableAt ℝ (fun w => Complex.log (F2r w)) z :=
      (hL2r_d.differentiableAt (hopenR.mem_nhds hzR)).restrictScalars ℝ
    have hfn_norm : ∀ f : ℂ → ℂ, DifferentiableAt ℂ f z →
        ‖fderiv ℝ (fun w => (f w).re) z‖ ≤ ‖deriv f z‖ ∧
        ‖fderiv ℝ (fun w => (f w).im) z‖ ≤ ‖deriv f z‖ := fun f hf => by
      have hre : HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
        Complex.reCLM.hasFDerivAt.comp z (hf.restrictScalars ℝ).hasFDerivAt
      have him : HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
        Complex.imCLM.hasFDerivAt.comp z (hf.restrictScalars ℝ).hasFDerivAt
      have hfd : ‖fderiv ℝ f z‖ = ‖deriv f z‖ := by
        have h1 := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
        rw [h1.fderiv]
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          simp [norm_mul, mul_comm]
        · have := ContinuousLinearMap.le_opNorm
            (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv f z)).restrictScalars ℝ) (1 : ℂ)
          simpa using this
      constructor
      · rw [hre.fderiv]
        calc ‖Complex.reCLM.comp (fderiv ℝ f z)‖ ≤ ‖Complex.reCLM‖ * ‖fderiv ℝ f z‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖deriv f z‖ := by rw [hfd, Complex.reCLM_norm]
          _ = ‖deriv f z‖ := one_mul _
      · rw [him.fderiv]
        calc ‖Complex.imCLM.comp (fderiv ℝ f z)‖ ≤ ‖Complex.imCLM‖ * ‖fderiv ℝ f z‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖deriv f z‖ := by rw [hfd, Complex.imCLM_norm]
          _ = ‖deriv f z‖ := one_mul _
    obtain ⟨hre1, him1⟩ := hfn_norm _ (hL1r_d.differentiableAt (hopenR.mem_nhds hzR))
    obtain ⟨hre2, him2⟩ := hfn_norm _ (hL2r_d.differentiableAt (hopenR.mem_nhds hzR))
    have hfd_re1 : DifferentiableAt ℝ (fun w => (Complex.log (F1r w)).re) z := Complex.reCLM.differentiableAt.comp z hf1
    have hfd_im1 : DifferentiableAt ℝ (fun w => (Complex.log (F1r w)).im) z := Complex.imCLM.differentiableAt.comp z hf1
    have hfd_re2 : DifferentiableAt ℝ (fun w => (Complex.log (F2r w)).re) z := Complex.reCLM.differentiableAt.comp z hf2
    have hfd_im2 : DifferentiableAt ℝ (fun w => (Complex.log (F2r w)).im) z := Complex.imCLM.differentiableAt.comp z hf2
    have hfd_eq : fderiv ℝ diffRefl z =
        a_str • (fderiv ℝ (fun w => (Complex.log (F1r w)).im) z + fderiv ℝ (fun w => (Complex.log (F2r w)).im) z) +
        b • (fderiv ℝ (fun w => (Complex.log (F1r w)).re) z - fderiv ℝ (fun w => (Complex.log (F2r w)).re) z) := by
      have h1 : HasFDerivAt diffRefl
          (a_str • (fderiv ℝ (fun w => (Complex.log (F1r w)).im) z + fderiv ℝ (fun w => (Complex.log (F2r w)).im) z) +
            b • (fderiv ℝ (fun w => (Complex.log (F1r w)).re) z - fderiv ℝ (fun w => (Complex.log (F2r w)).re) z)) z :=
        (((hfd_im1.hasFDerivAt.add hfd_im2.hasFDerivAt).const_smul a_str).add
          ((hfd_re1.hasFDerivAt.sub hfd_re2.hasFDerivAt).const_smul b))
      exact h1.fderiv
    rw [hfd_eq]
    calc ‖a_str • (fderiv ℝ (fun w => (Complex.log (F1r w)).im) z + fderiv ℝ (fun w => (Complex.log (F2r w)).im) z) +
            b • (fderiv ℝ (fun w => (Complex.log (F1r w)).re) z - fderiv ℝ (fun w => (Complex.log (F2r w)).re) z)‖
        ≤ ‖a_str • (fderiv ℝ (fun w => (Complex.log (F1r w)).im) z + fderiv ℝ (fun w => (Complex.log (F2r w)).im) z)‖ +
          ‖b • (fderiv ℝ (fun w => (Complex.log (F1r w)).re) z - fderiv ℝ (fun w => (Complex.log (F2r w)).re) z)‖ :=
            norm_add_le _ _
      _ ≤ |a_str| * (‖fderiv ℝ (fun w => (Complex.log (F1r w)).im) z‖ + ‖fderiv ℝ (fun w => (Complex.log (F2r w)).im) z‖) +
          |b| * (‖fderiv ℝ (fun w => (Complex.log (F1r w)).re) z‖ + ‖fderiv ℝ (fun w => (Complex.log (F2r w)).re) z‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
            · exact norm_add_le _ _
            · exact norm_sub_le _ _
      _ ≤ |a_str| * (2 * (8 * C_log / ‖z‖ ^ 2)) + |b| * (2 * (8 * C_log / ‖z‖ ^ 2)) := by
            gcongr <;> linarith
      _ ≤ C_inf / ‖z‖ ^ 2 := by
            have hCnn : 0 ≤ C_log / ‖z‖ ^ 2 := by dsimp only [C_log, M_as]; positivity
            have hLHS : |a_str| * (2 * (8 * C_log / ‖z‖ ^ 2)) + |b| * (2 * (8 * C_log / ‖z‖ ^ 2)) =
                16 * (|a_str| + |b|) * (C_log / ‖z‖ ^ 2) := by ring
            have hRHS : C_inf / ‖z‖ ^ 2 = 16 * (|a_str| + |b| + 1) * (C_log / ‖z‖ ^ 2) := by
              dsimp only [C_inf]; ring
            rw [hLHS, hRHS]
            nlinarith [hCnn]

end IGBlueprint.Lib.N24_1
