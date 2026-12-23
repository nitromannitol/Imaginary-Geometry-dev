import IGBlueprint.Lib.N33_1FinIRig
import InteractingSLE.Spec.Coupling.GreenEnergy
import InteractingSLE.Spec.Coupling.WholeField2Kernel
import InteractingSLE.Spec.Coupling.MartMeansPath
import InteractingSLE.GFF.LocalSets.PointVariance
import QuantumZipper.Proofs.RS.OnePointFinalKoebe

/-!
# Node 33.1: the bump at `u`

`ball_live`: a ball around `u` whose radius depends on `T` only survives up to the radial time `T`. `bump_energy`: the
variance of the field at a radial bump of mass `m` decreases by `m² t` up to the radial time `t`. `innov_eq`: the innovation
of the radial path is the decrease of the mean at `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open QuantumZipper.FwdClock (fwdLogCR)
open IGBlueprint.Lib.N6_3 (seeded)
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos bumpTest)
open InteractingSLE.Coupling (kCoef)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {K : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {W : ℝ → ℝ} {u : ℂ} {τ : ℝ}

/-- The radius of the bump which survives up to `T`. -/
def bd (u : ℂ) (T : ℝ) : ℝ := QuantumZipper.CA.Koebe.koebeCovConst * (u.im * Real.exp (-T)) / 2

theorem bd_pos (hu : 0 < u.im) (T : ℝ) : 0 < bd u T := by
  have := QuantumZipper.CA.Koebe.koebeCovConst_pos
  unfold bd; positivity

namespace Blow

variable (h : Blow W u τ)
include h

open QuantumZipper QuantumZipper.RS in
/-- **A ball around `u` survives.** -/
theorem ball_live {T : ℝ} (hT : 0 ≤ T) : closedBall u (bd u T) ⊆ QuantumZipper.H \ fwdHull W (tm W u T) := by
  set s := tm W u T
  have hs : 0 ≤ s := h.tm_nonneg hT
  have hz := h.alive hT
  have hW := h.cont
  have hW0 := h.zero
  have hgz : fwdMap W s u ∈ QuantumZipper.H := FwdHolo.mapsTo_fwdMap hW hs hz
  have hfg : fwdMapInv W s (fwdMap W s u) = u := fwdMapInv_fwdMap hW hW0 hs hz
  have hg := FwdHolo.hasDerivAt_fwdMap hW hs hz
  have hf : HasDerivAt (fwdMapInv W s) (deriv (fwdMapInv W s) (fwdMap W s u)) (fwdMap W s u) :=
    (differentiableAt_fwdMapInv hW hW0 hs hgz).hasDerivAt
  have hopen : IsOpen (QuantumZipper.H \ fwdHull W s) := FwdHolo.isOpen_compl_fwdHull hW hs
  have hcomp : HasDerivAt (fwdMapInv W s ∘ fwdMap W s)
      (deriv (fwdMapInv W s) (fwdMap W s u) * Complex.exp (logDerivFwd W s u)) u := hf.comp u hg
  have hid : HasDerivAt (fwdMapInv W s ∘ fwdMap W s) 1 u := by
    refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact fwdMapInv_fwdMap hW hW0 hs hw
  have hprod := hcomp.unique hid
  have hnorm : ‖deriv (fwdMapInv W s) (fwdMap W s u)‖ = Real.exp (-(logDerivFwd W s u).re) := by
    have h1 := congrArg norm hprod
    rw [norm_mul, Complex.norm_exp, norm_one] at h1
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left h1
  have hK := CA.Koebe.infDist_compl_image_ge (differentiableOn_fwdMapInv hW hW0 hs)
    (injOn_fwdMapInv hW hW0 hs) (z := fwdMap W s u) hgz
  have himg : fwdMapInv W s '' {z : ℂ | 0 < z.im} = QuantumZipper.H \ fwdHull W s := image_fwdMapInv_H hW hW0 hs
  rw [hfg, himg, hnorm] at hK
  have hexp : u.im * Real.exp (-T) = (fwdMap W s u).im * Real.exp (-(logDerivFwd W s u).re) := by
    have h1 : ck W u s = T := h.ck_tm hT
    have hg' : 0 < (fwdMap W s u).im := hgz
    have h2 : -T = Real.log (fwdMap W s u).im - (logDerivFwd W s u).re - Real.log u.im := by
      rw [← h1, ck, fwdLogCR]; ring
    rw [h2, Real.exp_sub, Real.exp_sub, Real.exp_log hg', Real.exp_log h.mem, Real.exp_neg]
    field_simp [h.mem.ne']
  have hp := bd_pos h.mem T
  intro z hz'
  by_contra hn
  have h3 := infDist_le_dist_of_mem (x := u) (show z ∈ (QuantumZipper.H \ fwdHull W s)ᶜ from hn)
  rw [mem_closedBall, dist_comm] at hz'
  have h4 : 2 * bd u T ≤ infDist u (QuantumZipper.H \ fwdHull W s)ᶜ := by
    refine le_trans (le_of_eq ?_) hK
    unfold bd; rw [hexp]; ring
  linarith

/-- The kernel of the flow is harmonic off the hull. -/
theorem kCoef_harm {s : ℝ} (hs : 0 ≤ s) : InnerProductSpace.HarmonicOnNhd (kCoef W s) (QuantumZipper.H \ fwdHull W s) := by
  intro y hy
  have hU : IsOpen (QuantumZipper.H \ fwdHull W s) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull h.cont hs
  have hfa : AnalyticAt ℂ (fwdMap W s) y :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap h.cont hs).analyticAt (hU.mem_nhds hy)
  have hne : fwdMap W s y ≠ 0 := fun e => by
    have h1 : 0 < (fwdMap W s y).im := QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont hs hy
    rw [e] at h1; simp at h1
  exact (analyticAt_const.div hfa hne).harmonicAt_im

omit h in
theorem hull_mono' {s t : ℝ} (hst : s ≤ t) : fwdHull W s ⊆ fwdHull W t := QuantumZipper.fwdHull_mono.1 hst

/-- **The decrease of the variance at the bump.** -/
theorem bump_energy {T t : ℝ} (ht : t ∈ Icc 0 T) (c : ℝ) :
    loewnerGreenEnergy W 0 (c • bumpFun u (bd u T)) - loewnerGreenEnergy W (tm W u t) (c • bumpFun u (bd u T)) =
      (c * (bd u T ^ 2 * bumpMass)) ^ 2 * t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hd := bd_pos h.mem T
  have hφc : Continuous (c • bumpFun u (bd u T)) := (GFF.contDiff_bumpFun u _).continuous.const_smul c
  have hφs : HasCompactSupport (c • bumpFun u (bd u T)) := (GFF.hasCompactSupport_bumpFun hd).smul_left (f := fun _ => c)
  have hsub : tsupport (c • bumpFun u (bd u T)) ⊆ closedBall u (bd u T) :=
    (tsupport_smul_subset_right (fun _ => c) _).trans (GFF.tsupport_bumpFun_subset hd)
  have hTm := h.tm_nonneg hT
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ Coupling.IsProtected W (tm W u T) δ (tsupport (c • bumpFun u (bd u T))) := by
    have hc : ContinuousOn (fun z => (fwdMap W (tm W u T) z).im) (closedBall u (bd u T)) :=
      Complex.continuous_im.comp_continuousOn
        ((QuantumZipper.FwdHolo.differentiableOn_fwdMap h.cont hTm).continuousOn.mono (h.ball_live hT))
    obtain ⟨z, hz, hm⟩ := (isCompact_closedBall u (bd u T)).exists_isMinOn ⟨u, mem_closedBall_self hd.le⟩ hc
    exact ⟨_, QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont hTm (h.ball_live hT hz),
      fun y hy => ⟨h.ball_live hT (hsub hy), hm (hsub hy)⟩⟩
  have htm := h.tm_mem ht
  rw [Coupling.loewnerGreenEnergy_sub_eq_integral hφc hφs hδ' h.cont hTm hδ le_rfl htm.1 htm.2]
  have e : ∀ s ∈ uIcc 0 (tm W u t), (∫ z, (c • bumpFun u (bd u T)) z * kCoef W s z) ^ 2 =
      (c * (bd u T ^ 2 * bumpMass)) ^ 2 * sp W u s := by
    intro s hs
    rw [uIcc_of_le htm.1] at hs
    have h1 := GFF.integral_mul_bumpFun_of_harmonic (QuantumZipper.FwdHolo.isOpen_compl_fwdHull h.cont hs.1)
      (h.kCoef_harm hs.1) hd ((h.ball_live hT).trans fun z hz => ⟨hz.1, fun h' => hz.2 (hull_mono' (hs.2.trans htm.2) h')⟩)
    have h2 : (∫ z, (c • bumpFun u (bd u T)) z * kCoef W s z) = c * ∫ z, kCoef W s z * bumpFun u (bd u T) z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    rw [h2, h1]
    have h3 : kCoef W s u ^ 2 = sp W u s := by
      unfold kCoef sp
      rw [Complex.div_im, ← Complex.sq_norm, show ‖fwdMap W s u‖ ^ 4 = (‖fwdMap W s u‖ ^ 2) ^ 2 by ring]
      simp
      ring
    rw [← h3]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
  congr 1
  have hc := h.ck_cont htm.1 (h.tm_lt ht.1)
  have h5 : ∫ s in (0 : ℝ)..tm W u t, sp W u s = ck W u (tm W u t) - ck W u 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htm.1 hc (fun s hs => ?_) ?_
    · exact ((ck_deriv h.cont htm.1 (h.alive ht.1) (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
    · have hk : ContinuousOn (sp W u) (Icc 0 (tm W u t)) := by
        have h6 := Ito.continuousOn_fwdMap_time' h.cont htm.1 (h.alive ht.1)
        refine ContinuousOn.div (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn h6).pow 2))
          (h6.norm.pow 4) fun s hs => ?_
        have h7 := Ito.im_fwdMap_pos h.cont htm.1 (h.alive ht.1) hs
        have : fwdMap W s u ≠ 0 := fun e => by rw [e] at h7; simp at h7
        positivity
      exact (hk.mono (by rw [uIcc_of_le htm.1])).intervalIntegrable
  rw [h5, h.ck_tm ht.1, h.ck_zero, sub_zero]

omit h in
/-- **The innovation is the decrease of the mean at `u`.** -/
theorem innov_eq (hc : Chord K w a b) (h : Blow a.realDriver u τ) (hK : 0 < K)
    (hstr : (w.circular K u).strength K = 0) (t : ℝ≥0) :
    (rad a w u).innovation (w.circular K u) K 0 t = chMean K w a 0 u - chMean K w a (tm a.realDriver u t) u := by
  have key : ∀ s : ℝ≥0, chMean K w a (tm a.realDriver u s) u = -(chi K * (2 * π)) - π / Real.sqrt K -
      (rW a.realDriver u s + (∑ i : (w.circular K u).Idx, (w.circular K u).ρ i * (rad a w u).V i.val s) / 2) /
        Real.sqrt K := fun s => by
    have h0 : (0 : ℂ) ∈ radialDomain (rW a.realDriver u) s := by
      rw [h.dom_iff s (Metric.mem_ball_self one_pos), show dh u 0 = u by simp [dh]]
      exact (h.alive s.coe_nonneg).2
    have hm : radialMap (rW a.realDriver u) s 0 = 0 := RadGen.radialMap_zero (h.rW_cont.comp continuous_real_toNNReal).continuousOn
    have h1 := mean_cut h hK hstr 0 s h0
    have ha : ∀ x, N24_1Fin.ang x 0 = 0 := fun x => by simp [N24_1Fin.ang]
    rw [hm, show dh u 0 = u by simp [dh]] at h1
    simp only [N24_1Fin.cHarm, ha, mul_zero, add_zero, Finset.sum_const_zero, sub_zero, zero_add, zero_sub] at h1
    have h2 : (logDerivFwd a.realDriver (tm a.realDriver u s) u).im = fullTurn - rTh a.realDriver u s := by
      rw [rTh, dl]; ring
    rw [chMean, h2]
    unfold fullTurn
    linarith [h1]
  have h0 := key 0
  rw [NNReal.coe_zero, h.tm_zero] at h0
  rw [h0, key t, Radial.innovation, zero_mul, sub_zero]
  have hw : (w.circular K u).w = rW a.realDriver u 0 := h.rW_zero.symm
  have hV : ∀ i : (w.circular K u).Idx, cotInt ((rad a w u).gap (w.circular K u) i) t =
      (rad a w u).V i.val t - (rad a w u).V i.val 0 := fun i => by
    obtain ⟨he, ho⟩ := rad_entry hc h i
    have hg : (rad a w u).gap (w.circular K u) i = fun s => (rad a w u).V i.val s - (rad a w u).W s := by
      funext s; unfold Radial.gap; rw [ho, add_zero]
    have e1 := he.eq t
    have e0 := he.eq 0
    simp only [cotInt, NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at e0
    rw [hg, e1, e0]; simp
  simp only [hV]
  rw [hw]
  show (rW a.realDriver u t - _ + _) / _ = _
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end Blow

end IGBlueprint.Lib.N33_1Fin
