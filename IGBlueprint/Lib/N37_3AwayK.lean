import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N37_3Kern0G

/-!
# Node 37.3: the energy clause for the mean `u₀`, and the kernel clause

* `awayEnergy_mean`: for every stage with continuous driver from `0`, the energy clause of
  `carried` holds at the lifetime for the mean `u₀ = w.mean k`;
* `kernel_mean`: the kernel clause of `RootData.graph` for `u₀`, for a measurable stage graph of
  IG I's coupling with continuous drivers and marks from `0`, given only the trace almost surely
  (`kernel_u0` with its energy hypothesis discharged).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate NNReal ENNReal

namespace IGBlueprint.Lib.N37_3A

open IGBlueprint QuantumZipper

/-- **The energy clause of `carried` for the mean `u₀`.** -/
theorem decay_mean {k : ℝ} (hk : 0 < k) (w : Word) {a : Stage} (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) :
    ∃ (Φ : ℂ → ℂ) (R : ℝ), Decay Φ ∧ ∀ z ∈ H, R < ‖z‖ →
      (N37_3K0.meanK k w a -
      hvalue (a.active k (regular hWin (w.mean k)) (N37_3K0.lifeT a))) z = (Φ z).im := by
  set Wd := a.toDrive.realDriver with hWd_def
  have hWd : Continuous Wd := hW.comp continuous_real_toNNReal
  have hWd0 : Wd 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hW0
  set s := N37_3K0.lifeT a with hs_def
  have hT : (0 : ℝ) ≤ (s : ℝ) := s.2
  obtain ⟨R, C, f, hR, hC, hder, hinv, hdisp, hconj⟩ := N37_3F.exists_extF hWd hWd0 hT
  obtain ⟨R2, hR2⟩ := logDerivFwd_small hWd hWd0 hT
  have hdA : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ f z := fun z hz => (hder z hz).differentiableAt
  have hdiff : DifferentiableOn ℂ f {z | R < ‖z‖} := fun z hz => (hdA z hz).differentiableWithinAt
  set lr : ℝ → ℝ → ℂ → ℂ := fun p q z => log ((z - p) / (f z - q)) with hlr
  set Φ : ℂ → ℂ := fun z => ((-1 / Real.sqrt k : ℝ) : ℂ) *
      (((2 : ℝ) : ℂ) * lr 0 0 z + ∑ i, ((w.ρL i : ℝ) : ℂ) *
          lr (min 0 (N37_3K0.vL w a i)) (min 0 (w.xL i)) z +
        ∑ j, ((w.ρR j : ℝ) : ℂ) * lr (max 0 (N37_3K0.vR w a j)) (max 0 (w.xR j)) z) +
      ((chi k : ℝ) : ℂ) * log (deriv f z) with hΦd
  have hL := decay_logratio hR hC hdA hdisp hconj
  have hΦ : Decay Φ :=
    (((((hL 0 0).smul 2).add (decay_sum Finset.univ _ fun i _ => (hL _ _).smul (w.ρL i))).add
      (decay_sum Finset.univ _ fun j _ => (hL _ _).smul (w.ρR j))).smul (-1 / Real.sqrt k)).add
      ((decay_logderiv hR hC hdiff hdisp hconj).smul (chi k))
  refine ⟨Φ, max R (R2 + C), hΦ, fun z hz hzR => ?_⟩
  have hzR' : R < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzR
  have hfz : f z = fwdMapInv Wd s z := hinv z hz hzR'
  have hmem : f z ∈ H \ fwdHull Wd s := by
    rw [hfz]; exact RS.fwdMapInv_mem_compl_fwdHull hWd hWd0 hT hz
  have hnf : R2 < ‖f z‖ := by
    have h1 := hdisp z hzR'
    have h2 := norm_sub_norm_le z (z - f z)
    rw [sub_sub_cancel, norm_sub_rev] at h2
    have := le_max_right R (R2 + C)
    linarith
  have hLs := hR2 _ hmem hnf
  have hlog : log (deriv f z) = -(logDerivFwd Wd s (f z)) := by
    rw [(hder z hzR').deriv, ← Complex.exp_neg]
    have hi := Complex.abs_im_le_norm (-(logDerivFwd Wd s (f z)))
    rw [norm_neg] at hi
    have hpi := Real.pi_gt_three
    exact Complex.log_exp (by rw [abs_le] at hi; linarith) (by rw [abs_le] at hi; linarith)
  have hfH : 0 < (f z).im := hmem.1
  rw [Pi.sub_apply, hvalue_active a hWd hWd0 k (harmonic_mean w k) s hz]
  simp only [transMean, N37_3.logTerm]
  rw [eqOn_mean w k (RS.fwdMapInv_mem_H hWd hWd0 hT hz), ← hfz]
  show InteractingSLE.Impl.forceExt k (InteractingSLE.Ito.weightWord w.ρL w.ρR)
      (N37_3K0.vL w a) (N37_3K0.vR w a) z -
      (InteractingSLE.Impl.forceExt k (InteractingSLE.Ito.weightWord w.ρL w.ρR) w.xL w.xR (f z) +
        chi k * (logDerivFwd Wd s (f z)).im) = _
  rw [← sub_sub, forceExt_sub hk (InteractingSLE.Ito.weightWord w.ρL w.ρR) (N37_3K0.vL w a) w.xL
    (N37_3K0.vR w a) w.xR hz hfH]
  simp only [hΦd, hlr, add_im, im_ofReal_mul, Complex.im_sum, hlog, neg_im]
  have eL : (InteractingSLE.Ito.weightWord w.ρL w.ρR).ρL = w.ρL := rfl
  have eR : (InteractingSLE.Ito.weightWord w.ρL w.ρR).ρR = w.ρR := rfl
  rw [eL, eR, mul_neg, ← sub_eq_add_neg]
  rfl

theorem awayEnergy_mean {k : ℝ} (hk : 0 < k) (w : Word) {a : Stage} (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) :
    awayEnergy (RootData.span a (N37_3K0.lifeT a)) (N37_3K0.meanK k w a -
      hvalue (a.active k (regular hWin (w.mean k)) (N37_3K0.lifeT a))) := by
  obtain ⟨Φ, R, hΦ, he⟩ := decay_mean hk w hW hW0
  exact awayEnergy_of_decay (Metric.isBounded_Icc _ _) hΦ he

/-- **The kernel clause for the mean `u₀`**, given the trace almost surely. -/
theorem kernel_mean {d : RootData} (hk : 0 < d.k) (hw : d.word.ready)
    {G : HField → Stage} (hGm : Measurable G) (hW : ∀ g, Continuous (G g).W)
    (hV : ∀ g e i, Continuous ((G g).V e i)) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1)
    (htr : ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k), d.trace (G g)) :
    d.kernel (d.word.mean d.k) G := by
  refine N37_3K0.kernel_u0 hk hw hGm hW hV hW0 hGX htr fun S hS => ?_
  have hrec := N37_3Rec.recovers_stopped hGm htr hS.1
  have hZ : AEMeasurable (fun g => RootData.stopped (G g) (S (G g)))
      ((gffLaw hWin (d.word.mean d.k)).restrict {g | (S (G g) : ℝ≥0∞) < (G g).life}) := by
    obtain ⟨hin, f, hf, hfe⟩ := hrec
    exact (hf.comp_aemeasurable hin).congr hfe
  have hmeas : MeasurableSet {a : Stage | N37_3Stage.DriveCont a ∧ a.W 0 = 0} :=
    N37_3Stage.measurableSet_driveCont.inter
      (measurableSet_eq_fun (N37_3Stage.measurable_W_at 0) measurable_const)
  have hc := (ae_map_iff hZ hmeas).2 (Eventually.of_forall fun g =>
    ⟨⟨N37_3K0.continuous_stopped_W (hW g) _, N37_3K0.continuous_stopped_V (hV g) _⟩, by
      show (G g).W (min (S (G g)) 0) = 0
      have h0 : min (S (G g)) 0 = 0 := min_eq_right bot_le
      rw [h0]
      exact hW0 g⟩)
  filter_upwards [hc] with a ha
  exact awayEnergy_mean hk d.word ha.1.1 ha.2

end IGBlueprint.Lib.N37_3A
