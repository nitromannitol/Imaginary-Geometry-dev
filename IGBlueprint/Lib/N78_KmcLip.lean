import IGBlueprint.Lib.N78_KmvBal
import IGBlueprint.Lib.N27_6FinKoe
import IGBlueprint.Lib.N11_1FinDec

/-!
# Node 78.1, convergence of the means: the equal Lipschitz bound

`mean_lip`: there is a constant `C` of the word alone such that at every time `s` and on every ball of radius `2 r` off the hull at `s`
the mean at `s` is Lipschitz with constant `C / r` on the ball of radius `r`. The bounded harmonic part is bounded by the heights of
the word (`abs_forceExt_le`), so its gradient is at most `8 B / r`; the logarithm of the derivative of the Loewner map has derivative at
most `koebeDistExp / r` (`klog_deriv`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos)

local notation "QH" => QuantumZipper.H

/-- A harmonic function of an analytic map is harmonic. -/
theorem harm_comp {u : ℂ → ℝ} {f : ℂ → ℂ} {y : ℂ} (hu : HarmonicAt u (f y)) (hf : AnalyticAt ℂ f y) :
    HarmonicAt (fun z => u (f z)) y := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hu.eventually
  have hu' : HarmonicOnNhd u (ball (f y) δ) := fun x hx => hb hx
  obtain ⟨g, hg, he⟩ := hu'.exists_analyticOnNhd_ball_re_eq
  have h1 : HarmonicAt (fun z => (g (f z)).re) y := ((hg _ (mem_ball_self hδ)).comp hf).harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).2 h1
  filter_upwards [hf.continuousAt (ball_mem_nhds _ hδ)] with z hz using (he hz).symm

/-- The Lipschitz bound for one time. -/
theorem coup_lip {W : ℝ → ℝ} (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t) (k : ℝ) {u : ℂ → ℝ} {B : ℝ} (hB : 0 < B)
    (hu : HarmonicOnNhd u QH) (hb : ∀ z ∈ QH, |u z| ≤ B) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball z (2 * r) ⊆ QH \ QuantumZipper.fwdHull W t) {y y' : ℂ} (hy : y ∈ ball z r) (hy' : y' ∈ ball z r) :
    |InteractingSLE.couplingMean k W t u y - InteractingSLE.couplingMean k W t u y'| ≤
      (8 * B + |QuantumZipper.chiC k| * koebeDistExp) / r * ‖y - y'‖ := by
  set O := QH \ QuantumZipper.fwdHull W t
  have hO : IsOpen O := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht
  have hd : DifferentiableOn ℂ (QuantumZipper.fwdMap W t) O := QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht
  have hi : InjOn (QuantumZipper.fwdMap W t) O := QuantumZipper.FwdHolo.injOn_fwdMap hW ht
  have hH : ∀ x ∈ O, QuantumZipper.fwdMap W t x ∈ QH := fun x hx =>
    InteractingSLE.Ito.im_fwdMap_pos hW ht hx ⟨ht, le_rfl⟩
  obtain ⟨hl, he⟩ := InteractingSLE.isDerivLog_fwdMap hW ht
  have hball : ∀ x ∈ ball z r, ball x r ⊆ O := fun x hx v hv => hsub (by
    rw [mem_ball] at hx hv ⊢
    linarith [dist_triangle v x z])
  have hsub1 : ball z r ⊆ O := (ball_subset_ball (by linarith)).trans hsub
  have hharm : HarmonicOnNhd (fun x => u (QuantumZipper.fwdMap W t x)) O := fun x hx =>
    harm_comp (hu _ (hH x hx)) (hd.analyticAt (hO.mem_nhds hx))
  have h1 : ‖u (QuantumZipper.fwdMap W t y) - u (QuantumZipper.fwdMap W t y')‖ ≤ 8 * B / r * ‖y - y'‖ :=
    (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => u (QuantumZipper.fwdMap W t x))
      (fun x hx => (hharm x (hsub1 hx)).1.differentiableAt (by norm_num))
      (fun x hx => N11_1FinDec.grad_ball hr hB (hharm.mono (hball x hx)) fun v hv => hb _ (hH v (hball x hx hv))) hy' hy
  have h2 : ‖QuantumZipper.logDerivFwd W t y - QuantumZipper.logDerivFwd W t y'‖ ≤ koebeDistExp / r * ‖y - y'‖ :=
    (convex_ball z r).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun x hx => hl.differentiableAt (hO.mem_nhds (hsub1 hx)))
      (fun x hx => N27_6Fin.klog_deriv hO hd hi hl.continuousOn he hr (hball x hx)) hy' hy
  have h3 : |(QuantumZipper.logDerivFwd W t y).im - (QuantumZipper.logDerivFwd W t y').im| ≤ koebeDistExp / r * ‖y - y'‖ := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h2
  have e : InteractingSLE.couplingMean k W t u y - InteractingSLE.couplingMean k W t u y' =
      (u (QuantumZipper.fwdMap W t y) - u (QuantumZipper.fwdMap W t y')) -
        QuantumZipper.chiC k * ((QuantumZipper.logDerivFwd W t y).im - (QuantumZipper.logDerivFwd W t y').im) := by
    unfold InteractingSLE.couplingMean
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  rw [Real.norm_eq_abs] at h1
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))).trans (le_of_eq ?_)
  ring

/-- **The equal Lipschitz bound.** -/
theorem mean_lip (k : ℝ) (w : Word) : ∃ C : ℝ, 0 < C ∧ ∀ {a : Stage}, Continuous (N78_Kmv.drv a) → ∀ (s : ℝ≥0) {z : ℂ} {r : ℝ},
    0 < r → ball z (2 * r) ⊆ QH \ QuantumZipper.fwdHull (N78_Kmv.drv a) s → ∀ {y y' : ℂ}, y ∈ ball z r → y' ∈ ball z r →
      |N4_5W.stageMean k w a s y - N4_5W.stageMean k w a s y'| ≤ C / r * ‖y - y'‖ := by
  set B : ℝ := |Real.pi / Real.sqrt k| * (3 + 2 * ∑ i, |w.ρL i| + ∑ i, |w.ρR i|) + 1 with hB
  have hB0 : 0 < B := by
    have h1 : 0 ≤ ∑ i, |w.ρL i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i, |w.ρR i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  refine ⟨8 * B + |QuantumZipper.chiC k| * koebeDistExp, by have := koebeDistExp_pos; positivity, ?_⟩
  intro a hW s z r hr hsub y y' hy hy'
  have h1 := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () s
  refine coup_lip hW s.coe_nonneg k hB0 h1.1 (fun x hx => ?_) hr hsub hy hy'
  have h2 := N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _) (N37_3K0.forceJumpSet_finite _ _) h1
    (InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k (InteractingSLE.Ito.weightWord w.ρL w.ρR) _ _)
  rw [h2 hx]
  exact (InteractingSLE.Impl.abs_forceExt_le k (InteractingSLE.Ito.weightWord w.ρL w.ρR) _ _ hx).trans
    (le_of_lt (lt_add_one (|Real.pi / √k| * (3 + 2 * ∑ i, |w.ρL i| + ∑ i, |w.ρR i|))))

end IGBlueprint.Lib.N78_Kmc
