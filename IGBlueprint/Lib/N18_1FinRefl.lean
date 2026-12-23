import IGBlueprint.Lib.N18_1FinLim
import InteractingSLE.Foundations.Loewner.Reflect
import InteractingSLE.Spec.Sec5.CrossRestartKernelSlitBase

/-!
# Node 18.1: the limit of the late estimate, on the right side

Reflection `z ↦ -conj z` of the pocket, of the approximations and of `Appr.close_lim`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal ComplexConjugate
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open InteractingSLE.LP (reflectC)
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

theorem refl_mem {z : ℂ} : reflectC z ∈ H ↔ z ∈ H := LP.reflectC_mem_H_iff

theorem dist_refl (z w : ℂ) : dist (reflectC z) (reflectC w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← LP.reflectC_sub]
  exact (norm_neg _).trans (RCLike.norm_conj _)

theorem norm_refl (z : ℂ) : ‖reflectC z‖ = ‖z‖ := by simp [reflectC]

theorem arg_refl {w : ℂ} (hw : w ∈ H) : arg (reflectC w) = π - arg w := by
  have h := arg_mem hw
  have e : reflectC w = -conj w := rfl
  have h1 : arg (conj w) = -arg w := by rw [arg_conj, ite_eq_right h.2.ne]
  rw [e, arg_neg_eq_arg_add_pi_of_im_neg (by rw [conj_im]; exact neg_neg_of_pos hw), h1]; ring

theorem alive_refl {W : ℝ → ℝ} {y q : ℝ} (h : Alive W (y : ℂ) q) : Alive (-W) ((-y : ℝ) : ℂ) q := by
  obtain ⟨v, hv⟩ := h
  exact ⟨_, by rw [← LP.reflectC_ofReal]; exact LP.isForwardSol_neg hv⟩

theorem alive_refl' {W : ℝ → ℝ} {y q : ℝ} (h : Alive (-W) (y : ℂ) q) : Alive W ((-y : ℝ) : ℂ) q := by
  simpa using alive_refl h

theorem map_refl_real (W : ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    (fwdMap (-W) q ((-y : ℝ) : ℂ)).re = -(fwdMap W q (y : ℂ)).re := by
  rw [← LP.reflectC_ofReal, LP.fwdMap_neg W hq, LP.re_reflectC]

theorem lEnd_refl (W : ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) : lEnd (-W) q = -rEnd W q := by
  unfold lEnd rEnd
  rw [← Real.sSup_neg]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, hal, rfl⟩
    refine ⟨-y, by linarith, alive_refl' hal, ?_⟩
    have := map_refl_real W hq (-y)
    rw [neg_neg] at this
    rw [this]; ring
  · rintro ⟨y, hy, hal, he⟩
    refine ⟨-y, by linarith, alive_refl hal, ?_⟩
    rw [map_refl_real W hq, ← he, neg_neg]

theorem rEnd_refl (W : ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) : rEnd (-W) q = -lEnd W q := by
  have := lEnd_refl (-W) hq
  rw [neg_neg] at this
  rw [this, neg_neg]

theorem hull_refl {W : ℝ → ℝ} {q : ℝ} {z : ℂ} : reflectC z ∈ fwdHull (-W) q ↔ z ∈ fwdHull W q := by
  rw [LP.fwdHull_neg]
  exact LP.reflectC_injective.mem_set_image

theorem image_refl (η : ℝ → ℂ) (S : Set ℝ) : (fun t => reflectC (η t)) '' S = reflectC '' (η '' S) :=
  (image_image reflectC η S).symm

theorem tail_refl {W : ℝ → ℝ} {η : ℝ → ℂ} (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q u : ℝ}
    (hq : 0 ≤ q) (hu : 0 ≤ u) : tail (-W) q u = reflectC (tail W q u) := by
  have h1 := Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace (tail_trace tr hW hW0 hq)
  have e : -shiftDrive W q = shiftDrive (-W) q := by
    funext r; simp only [Pi.neg_apply, shiftDrive]; ring
  rw [e] at h1
  exact h1.loewnerTip_eq (QuantumZipper.RS.continuous_shiftDrive hW.neg q) (shiftDrive_zero _ _) hu

theorem Pkt.refl {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {z : ℂ} (P : Pkt W η T z) :
    Pkt (-W) (fun t => reflectC (η t)) T (reflectC z) where
  hW := P.hW.neg
  hW0 := by rw [Pi.neg_apply, P.hW0, neg_zero]
  tr := Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace P.tr
  cover x := by
    obtain ⟨t, ht, he⟩ := P.cover (-x)
    exact ⟨t, ht, by rw [he, LP.reflectC_ofReal, neg_neg]⟩
  hT := P.hT
  mem := hull_refl.2 P.mem
  out q hq hqT h := P.out q hq hqT (hull_refl.1 h)
  off h := by
    rw [image_refl, LP.reflectC_injective.mem_set_image] at h
    exact P.off h

theorem Appr.refl {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn) :
    Appr (-W) (fun t => reflectC (η t)) (fun n => -Wn n) (fun n t => reflectC (ηn n t)) where
  hW n := (A.hW n).neg
  hW0 n := by rw [Pi.neg_apply, A.hW0, neg_zero]
  tr n := Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace (A.tr n)
  inj n := LP.reflectC_injective.comp_injOn (A.inj n)
  inH n t ht := refl_mem.2 (A.inH n t ht)
  conv S hS := by
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (A.conv S hS) e he] with n hn t ht
    rw [dist_refl]; exact hn t ht
  drv S hS := by
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (A.drv S hS) e he] with n hn t ht
    rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg]; exact hn t ht
  esc R := by
    obtain ⟨S, hS, h⟩ := A.esc R
    exact ⟨S, hS, h.mono fun n hn t ht => by rw [norm_refl]; exact hn t ht⟩

/-- **The limit of the late estimate**, on the right side. -/
theorem Appr.close_lim_right {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
    {T : ℝ} {z : ℂ} (P : Pkt W η T z)
    (hout : ∀ n t, 0 ≤ t → z ∈ H \ fwdHull (Wn n) t)
    (hright : ∀ n, Tendsto (fun t => arg (fwdMap (Wn n) t z)) atTop (𝓝 0))
    (hmiss : ∀ q : NNRat, ∀ᵐ x : ℝ, x ∈ Ioo (lEnd W q) (rEnd W q) → ∀ u, 0 ≤ u → tail W q u ≠ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, 0 ≤ q ∧ q < T ∧ ∃ r₀, 0 < r₀ ∧ (∀ y, dist y z < r₀ → ∀ t, 0 ≤ t → t < T → y ∈ H \ fwdHull W t) ∧
      (∀ t, q ≤ t → t < T → ∀ y, dist y z < r₀ → arg (fwdMap W t y) ≤ ε ∧
        |(logDerivFwd W t y).im - (logDerivFwd W q y).im| ≤ ε ∧ π - ε ≤ arg (fwdMap W t y - rEnd W t)) ∧
      ∀ᶠ n in atTop, ∀ t, q ≤ t → |(logDerivFwd (Wn n) t z).im - (logDerivFwd W q z).im| ≤ 2 * ε := by
  have hl : ∀ n, Tendsto (fun t => arg (fwdMap (-Wn n) t (reflectC z))) atTop (𝓝 π) := fun n => by
    have h1 := (hright n).const_sub π
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [LP.fwdMap_neg _ ht]
    exact (arg_refl (QuantumZipper.FwdHolo.mapsTo_fwdMap (A.hW n) ht (hout n t ht))).symm
  have hm : ∀ q : NNRat, ∀ᵐ x : ℝ, x ∈ Ioo (lEnd (-W) q) (rEnd (-W) q) → ∀ u, 0 ≤ u → tail (-W) q u ≠ x := by
    intro q
    have hq : (0 : ℝ) ≤ (q : ℝ) := q.cast_nonneg
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (hmiss q)
    filter_upwards [h1] with x hx hxI u hu he
    rw [lEnd_refl W hq, rEnd_refl W hq] at hxI
    refine hx ⟨by linarith [hxI.2], by linarith [hxI.1]⟩ u hu ?_
    rw [tail_refl P.tr P.hW P.hW0 hq hu] at he
    have h2 := congrArg reflectC he
    rwa [LP.reflectC_reflectC, LP.reflectC_ofReal] at h2
  obtain ⟨q, hq0, hqT, r₀, hr₀, hb, hlim, hev⟩ := A.refl.close_lim P.refl hl hm hε
  have hbz : ∀ y, dist y z < r₀ → ∀ t, 0 ≤ t → t < T → y ∈ H \ fwdHull W t := fun y hy t ht htT => by
    have h1 := P.refl.out_hull ht htT (hb (reflectC y) (by rwa [dist_refl]))
    exact ⟨refl_mem.1 h1.1, fun h => h1.2 (hull_refl.2 h)⟩
  refine ⟨q, hq0, hqT, r₀, hr₀, hbz, fun t ht htT y hy => ?_, ?_⟩
  · have ht0 := hq0.trans ht
    obtain ⟨h1, h2, h3⟩ := hlim t ht htT (reflectC y) (by rwa [dist_refl])
    have hy' := QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW ht0 (hbz y hy t ht0 htT)
    rw [LP.fwdMap_neg _ ht0, arg_refl hy'] at h1
    rw [LP.im_logDerivFwd_neg _ ht0, LP.im_logDerivFwd_neg _ hq0] at h2
    rw [LP.fwdMap_neg _ ht0, lEnd_refl W ht0, ← LP.reflectC_ofReal, ← LP.reflectC_sub,
      arg_refl (sub_mem_H hy' _)] at h3
    refine ⟨by linarith, ?_, by linarith⟩
    rw [abs_sub_comm]
    convert h2 using 2; ring
  · filter_upwards [hev] with n hn t ht
    have h2 := hn t ht
    rw [LP.im_logDerivFwd_neg _ (hq0.trans ht), LP.im_logDerivFwd_neg _ hq0] at h2
    rw [abs_sub_comm]
    convert h2 using 2; ring

end IGBlueprint.Lib.N18_1Fin
