import IGBlueprint.Lib.N18_1FinEnds
import InteractingSLE.Foundations.Loewner.YuanSimpleApproxTrans

/-!
# Node 18.1: simple approximations of a trace, in the chart of a fixed time

`Appr W η Wn ηn`: simple traces `ηn` converge to `η`, with their drivers, uniformly on compact time
intervals and with a uniform escape to infinity. The part of `ηn` after the time `q`, read in the chart
of `q`, avoids every compact part of the half-plane avoided by the limit.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

/-- The trace after the time `q`, in the centred chart of `q`. -/
def tail (W : ℝ → ℝ) (q u : ℝ) : ℂ := loewnerTip (shiftDrive W q) u

section Trace

variable {W : ℝ → ℝ} {η : ℝ → ℂ}

theorem tr_bext_eq (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) {ζ : ℂ}
    (hζ : ζ ∈ H) : bext W q ζ = fwdMapInv W q ζ := by
  obtain ⟨F, hF, hFc, -⟩ := tr.exists_extension hW hW0 hq
  refine extendFrom_eq (by rw [closure_H]; exact QuantumZipper.H_subset_Hbar hζ) ?_
  exact ContinuousWithinAt.congr ((hFc ζ (QuantumZipper.H_subset_Hbar hζ)).mono QuantumZipper.H_subset_Hbar)
    (fun y hy => (hF hy).symm) (hF hζ).symm

theorem tr_bext_cont (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) :
    ContinuousOn (bext W q) Hbar :=
  continuousOn_extendFrom (f := fwdMapInv W q) (A := H) (B := Hbar) (by rw [closure_H])
    (tr.hasBdryLimits hW hW0 hq)

theorem tr_bext_norm (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q M : ℝ} (hq : 0 ≤ q)
    (hM : ∀ r ∈ Icc (0 : ℝ) q, |W r| ≤ M) {ζ : ℂ} (hζ : ζ ∈ Hbar) :
    ‖bext W q ζ - ζ‖ ≤ 24 * M + 8 * Real.sqrt q := by
  have hNe : (𝓝[H] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_H])
  have h1 : Tendsto (fun v => ‖bext W q v - v‖) (𝓝[H] ζ) (𝓝 ‖bext W q ζ - ζ‖) :=
    (((tr_bext_cont tr hW hW0 hq) ζ hζ).mono QuantumZipper.H_subset_Hbar |>.sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [tr_bext_eq tr hW hW0 hq hv]
  exact InteractingSLE.norm_fwdMapInv_sub_le hW hW0 hq hM hv

theorem tail_mem (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q u : ℝ} (hq : 0 ≤ q)
    (hu : 0 ≤ u) : tail W q u ∈ Hbar := (tr.extendFrom_shift_tip hW hW0 hq hu).1

theorem tail_bext (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q u : ℝ} (hq : 0 ≤ q)
    (hu : 0 ≤ u) : bext W q (tail W q u) = η (q + u) := (tr.extendFrom_shift_tip hW hW0 hq hu).2.1

theorem tail_trace (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) :
    IsLoewnerTrace (shiftDrive W q) (tail W q) := YuanSimpleApprox.isLoewnerTrace_shift' tr hW hW0 hq

/-- A point of the half-plane is on the tail as soon as its image is on the trace after `q`. -/
theorem tail_eq (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q u : ℝ} (hq : 0 ≤ q)
    (hu : 0 ≤ u) {ζ : ℂ} (hζ : ζ ∈ H) (h : bext W q ζ = η (q + u)) : tail W q u = ζ := by
  have h1 := tail_mem tr hW hW0 hq hu
  have h2 := tail_bext tr hW hW0 hq hu
  have h3 : bext W q ζ ∈ H \ fwdHull W q := by
    rw [tr_bext_eq tr hW hW0 hq hζ]; exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hq hζ
  have hi : 0 ≤ (tail W q u).im := h1
  rcases hi.eq_or_lt with h0 | h0
  · exfalso
    refine tr.extendFrom_not_mem hW hW0 hq h0.symm ?_
    rw [h, ← h2] at h3
    exact h3
  · rw [← h2, tr_bext_eq tr hW hW0 hq hζ, tr_bext_eq tr hW hW0 hq h0] at h
    exact (QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hq hζ h0 h).symm

end Trace

/-- The inverse maps depend continuously on the driver, uniformly at a positive height. -/
theorem inv_close {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W') (hW0' : W' 0 = 0)
    {q ε δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (h : ∀ r ∈ Icc (0 : ℝ) q, |W r - W' r| ≤ ε) {ζ : ℂ} (hζ : δ ≤ ζ.im) :
    ‖fwdMapInv W q ζ - fwdMapInv W' q ζ‖ ≤ 2 * ε * Real.exp (2 * q / δ ^ 2) := by
  have hζ0 : 0 < ζ.im := hδ.trans_le hζ
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 ⟨le_rfl, hq⟩)
  rw [QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 hq hζ0,
    QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev W' hW' hW0' hq hζ0]
  refine (QuantumZipper.ReverseFlow.norm_revMap_sub_revMap_le _ _ (by fun_prop) (by fun_prop) ζ hζ0 hq (ε := 2 * ε)
    fun r hr => ?_).trans ?_
  · have h1 := h (q - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 := h q ⟨hq, le_rfl⟩
    calc |W (q - r) - W q - (W' (q - r) - W' q)| = |(W (q - r) - W' (q - r)) - (W q - W' q)| := by ring_nf
      _ ≤ ε + ε := (abs_sub _ _).trans (add_le_add h1 h2)
      _ = 2 * ε := by ring
  · gcongr

/-- Simple traces converging to `η` with their drivers. -/
structure Appr (W : ℝ → ℝ) (η : ℝ → ℂ) (Wn : ℕ → ℝ → ℝ) (ηn : ℕ → ℝ → ℂ) : Prop where
  hW : ∀ n, Continuous (Wn n)
  hW0 : ∀ n, Wn n 0 = 0
  tr : ∀ n, IsLoewnerTrace (Wn n) (ηn n)
  inj : ∀ n, InjOn (ηn n) (Ici 0)
  inH : ∀ n, ∀ t, 0 < t → ηn n t ∈ H
  conv : ∀ S, 0 ≤ S → TendstoUniformlyOn ηn η atTop (Icc 0 S)
  drv : ∀ S, 0 ≤ S → TendstoUniformlyOn Wn W atTop (Icc 0 S)
  esc : ∀ R : ℝ, ∃ S, 0 ≤ S ∧ ∀ᶠ n in atTop, ∀ t, S ≤ t → R ≤ ‖ηn n t‖

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

theorem close {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) S, |W r - Wn n r| ≤ ε := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (A.drv S hS)) ε hε] with n hn r hr
  have := hn r hr
  rw [Real.dist_eq] at this
  exact this.le

theorem bound (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) : ∃ M, 0 ≤ M ∧ (∀ r ∈ Icc (0 : ℝ) q, |W r| ≤ M) ∧
    ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) q, |Wn n r| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := InteractingSLE.exists_abs_le_of_continuous hW q
  refine ⟨M + 1, by positivity, fun r hr => (hM r hr).trans (by linarith), ?_⟩
  filter_upwards [A.close hq one_pos] with n hn r hr
  have h1 := hn r hr
  have h2 := hM r hr
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem esc_lim (R : ℝ) : ∃ S, 0 ≤ S ∧ ∀ t, S ≤ t → R ≤ ‖η t‖ := by
  obtain ⟨S, hS, h⟩ := A.esc R
  refine ⟨S, hS, fun t ht => ?_⟩
  have h1 : Tendsto (fun n => ηn n t) atTop (𝓝 (η t)) :=
    (A.conv t (hS.trans ht)).tendsto_at ⟨hS.trans ht, le_rfl⟩
  exact ge_of_tendsto h1.norm (h.mono fun n hn => hn t ht)

/-- **Compact sets avoided by the limit are avoided by the approximations**, in the chart of `q`. -/
theorem avoid (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ H) (hKη : ∀ ζ ∈ K, ∀ u, 0 ≤ u → tail W q u ≠ ζ) :
    ∀ᶠ n in atTop, ∀ u, 0 ≤ u → tail (Wn n) q u ∉ K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun n u _ h => h
  obtain ⟨M, hM0, hM, hMn⟩ := A.bound hW hq
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨S, hS, hSn⟩ := A.esc (R + (24 * M + 8 * Real.sqrt q) + 1)
  obtain ⟨S', hS', hSl⟩ := A.esc_lim (R + (24 * M + 8 * Real.sqrt q) + 1)
  have hSq : 0 ≤ S + q := by positivity
  -- the height of `K`
  obtain ⟨ζ₀, hζ₀, hmin⟩ := hK.exists_isMinOn hne continuous_im.continuousOn
  have hδ : 0 < ζ₀.im := hKH hζ₀
  -- the distance
  have hcF : ContinuousOn (bext W q) K := (tr_bext_cont tr hW hW0 hq).mono (hKH.trans QuantumZipper.H_subset_Hbar)
  have hcη : IsCompact (η '' Icc q (S + q)) := isCompact_Icc.image_of_continuousOn
    (tr.2.1.mono fun t ht => hq.trans ht.1)
  have hdisj : Disjoint (bext W q '' K) (η '' Icc q (S + q)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨t, ht, he⟩
    refine hKη ζ hζ (t - q) (by linarith [ht.1]) (tail_eq tr hW hW0 hq (by linarith [ht.1]) (hKH hζ) ?_)
    rw [← he]; ring_nf
  obtain ⟨d, hd, hdd⟩ := hdisj.exists_thickenings (hK.image_of_continuousOn hcF) hcη.isClosed
  have hE : 0 < Real.exp (2 * q / ζ₀.im ^ 2) := Real.exp_pos _
  filter_upwards [hMn, hSn, A.close hq (ε := d / (4 * Real.exp (2 * q / ζ₀.im ^ 2))) (by positivity),
    (Metric.tendstoUniformlyOn_iff.1 (A.conv (S + q) hSq)) d hd] with n h1 h2 h3 h4 u hu hmem
  have e1 := tail_bext (A.tr n) (A.hW n) (A.hW0 n) hq hu
  have hH := hKH hmem
  have h5 := tr_bext_norm (A.tr n) (A.hW n) (A.hW0 n) hq h1 (QuantumZipper.H_subset_Hbar hH)
  have h6 : ‖tail (Wn n) q u‖ ≤ R := by simpa using hR hmem
  have hle : q + u ≤ S + q := by
    by_contra hcon
    have h7 := h2 (q + u) (by linarith [not_le.1 hcon])
    rw [← e1] at h7
    have := norm_sub_norm_le (bext (Wn n) q (tail (Wn n) q u)) (tail (Wn n) q u)
    linarith
  have h8 := inv_close hW hW0 (A.hW n) (A.hW0 n) hq hδ h3 (isMinOn_iff.1 hmin _ hmem)
  rw [← tr_bext_eq tr hW hW0 hq hH, ← tr_bext_eq (A.tr n) (A.hW n) (A.hW0 n) hq hH, e1] at h8
  have h9 : 2 * (d / (4 * Real.exp (2 * q / ζ₀.im ^ 2))) * Real.exp (2 * q / ζ₀.im ^ 2) = d / 2 := by
    field_simp; ring
  rw [h9] at h8
  have h10 := h4 (q + u) ⟨by linarith, hle⟩
  have m1 : ηn n (q + u) ∈ thickening d (bext W q '' K) := by
    refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hmem, ?_⟩
    rw [dist_comm, dist_eq_norm]; linarith
  have m2 : ηn n (q + u) ∈ thickening d (η '' Icc q (S + q)) :=
    mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ⟨by linarith, hle⟩, by rwa [dist_comm]⟩
  exact Set.disjoint_left.1 hdd m1 m2

end Appr

end IGBlueprint.Lib.N18_1Fin
