import IGBlueprint.Lib.N11_1FinUni

/-! # Node 11.1: cutoffs in the level

The exponential map embeds the strip of height `π` in the half-plane. Cutoffs in its horizontal
coordinate are cutoffs in the level `log |z|`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

theorem exp_mem_H {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) : Complex.exp z ∈ QuantumZipper.H := by
  show 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hz)

theorem gated_exp : Gated univ Real.pi Complex.exp QuantumZipper.H where
  openA := isOpen_univ
  pos := Real.pi_pos
  diff := Complex.differentiable_exp.differentiableOn
  inj := fun z hz w hw h => by
    have h1 : ∀ v ∈ box univ 0 Real.pi, Complex.log (Complex.exp v) = v := fun v hv =>
      Complex.log_exp (by linarith [hv.2.1, Real.pi_pos]) hv.2.2.le
    rw [← h1 z hz, h, h1 w hw]
  maps := fun z hz => exp_mem_H hz.2
  rail := fun p _ hp K hK hKc => by
    have h1 : Complex.exp p ∉ K := fun hm => by
      have h2 : 0 < (Complex.exp p).im := hK hm
      rw [Complex.exp_im] at h2
      rcases hp with h | h <;> rw [h] at h2 <;> simp at h2
    exact nhdsWithin_le_nhds
      (Complex.continuous_exp.continuousAt.eventually (hKc.isClosed.isOpen_compl.mem_nhds h1))

theorem mem_exp_image {B : Set ℝ} {z : ℂ} :
    z ∈ Complex.exp '' box B 0 Real.pi ↔ z ∈ QuantumZipper.H ∧ Real.log ‖z‖ ∈ B := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨exp_mem_H hw.2, ?_⟩
    rw [Complex.norm_exp, Real.log_exp]
    exact hw.1
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := fun h => by
      rw [h] at h1
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h1)
    refine ⟨Complex.log z, ⟨by rw [Complex.log_re]; exact h2, ?_⟩, Complex.exp_log hz⟩
    rw [Complex.log_im]
    have h3 : 0 < z.im := h1
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h3.le) fun h => ?_,
      Complex.arg_lt_pi_iff.2 (Or.inr h3.ne')⟩
    exact h3.ne' (Complex.arg_eq_zero_iff.1 h.symm).2.symm.symm

theorem Cut.sub {D V W : Set ℂ} {χ : ℂ → ℝ} {C : ℝ} (hc : Cut W W χ C) (hD : D ⊆ W) (hVD : V ⊆ D)
    (h0 : ∀ z ∈ D, z ∉ V → ∀ᶠ v in 𝓝 z, χ v = 0) : Cut D V χ C where
  le := hc.le
  diff := fun z hz => hc.diff z (hD hz)
  mem := fun f hf => by
    have h1 := hc.mem f ⟨hf.1, hf.2.1, hf.2.2.trans hD⟩
    refine ⟨h1.1, h1.2.1, fun w hw => ?_⟩
    have hts : tsupport (fun w => χ w * f w) ⊆ tsupport f := by
      refine closure_minimal (fun w hw => ?_) (isClosed_tsupport f)
      by_contra hcon
      refine hw ?_
      simp only
      rw [image_eq_zero_of_notMem_tsupport hcon, mul_zero]
    by_contra hcon
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
    filter_upwards [h0 w (hf.2.2 (hts hw)) hcon] with v hv
    simp only [Pi.zero_apply]
    rw [hv, zero_mul]
  off := fun z hz hzV => by
    have h1 : χ =ᶠ[𝓝 z] fun _ => 0 := h0 z hz hzV
    rw [h1.fderiv_eq]
    simp
  nonneg := hc.nonneg
  bound := fun f hf => (lintegral_mono_set (hVD.trans hD)).trans
    (hc.bound f ⟨hf.1, hf.2.1, hf.2.2.trans hD⟩)

/-! ### The cutoffs -/

def stepF (t : ℝ) : ℝ := Real.smoothTransition (3 / 2 - 2 * t)

theorem stepF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) stepF :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem stepF_one {t : ℝ} (ht : t ≤ 1 / 4) : stepF t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepF_zero {t : ℝ} (ht : 3 / 4 ≤ t) : stepF t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepF_abs (t : ℝ) : |stepF t| ≤ 1 := by
  rw [stepF, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem stepF_deriv {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t) : deriv stepF t = 0 := by
  rcases ht with h | h
  · have : stepF =ᶠ[𝓝 t] fun _ => 1 := (gt_mem_nhds h).mono fun s hs => stepF_one (le_of_lt hs)
    rw [this.deriv_eq]
    simp
  · have : stepF =ᶠ[𝓝 t] fun _ => 0 := (lt_mem_nhds h).mono fun s hs => stepF_zero (le_of_lt hs)
    rw [this.deriv_eq]
    simp

theorem exists_stepF : ∃ L : ℝ, 0 < L ∧ ∀ t, |deriv stepF t| ≤ L := by
  have hc : Continuous (deriv stepF) := stepF_smooth.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ) / 4) (b := 3 / 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [stepF_deriv (by
      by_contra hcon
      push Not at hcon
      exact ht hcon), abs_zero]
    positivity

/-- One at distance `≤ j` from `l`, zero at distance `≥ j + 1`. -/
def lev (l : ℝ) (j : ℕ) (x : ℝ) : ℝ := stepF (x - l - j) * stepF (l - x - j)

theorem lev_one {l x : ℝ} {j : ℕ} (h : |x - l| ≤ j) : lev l j x = 1 := by
  rw [abs_le] at h
  rw [lev, stepF_one (by linarith [h.2]), stepF_one (by linarith [h.1]), one_mul]

theorem lev_zero {l x : ℝ} {j : ℕ} (h : (j : ℝ) + 3 / 4 ≤ |x - l|) : lev l j x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [lev, stepF_zero (by linarith), zero_mul]
  · rw [lev, stepF_zero (t := l - x - j) (by linarith), mul_zero]

theorem lev_hasDeriv (l x : ℝ) (j : ℕ) : HasDerivAt (lev l j)
    (deriv stepF (x - l - j) * stepF (l - x - j) - stepF (x - l - j) * deriv stepF (l - x - j)) x := by
  have hd : ∀ t, HasDerivAt stepF (deriv stepF t) t := fun t =>
    (stepF_smooth.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => stepF (x - l - j)) (deriv stepF (x - l - j)) x := by
    have := (hd (x - l - j)).comp x (((hasDerivAt_id x).sub_const l).sub_const (j : ℝ))
    rw [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun x : ℝ => stepF (l - x - j)) (-deriv stepF (l - x - j)) x := by
    have := (hd (l - x - j)).comp x (((hasDerivAt_id x).const_sub l).sub_const (j : ℝ))
    rw [mul_neg, mul_one] at this
    exact this
  have := h1.mul h2
  rw [mul_neg, ← sub_eq_add_neg] at this
  exact this

theorem lev_deriv {l x : ℝ} {j : ℕ} (h : deriv (lev l j) x ≠ 0) : |x - l| ∈ Ioo (j : ℝ) (j + 1) := by
  rw [(lev_hasDeriv l x j).deriv] at h
  by_contra hcon
  apply h
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  have h1 : deriv stepF (x - l - j) = 0 := by
    rcases hcon with hc | hc
    · exact stepF_deriv (Or.inl (by linarith [le_abs_self (x - l)]))
    · rcases le_or_gt 0 (x - l) with hs | hs
      · rw [abs_of_nonneg hs] at hc
        exact stepF_deriv (Or.inr (by linarith))
      · exact stepF_deriv (Or.inl (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith))
  have h2 : deriv stepF (l - x - j) = 0 := by
    rcases hcon with hc | hc
    · exact stepF_deriv (Or.inl (by linarith [neg_abs_le (x - l)]))
    · rcases le_or_gt 0 (x - l) with hs | hs
      · exact stepF_deriv (Or.inl (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith))
      · rw [abs_of_neg hs] at hc
        exact stepF_deriv (Or.inr (by linarith))
  rw [h1, h2]
  ring

theorem lev_hcut {L : ℝ} (hL : 0 < L) (h : ∀ t, |deriv stepF t| ≤ L) (l : ℝ) (j : ℕ) :
    HCut univ (Icc (l - (j + 3 / 4)) (l + (j + 3 / 4))) (lev l j) (2 * L) where
  compact := isCompact_Icc
  sub := subset_univ _
  smooth := (stepF_smooth.comp (by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun x : ℝ => x - l - j)).mul (stepF_smooth.comp (by fun_prop : ContDiff ℝ
      ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => l - x - j))
  le := fun x => by
    rw [lev, abs_mul]
    exact (mul_le_mul (stepF_abs _) (stepF_abs _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  zero := fun x hx => lev_zero (by
    by_contra hcon
    push Not at hcon
    rw [abs_lt] at hcon
    exact hx ⟨by linarith [hcon.1], by linarith [hcon.2]⟩)
  slope := fun x => by
    rw [(lev_hasDeriv l x j).deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [h (x - l - j), h (l - x - j), stepF_abs (x - l - j), stepF_abs (l - x - j),
      abs_nonneg (stepF (x - l - j)), abs_nonneg (stepF (l - x - j)),
      abs_nonneg (deriv stepF (x - l - j)), abs_nonneg (deriv stepF (l - x - j))]

/-- The cutoff in the level. -/
def levF (l : ℝ) (j : ℕ) : ℂ → ℝ := cutF univ Real.pi Complex.exp (lev l j)

theorem levF_eq {l : ℝ} {j : ℕ} {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    levF l j z = lev l j (Real.log ‖z‖) := by
  obtain ⟨w, hw, rfl⟩ := mem_exp_image.2 ⟨hz, mem_univ (Real.log ‖z‖)⟩
  rw [levF, cutF_apply gated_exp hw, Complex.norm_exp, Real.log_exp]

theorem levF_cut {L : ℝ} (hL : 0 < L) (h : ∀ t, |deriv stepF t| ≤ L) {l R : ℝ} {j : ℕ}
    (hj : (j : ℝ) + 1 ≤ R) {D V : Set ℂ} (hDH : D ⊆ QuantumZipper.H) (hVD : V ⊆ D)
    (hDV : ∀ z ∈ D, |Real.log ‖z‖ - l| ≤ R → z ∈ V) :
    Cut D V (levF l j) ((2 * L) ^ 2 * (Real.pi ^ 2 * (2 * Real.pi))) := by
  have hc := lev_hcut hL h l j
  refine (cutF_cut gated_exp QuantumZipper.isOpen_H hc QuantumZipper.isOpen_H subset_rfl
    ((image_mono (box_mono hc.sub _ _)).trans gated_exp.maps.image_subset)).sub hDH hVD
    fun z hz hzV => ?_
  have h1 : z ∉ Complex.exp '' box (Icc (l - (j + 3 / 4)) (l + (j + 3 / 4))) 0 Real.pi := fun hm => by
    have h2 := (mem_exp_image.1 hm).2
    refine hzV (hDV z hz ?_)
    rw [abs_le]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  filter_upwards [gated_exp.closed_image QuantumZipper.isOpen_H hc.compact hc.sub (hDH hz) h1]
    with v hv
  exact cutF_zero hc hv

end IGBlueprint.Lib.N11_1FinCov
