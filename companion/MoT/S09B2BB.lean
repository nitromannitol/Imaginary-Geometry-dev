import MoT.S03F5F

/-!
# Piece 9b2b, part B: the harmonic terms `∑ c_n e^{-n x} cos (n y)`

`dcy c` is this function on `x > 0` for coefficients of at most quadratic growth (`Gr`); for `c = a_n(0)` it is `Anc6.decay H 0`. Index `m` stands for the
mode `m + 1`. `size c = ∑ |c_n| e^{-n}` bounds it on `x ≥ 1` by `size c · e^{-(x-1)}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc6 S03F5

/-- At most quadratic growth. -/
def Gr (c : ℕ → ℝ) : Prop := ∃ C : ℕ, ∀ m : ℕ, |c m| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2

theorem Gr.of_real {c : ℕ → ℝ} {C : ℝ} (h : ∀ m : ℕ, |c m| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2) : Gr c := by
  obtain ⟨n, hn⟩ := exists_nat_ge C
  exact ⟨n, fun m => (h m).trans (mul_le_mul_of_nonneg_right hn (by positivity))⟩

theorem Gr.sub {a c : ℕ → ℝ} (ha : Gr a) (hc : Gr c) : Gr (a - c) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨C, hC⟩ := hc
  refine Gr.of_real (C := A + C) fun m => ?_
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hA m) (hC m))

theorem measurableSet_gr : MeasurableSet {c : ℕ → ℝ | Gr c} := by
  have e : {c : ℕ → ℝ | Gr c} = ⋃ C : ℕ, ⋂ m : ℕ, {c | |c m| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2} := by
    ext c; simp only [Gr, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine .iUnion fun C => .iInter fun m => measurableSet_le ?_ measurable_const
  exact (measurable_pi_apply m).abs

/-- The term number `m`. -/
def tm (c : ℕ → ℝ) (m : ℕ) (z : ℂ) : ℝ := c m * Real.exp (-((m + 1 : ℕ) : ℝ) * z.re) * Real.cos (((m + 1 : ℕ) : ℝ) * z.im)

def dcy (c : ℕ → ℝ) (z : ℂ) : ℝ := ∑' m, tm c m z

theorem decay_dcy (H : Fld quantumStrip) (z : ℂ) : decay H 0 z = dcy (fun m => mode (m + 1) H 0) z := by
  unfold decay dcy tm; simp only [sub_zero]

theorem tm_le {c : ℕ → ℝ} {C : ℕ} (hC : ∀ m : ℕ, |c m| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2) {δ : ℝ} {z : ℂ} (hz : δ ≤ z.re) (m : ℕ) :
    ‖tm c m z‖ ≤ bdC C δ m := by
  unfold tm bdC
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_mul (hC m) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
  have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem tm_cont (c : ℕ → ℝ) (m : ℕ) : Continuous (tm c m) := by unfold tm; fun_prop

theorem tm_summable {c : ℕ → ℝ} (h : Gr c) {z : ℂ} (hz : 0 < z.re) : Summable fun m => tm c m z := by
  obtain ⟨C, hC⟩ := h
  exact (bdC_sum C hz).of_norm_bounded fun m => tm_le hC le_rfl m

theorem dcy_sub {a c : ℕ → ℝ} (ha : Gr a) (hc : Gr c) {z : ℂ} (hz : 0 < z.re) : dcy (a - c) z = dcy a z - dcy c z := by
  unfold dcy
  rw [← (tm_summable ha hz).tsum_sub (tm_summable hc hz)]
  refine tsum_congr fun m => ?_
  unfold tm; rw [Pi.sub_apply]; ring

theorem dcy_cont {c : ℕ → ℝ} (h : Gr c) : ContinuousOn (dcy c) {z | 0 < z.re} := by
  obtain ⟨C, hC⟩ := h
  intro z hz
  have hz' : 0 < z.re := hz
  have h : ContinuousOn (dcy c) {w : ℂ | z.re / 2 < w.re} :=
    continuousOn_tsum (fun m => (tm_cont c m).continuousOn) (bdC_sum C (half_pos hz')) fun m w hw => tm_le hC (le_of_lt hw) m
  exact (h.continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z.re / 2 < z.re by linarith))).continuousWithinAt

/-! ## The bound beyond `x = 1` -/

def size (c : ℕ → ℝ) : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal (|c m| * Real.exp (-((m + 1 : ℕ) : ℝ)))

theorem measurable_size : Measurable size :=
  Measurable.tsum fun m => (((measurable_pi_apply m).abs).mul_const _).ennreal_ofReal

theorem size_summable {c : ℕ → ℝ} (h : Gr c) : Summable fun m : ℕ => |c m| * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC⟩ := h
  refine (bdC_sum C one_pos).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  unfold bdC
  rw [← mul_assoc, neg_one_mul]
  exact mul_le_mul_of_nonneg_right (hC m) (Real.exp_pos _).le

theorem size_real {c : ℕ → ℝ} (h : Gr c) : size c = ENNReal.ofReal (∑' m : ℕ, |c m| * Real.exp (-((m + 1 : ℕ) : ℝ))) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (size_summable h)).symm

theorem size_lt {c : ℕ → ℝ} (h : Gr c) : size c < ⊤ := by rw [size_real h]; exact ENNReal.ofReal_lt_top

theorem dcy_bound {c : ℕ → ℝ} (h : Gr c) {z : ℂ} (hz : 1 ≤ z.re) : |dcy c z| ≤ (size c).toReal * Real.exp (-(z.re - 1)) := by
  rw [size_real h, ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity), ← tsum_mul_right]
  have h1 : ∀ m, ‖tm c m z‖ ≤ |c m| * Real.exp (-((m + 1 : ℕ) : ℝ)) * Real.exp (-(z.re - 1)) := fun m => by
    have e1 : |c m| * Real.exp (-((m + 1 : ℕ) : ℝ)) * Real.exp (-(z.re - 1)) = |c m| * Real.exp (-((m + 1 : ℕ) : ℝ) + -(z.re - 1)) := by
      rw [Real.exp_add, mul_assoc]
    unfold tm
    rw [e1, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _))
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith
  exact tsum_of_norm_bounded ((size_summable h).mul_right _).hasSum h1

/-! ## Measurability and pairing -/

theorem measurable_tm (m : ℕ) : Measurable fun p : (ℕ → ℝ) × ℂ => tm p.1 m p.2 := by
  unfold tm
  have h1 : Measurable fun p : (ℕ → ℝ) × ℂ => p.1 m := (measurable_pi_apply m).comp measurable_fst
  have h2 : Measurable fun p : (ℕ → ℝ) × ℂ => p.2.re := Complex.measurable_re.comp measurable_snd
  have h3 : Measurable fun p : (ℕ → ℝ) × ℂ => p.2.im := Complex.measurable_im.comp measurable_snd
  exact (h1.mul (h2.const_mul _).exp).mul (Real.measurable_cos.comp (h3.const_mul _))

/-- `dcy`, made zero off the good set. -/
def dcyM (c : ℕ → ℝ) (z : ℂ) : ℝ := if Gr c ∧ 0 < z.re then dcy c z else 0

theorem measurable_dcyM : Measurable fun p : (ℕ → ℝ) × ℂ => dcyM p.1 p.2 := by
  have hS : MeasurableSet {p : (ℕ → ℝ) × ℂ | Gr p.1 ∧ 0 < p.2.re} :=
    (measurable_fst measurableSet_gr).inter (measurableSet_lt measurable_const (Complex.measurable_re.comp measurable_snd))
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : (ℕ → ℝ) × ℂ) => if Gr p.1 ∧ 0 < p.2.re then ∑ m ∈ Finset.range n, tm p.1 m p.2 else 0)
    (fun n => Measurable.ite hS (Finset.measurable_sum _ fun m _ => measurable_tm m) measurable_const) (tendsto_pi_nhds.2 fun p => ?_)
  unfold dcyM
  split_ifs with h
  · exact (tm_summable h.1 h.2).hasSum.tendsto_sum_nat
  · exact tendsto_const_nhds

theorem dcyM_eq {c : ℕ → ℝ} (h : Gr c) {z : ℂ} (hz : 0 < z.re) : dcyM c z = dcy c z := ite_eq_left ⟨h, hz⟩

theorem right_pos {z : ℂ} (hz : z ∈ points rightStrip) : 0 < z.re := by rw [points_right] at hz; exact hz.2

/-- The pairing with a test is the sum over the terms. -/
theorem dcy_pair {c : ℕ → ℝ} (h : Gr c) (φ : Test rightStrip) : HasSum (fun m => ∫ z, tm c m z * φ z) (∫ z, dcy c z * φ z) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨δ, hδ, hl⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z, φ z ≠ 0 → δ ≤ z.re := by
    rcases (tsupport φ).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun z hz => absurd (subset_tsupport φ hz) (by rw [h0]; exact id)⟩
    · obtain ⟨z₀, h1, h2⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn h0 Complex.continuous_re.continuousOn
      exact ⟨z₀.re, right_pos (φ.tsupport_subset h1), fun z hz => h2 (subset_tsupport φ hz)⟩
  have hi : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine hasSum_integral_of_dominated_convergence (fun m z => bdC C δ m * |φ z|) (fun m => ((tm_cont c m).mul φ.continuous).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => (bdC_sum C hδ).mul_right _)
    (by simp only [tsum_mul_right]; exact hi.abs.const_mul _) (Eventually.of_forall fun z => ?_)
  · by_cases hz : φ z = 0
    · simp [hz]
    · rw [norm_mul, Real.norm_eq_abs (φ z)]
      exact mul_le_mul_of_nonneg_right (tm_le hC (hl z hz) m) (abs_nonneg _)
  · by_cases hz : φ z = 0
    · simp only [hz, mul_zero]; exact hasSum_zero
    · exact (((bdC_sum C hδ).of_norm_bounded fun m => tm_le hC (hl z hz) m).hasSum).mul_right _

end MoT.S09B2B
