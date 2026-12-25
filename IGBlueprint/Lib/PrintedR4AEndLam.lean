import IGBlueprint.Lib.PrintedR4AEndStop
import IGBlueprint.Lib.PrintedR4AEndGenZero
import QuantumZipper.Proofs.Zipper.F1Side

/-!
# The state of the end limit

The state `(g - D, g - V, ∫ drift, clock)` as the integral of its drift up to the stopping time.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap IsForwardSol)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

def cc (a α : ℝ) : ℝ := (4 - a + 2 * α * Real.sqrt a) / 2

/-- The integrand of the drift term of `M`. -/
def drf (a α β : ℝ) (ξ : ℂ) : ℝ :=
  -(4 * cc a α * (ξ⁻¹).re * (ξ⁻¹).im) + 4 * Real.sqrt a * β * (ξ⁻¹).im ^ 2

/-- The rate of the clock. -/
def clk (ξ : ℂ) : ℝ := 4 * (ξ⁻¹).im ^ 2

theorem norm_lamF_le {ι : Type*} [Fintype ι] (k c : ℝ) (ρ : ι → ℝ) {ξ : ℂ} (u : ι → ℝ) {L : ℝ}
    (α β : ℝ) (hξ : 0 < ξ.im) (hL : (ξ.im)⁻¹ ≤ L) :
    ‖lamF k α β c ρ ξ u‖ ≤ (4 * L + 2 * Real.sqrt k * (|β| + |α|) * L + 4 * |c| * L ^ 2
        + 4 * Real.sqrt k * |β| * L ^ 2 + 4 * L ^ 2)
      + ((∑ i, |ρ i|) * (∑ i, |(u i)⁻¹|) + 2 * ∑ i, |(u i)⁻¹|) := by
  have hL0 : 0 ≤ L := (inv_nonneg.2 hξ.le).trans hL
  have hi : ‖ξ⁻¹‖ ≤ L := by
    rw [norm_inv]
    exact le_trans (inv_anti₀ hξ ((le_abs_self _).trans (Complex.abs_im_le_norm ξ))) hL
  set U := ∑ i, |(u i)⁻¹| with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have huU : ∀ i, |(u i)⁻¹| ≤ U := fun i =>
    Finset.single_le_sum (f := fun j => |(u j)⁻¹|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ‖(2 : ℂ) / ξ‖ ≤ 2 * L := by
    rw [div_eq_mul_inv, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hi zero_le_two
  have hX : |(ξ⁻¹).re| ≤ L := (Complex.abs_re_le_norm _).trans hi
  have hY : |(ξ⁻¹).im| ≤ L := (Complex.abs_im_le_norm _).trans hi
  have hY2 : (ξ⁻¹).im ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  have hR0 : 0 ≤ (∑ i, |ρ i|) * U := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hU0
  have hA1 : 0 ≤ 2 * Real.sqrt k * (|β| + |α|) * L := by positivity
  have hA3 : 0 ≤ 4 * |c| * L ^ 2 := by positivity
  have hA4 : 0 ≤ 4 * Real.sqrt k * |β| * L ^ 2 := by positivity
  have hA5 : 0 ≤ 4 * L ^ 2 := by positivity
  have hsum : |∑ i, ρ i / u i| ≤ (∑ i, |ρ i|) * U := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_inv, abs_mul]
    exact mul_le_mul_of_nonneg_left (huU i) (abs_nonneg _)
  have hth : |2 * Real.sqrt k * (β * (ξ⁻¹).im - α * (ξ⁻¹).re)|
      ≤ 2 * Real.sqrt k * (|β| + |α|) * L := by
    have h0 : 0 ≤ 2 * Real.sqrt k := by positivity
    rw [abs_mul, abs_of_nonneg h0, mul_assoc (2 * Real.sqrt k) (|β| + |α|)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) h0
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
  unfold lamF
  refine (norm_prod_le_iff).2 ⟨?_, (norm_prod_le_iff).2 ⟨?_, (norm_prod_le_iff).2 ⟨?_, ?_⟩⟩⟩
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := (abs_sub (∑ i, ρ i / u i)
      (2 * Real.sqrt k * (β * (ξ⁻¹).im - α * (ξ⁻¹).re))).trans (add_le_add hsum hth)
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    refine (norm_sub_le _ _).trans ?_
    have e : ‖(2 : ℂ) / (u i : ℂ)‖ = 2 * |(u i)⁻¹| := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv,
        abs_inv]
    rw [e]
    have := huU i
    linarith
  · rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have h3 : |(-(4 * c * (ξ⁻¹).re * (ξ⁻¹).im))| ≤ 4 * |c| * L ^ 2 := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), sq,
        ← mul_assoc (4 * |c|)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hY (abs_nonneg _)
        (by positivity)
    have h4 : |4 * Real.sqrt k * β * (ξ⁻¹).im ^ 2| ≤ 4 * Real.sqrt k * |β| * L ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt k),
        abs_of_nonneg (sq_nonneg (ξ⁻¹).im)]
      exact mul_le_mul_of_nonneg_left hY2 (by positivity)
    linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (ξ⁻¹).im ^ 2)]
    linarith

/-- The distances to the force points, stopped. -/
def uS (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ≥0) (ω : Ω) : Fin nL ⊕ Fin nR → ℝ :=
  fun i => vS H T VL VR n i r ω - wS H T W n r ω

/-- The drift of the state, before it is cut at the stopping time. -/
def gdr (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) (r : ℝ) (ω : Ω) : St (Fin nL ⊕ Fin nR) :=
  lamF a α β (cc a α) (Sum.elim ρL ρR) (xiS H T z W n r.toNNReal ω)
    (uS H T W VL VR n r.toNNReal ω)

/-- The drift of the state. -/
def lam (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) (r : ℝ) (ω : Ω) : St (Fin nL ⊕ Fin nR) :=
  if 0 < r ∧ r ≤ (sig H T z B W VL VR xL xR n ω : ℝ) then gdr S H T n r ω else 0

def lam0 (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) : St (Fin nL ⊕ Fin nR) :=
  (z, fun i => z - (xx xL xR i : ℂ), 0, 0)

/-- The state. -/
def Lam (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) : St (Fin nL ⊕ Fin nR) :=
  lam0 z xL xR + ∫ r in (0 : ℝ)..t, lam S H T n r ω

theorem meas_lamF {ι : Type*} [Fintype ι] (k α β c : ℝ) (ρ : ι → ℝ) :
    Measurable fun p : ℂ × (ι → ℝ) => lamF k α β c ρ p.1 p.2 := by
  unfold lamF
  fun_prop

theorem meas_lamF_comp {X ι : Type*} [MeasurableSpace X] [Fintype ι] (k α β c : ℝ) (ρ : ι → ℝ)
    {f : X → ℂ} {g : X → ι → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => lamF k α β c ρ (f x) (g x) := by
  unfold lamF
  fun_prop

/-- A bound for the integral of the norm of the drift. -/
def kay (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (4 * L + 2 * Real.sqrt a * (|β| + |α|) * L + 4 * |cc a α| * L ^ 2
      + 4 * Real.sqrt a * |β| * L ^ 2 + 4 * L ^ 2) * n
    + ((∑ i, |Sum.elim ρL ρR i|) + 2) * L

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

set_option maxHeartbeats 800000 in
theorem integrable_lam (n : ℕ) (ω : Ω) :
    Integrable (fun r => lam S H T n r ω) ∧
      ∫ r, ‖lam S H T n r ω‖ ≤ kay a α β ρL ρR (lev xL xR z n) n := by
  obtain ⟨c, hc⟩ : ∃ c, sig H T z B W VL VR xL xR n ω = c := ⟨_, rfl⟩
  have hct : c ≤ tau H T n ω := hc ▸ sig_le_tau n ω
  have hcn' : c ≤ (n : ℝ≥0) := hc ▸ sig_le (T := T) n ω
  set L := lev xL xR z n with hL
  set C0 := 4 * L + 2 * Real.sqrt a * (|β| + |α|) * L + 4 * |cc a α| * L ^ 2
      + 4 * Real.sqrt a * |β| * L ^ 2 + 4 * L ^ 2 with hC0
  set D := (∑ i, |Sum.elim ρL ρR i|) + 2 with hD
  have hD0 : 0 ≤ D := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  have hL0 : 0 ≤ L := by
    have h1 : (0 : ℝ) ≤ ∑ i, |xx xL xR i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : (0 : ℝ) ≤ (z.im)⁻¹ := inv_nonneg.2 S.hz.le
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hL, lev]
    linarith
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  obtain ⟨f, hf⟩ : ∃ f : Fin nL ⊕ Fin nR → ℝ → ℝ, f = fun i r =>
      |(wS H T W n r.toNNReal ω - vS H T VL VR n i r.toNNReal ω)⁻¹| := ⟨_, rfl⟩
  have hfi : ∀ i, IntervalIntegrable (f i) volume 0 c := by
    intro i
    by_cases hω : ω ∈ H
    · rw [hf]
      refine (intg_inv S h n hω i).abs.mono_set ?_
      exact uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (NNReal.coe_nonneg _)]
        exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hct⟩)
    · have h0 : c = 0 := by
        have := hct
        rw [tau, if_neg hω] at this
        exact le_antisymm this zero_le
      rw [h0]
      exact IntervalIntegrable.refl
  obtain ⟨bd, hbd⟩ : ∃ bd : ℝ → ℝ, bd = fun r => C0 + D * ∑ i, f i r := ⟨_, rfl⟩
  have hbdi : IntervalIntegrable bd volume 0 c := by
    have hs : IntervalIntegrable (fun r => ∑ i, f i r) volume 0 c := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => hfi i
      simpa only [Finset.sum_fn] using this
    rw [hbd]
    exact intervalIntegrable_const.add (hs.const_mul D)
  have hbdI : Integrable ((Ioc (0 : ℝ) c).indicator bd) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg _)).1 hbdi)
  have hle : ∀ r, ‖lam S H T n r ω‖ ≤ (Ioc (0 : ℝ) c).indicator bd r := by
    intro r
    unfold lam
    rw [hc]
    by_cases hr : 0 < r ∧ r ≤ (c : ℝ)
    swap
    · rw [if_neg hr, indicator_of_notMem (show r ∉ Ioc (0 : ℝ) c from hr), norm_zero]
    rw [if_pos hr, indicator_of_mem (show r ∈ Ioc (0 : ℝ) c from hr)]
    have hrc : r.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hω : ω ∈ H := by
      by_contra hω
      have := hct
      rw [tau, if_neg hω] at this
      have h0 : (c : ℝ) ≤ 0 := by exact_mod_cast this
      exact absurd (hr.1.trans_le (hr.2.trans h0)) (lt_irrefl _)
    have him : ((xiS H T z W n r.toNNReal ω).im)⁻¹ ≤ L := by
      refine le_trans ?_ (size_le S h n hω (hrc.trans_eq hc.symm))
      unfold size
      refine le_add_of_nonneg_left ?_
      have h1 : ∀ i, 0 ≤ jj H T W VL VR n i (min r.toNNReal (tau H T n ω)) ω :=
        fun i => jj_nonneg n i _ ω
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun i _ => h1 i)
    refine (norm_lamF_le a (cc a α) (Sum.elim ρL ρR) _ α β (im_xiS_pos S h n _ ω) him).trans_eq ?_
    have e : ∑ i, |(uS H T W VL VR n r.toNNReal ω i)⁻¹| = ∑ i, f i r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hf, uS]
      rw [abs_inv, abs_inv, abs_sub_comm]
    rw [e, hbd, hD]
    ring
  have hmeas : Measurable fun r => lam S H T n r ω := by
    have hg : Measurable fun r => gdr S H T n r ω := by
      unfold gdr
      have h1 : Measurable fun r : ℝ => xiS H T z W n r.toNNReal ω :=
        ((cont_xiS S h n ω).comp continuous_real_toNNReal).measurable
      have h2 : Measurable fun r : ℝ => uS H T W VL VR n r.toNNReal ω :=
        (continuous_pi fun i => ((cont_vS S h n i ω).comp continuous_real_toNNReal).sub
          ((cont_wS S h n ω).comp continuous_real_toNNReal)).measurable
      exact meas_lamF_comp a α β (cc a α) (Sum.elim ρL ρR) h1 h2
    unfold lam
    rw [hc]
    exact Measurable.ite (measurableSet_Ioc (a := (0 : ℝ)) (b := (c : ℝ))) hg measurable_const
  have hint : Integrable (fun r => lam S H T n r ω) :=
    hbdI.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hint, (integral_mono hint.norm hbdI hle).trans ?_⟩
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  have hs : ∑ i, ∫ r in (0 : ℝ)..c, f i r ≤ L := by
    by_cases hω : ω ∈ H
    · refine le_trans ?_ (size_le S h n hω hc.symm.le)
      have e : ∀ i, (∫ r in (0 : ℝ)..c, f i r)
          = jj H T W VL VR n i (min c (tau H T n ω)) ω := fun i => by
        rw [min_eq_left hct, hf]
        rfl
      simp only [e]
      unfold size
      have h1 : 0 ≤ ((xiS H T z W n c ω).im)⁻¹ := inv_nonneg.2 (im_xiS_pos S h n c ω).le
      refine le_add_of_le_of_nonneg (le_add_of_nonneg_left ?_) h1
      exact add_nonneg (add_nonneg (add_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have h0 : c = 0 := by
        have := hct
        rw [tau, if_neg hω] at this
        exact le_antisymm this zero_le
      simp only [h0, NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero]
      exact hL0
  have hsumi : IntervalIntegrable (fun r => ∑ i, f i r) volume 0 c := by
    have := IntervalIntegrable.sum Finset.univ fun i _ => hfi i
    simpa only [Finset.sum_fn] using this
  have e : ∫ r in (0 : ℝ)..c, bd r = C0 * c + D * ∑ i, ∫ r in (0 : ℝ)..c, f i r := by
    rw [hbd, intervalIntegral.integral_add intervalIntegrable_const (hsumi.const_mul D),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => hfi i, sub_zero, smul_eq_mul, mul_comm C0]
  rw [e]
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hcn'
  exact add_le_add (mul_le_mul_of_nonneg_left hcn hC00) (mul_le_mul_of_nonneg_left hs hD0)

end Paths

end IGBlueprint.PrintedIV.EndMart
