import IGBlueprint.Lib.N71_2FinHol
import QuantumZipper.Proofs.RS.TailBounds
import QuantumZipper.Proofs.RS.TransienceCanon

/-!
# 71.2, the derivative at the tip is small (moment bound)

The Rohde–Schramm supermartingale with `r = 2/κ` has the exponents `λ = 1 + 2/κ` and `ζ = 2/κ`:
`E |h'|^λ (Im h)^ζ ≤ y^ζ` for the reverse flow `h` started at `iy`. So on `Im h ≥ c` the derivative exceeds
`y^ε`, `ε = 1/(κ+2)`, with probability at most `c^{-ζ} y^{ζ/2}`. This is summable over dyadic `y`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The exponent of the derivative. -/
def eps (κ : ℝ) : ℝ := 1 / (κ + 2)

theorem eps_pos {κ : ℝ} (hκ : 0 < κ) : 0 < eps κ := by unfold eps; positivity

theorem lam_eq {κ : ℝ} (hκ : 0 < κ) : rsLam κ (2 / κ) = (κ + 2) / κ := by
  unfold rsLam; field_simp; ring

theorem zeta_eq {κ : ℝ} (hκ : 0 < κ) : rsZeta κ (2 / κ) = 2 / κ := by
  unfold rsZeta; field_simp; ring

theorem dyI {y : ℝ} (hy : 0 < y) : (y : ℂ) * Complex.I ∈ H := by show 0 < ((y : ℂ) * Complex.I).im; simpa

/-- One-point bound for the reverse flow. -/
theorem prob_rev (hB : IsBrownianReal B P) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) {y c : ℝ} (hy : 0 < y)
    (hc : 0 < c) :
    P {ω | c ≤ (revMap (drive κ B ω) T (y * Complex.I)).im ∧
        y ^ eps κ < ‖deriv (revMap (drive κ B ω) T) (y * Complex.I)‖} ≤
      ENNReal.ofReal (c ^ (-(2 / κ)) * y ^ (1 / κ)) := by
  have hz : (y : ℂ) * Complex.I ∈ H := dyI hy
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  have hn : ‖(y : ℂ) * Complex.I‖ = y := by simp [abs_of_pos hy]
  obtain ⟨B', hBm, hBc, hB0, hBr, hBe⟩ := exists_good_version0 hB
  have hdr : ∀ᵐ ω ∂P, drive κ B' ω = drive κ B ω := by
    filter_upwards [hBe] with ω hω
    exact funext fun t => by simp only [drive, hω]
  have hr : 0 ≤ 2 / κ := by positivity
  have hE := rs_martingale_bound hBr hκ hr hT hz
  rw [him, hn, div_self hy.ne', Real.one_rpow, mul_one, zeta_eq hκ] at hE
  set F : Ω → ℝ := fun ω => rsIntegrand κ (2 / κ) (drive κ B' ω) T (y * Complex.I)
  have hE' : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (y ^ (2 / κ)) := by
    refine le_of_eq_of_le ?_ hE
    simp only [F, rsIntegrand, zeta_eq hκ]
  set d : ℝ := y ^ (1 / κ) * c ^ (2 / κ) with hd
  have hd0 : 0 < d := by positivity
  have hmeas : Measurable fun ω => ENNReal.ofReal (F ω) := by
    have hd := measurable_deriv_revMap_drive κ hBm hBc hz hT
    have hu := ReverseFlow.measurable_revMap_drive κ B' hBm hBc _ hz hT
    exact (((hd.norm.pow_const _).mul ((Complex.measurable_im.comp hu).pow_const _)).mul
      (((Complex.measurable_im.comp hu).div hu.norm).pow_const _)).ennreal_ofReal
  have hsub : P {ω | c ≤ (revMap (drive κ B ω) T (y * Complex.I)).im ∧
        y ^ eps κ < ‖deriv (revMap (drive κ B ω) T) (y * Complex.I)‖} ≤
      P {ω | ENNReal.ofReal d ≤ ENNReal.ofReal (F ω)} := by
    refine measure_mono_ae ?_
    filter_upwards [hdr] with ω hω
    rintro ⟨h1, h2⟩
    rw [← hω] at h1 h2
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [F, rsIntegrand, zeta_eq hκ, lam_eq hκ]
    set u := revMap (drive κ B' ω) T (y * Complex.I)
    have hu : 0 < u.im := hc.trans_le h1
    have hun : 0 < ‖u‖ := hu.trans_le (Complex.im_le_norm _)
    have hS : 1 ≤ (u.im / ‖u‖) ^ (-2 * (2 / κ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hu hun)
        ((div_le_one hun).2 (Complex.im_le_norm _)) (by linarith)
    have e1 : y ^ (1 / κ) ≤ ‖deriv (revMap (drive κ B' ω) T) (y * Complex.I)‖ ^ ((κ + 2) / κ) := by
      have : y ^ (1 / κ) = (y ^ eps κ) ^ ((κ + 2) / κ) := by
        rw [← Real.rpow_mul hy.le]; congr 1; unfold eps; field_simp
      rw [this]
      exact Real.rpow_le_rpow (by positivity) h2.le (by positivity)
    have e2 : c ^ (2 / κ) ≤ u.im ^ (2 / κ) := Real.rpow_le_rpow hc.le h1 hr
    calc d ≤ ‖deriv (revMap (drive κ B' ω) T) (y * Complex.I)‖ ^ ((κ + 2) / κ) * u.im ^ (2 / κ) := by
          rw [hd]; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hS
  refine hsub.trans ((meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.2 hd0).ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hE' _).trans ?_))
  rw [← ENNReal.ofReal_div_of_pos hd0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : y ^ (2 / κ) = y ^ (1 / κ) * y ^ (1 / κ) := by rw [← Real.rpow_add hy]; congr 1; ring
  rw [hd, this, Real.rpow_neg hc.le]
  field_simp

/-- The dyadic heights. -/
def dy (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_eq (n : ℕ) : dy n = (1 / 2 : ℝ) ^ n := by unfold dy; rw [one_div, inv_pow]

/-- The bad event at time `t`, height `2^{-n}` and level `1/(m+1)`. -/
def Bad (κ : ℝ) (W : ℝ → ℝ) (m n : ℕ) (t : ℝ) : Prop :=
  1 / ((m : ℝ) + 1) ≤ (fwdMapInv W t (dy n * Complex.I)).im ∧
    dy n ^ eps κ < ‖deriv (fwdMapInv W t) (dy n * Complex.I)‖

/-- At a fixed time, almost surely only finitely many dyadic heights are bad. -/
theorem ae_not_bad (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ (drive κ B ω) m n T := by
  rw [ae_all_iff]
  intro m
  have hc : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hR := UnzipInvariance.isBrownianReal_revBM hB.toIsPreBrownianReal hBc T.toNNReal
  have hle : ∀ n, P {ω | Bad κ (drive κ B ω) m n T} ≤
      ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ (-(2 / κ)) * ((1 / 2 : ℝ) ^ (1 / κ)) ^ n) := by
    intro n
    have h := prob_rev hR hκ hT (dy_pos n) hc
    have e : (dy n) ^ (1 / κ) = ((1 / 2 : ℝ) ^ (1 / κ)) ^ n := by
      rw [dy_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e] at h
    refine le_of_eq_of_le (congrArg P (ext fun ω => ?_)) h
    have heq : EqOn (fwdMapInv (drive κ B ω) T)
        (revMap (drive κ (UnzipInvariance.revBM B T.toNNReal) ω) T) H := fun w hw =>
      fwdMapInv_drive_eq_revMap_revBM κ B hT (hBc ω) (hB0 ω) hw
    have hz := dyI (dy_pos n)
    have hd := (heq.eventuallyEq_of_mem (isOpen_H.mem_nhds hz)).deriv_eq
    simp only [Bad, mem_ofPred_eq, hd, heq hz]
  have hq : (1 / 2 : ℝ) ^ (1 / κ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hsm : Summable fun n : ℕ => (1 / ((m : ℝ) + 1)) ^ (-(2 / κ)) * ((1 / 2 : ℝ) ^ (1 / κ)) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  have hsum : ∑' n, P {ω | Bad κ (drive κ B ω) m n T} ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ,
      (1 / ((m : ℝ) + 1)) ^ (-(2 / κ)) * ((1 / 2 : ℝ) ^ (1 / κ)) ^ n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
    exact ENNReal.tsum_le_tsum hle
  exact ae_eventually_notMem hsum

/-- Few bad heights make the time flat, when the tip is in the open half-plane. -/
theorem exists_flat {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {κ t : ℝ} (ht : 0 ≤ t)
    (hκ : 0 < κ) (hb : ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ W m n t)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W t (y * Complex.I)) (𝓝[>] 0) (𝓝 (trace W t)))
    (hH : trace W t ∈ H) : ∃ M : ℕ, Flat W (eps κ) M t := by
  have hε := eps_pos hκ
  have hi : 0 < (trace W t).im := hH
  have hdy : Tendsto dy atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall dy_pos⟩
    simp only [funext dy_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n => (fwdMapInv W t (dy n * Complex.I)).im) atTop (𝓝 (trace W t).im) :=
    (Complex.continuous_im.tendsto _).comp (hlim.comp hdy)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hi
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((h1.eventually_const_lt hm).and (hb m))
  have hgood : ∀ n ≥ n₀, ‖deriv (fwdMapInv W t) (dy n * Complex.I)‖ ≤ dy n ^ eps κ := fun n hn => by
    by_contra h
    exact (hn₀ n hn).2 ⟨(hn₀ n hn).1.le, not_le.1 h⟩
  set S : ℝ := ∑ k ∈ Finset.range n₀, ‖deriv (fwdMapInv W t) (dy k * Complex.I)‖ / dy k ^ eps κ
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (dy_pos k).le _)
  have hall : ∀ n, ‖deriv (fwdMapInv W t) (dy n * Complex.I)‖ ≤ (1 + S) * dy n ^ eps κ := by
    intro n
    have hp : 0 < dy n ^ eps κ := Real.rpow_pos_of_pos (dy_pos n) _
    rcases le_or_gt n₀ n with hn | hn
    · exact (hgood n hn).trans (le_mul_of_one_le_left hp.le (by linarith))
    · rw [← div_le_iff₀ hp]
      have := Finset.single_le_sum (f := fun k => ‖deriv (fwdMapInv W t) (dy k * Complex.I)‖ / dy k ^ eps κ)
        (fun k _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (dy_pos k).le _)) (Finset.mem_range.2 hn)
      exact this.trans (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_ge (koebeStepConst ^ 2 * (1 + S))
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨n, -, h2, h3⟩ := exists_dyadic_level hy.1 hy.2
  have hd := (deriv_ratio_le_vertical (differentiableOn_fwdMapInv hW hW0 ht) (injOn_fwdMapInv hW hW0 ht)
    (dy_pos n) (s := y / dy n) (by
      have : 1 ≤ y / dy n := (one_le_div (dy_pos n)).2 h2
      linarith) ((div_le_iff₀ (dy_pos n)).2 h3)).1
  rw [div_mul_cancel₀ _ (dy_pos n).ne'] at hd
  have hle : dy n ^ eps κ ≤ y ^ eps κ := Real.rpow_le_rpow (dy_pos n).le h2 hε.le
  have hy0 : 0 ≤ y ^ eps κ := Real.rpow_nonneg hy.1.le _
  calc _ ≤ _ := hd
    _ ≤ koebeStepConst ^ 2 * ((1 + S) * dy n ^ eps κ) := by gcongr; exact hall n
    _ ≤ koebeStepConst ^ 2 * ((1 + S) * y ^ eps κ) := by gcongr
    _ = (koebeStepConst ^ 2 * (1 + S)) * y ^ eps κ := by ring
    _ ≤ M * y ^ eps κ := by gcongr

end IGBlueprint.Lib.N71_2Fin
