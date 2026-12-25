import IGBlueprint.S76WeldingData
import MoT.S04L1

/-!
# The transition kernel of the conditioned motion, and the motion given its past

The kernel in the definition of the positive motion of Section 76 is the kernel `qKer` of a Brownian motion with drift conditioned to stay positive,
also from the starting point zero. The rest is the law of this motion after a time, given finitely many earlier values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.StripLaw

open MoT.S04L1

abbrev Path := C(ℝ≥0, ℝ)

/-! ## The kernels -/

/-- From a positive point the kernel of Section 76 is that of `MoT`. -/
theorem density_pos {v m : ℝ} (hv : 0 < v) (hm : 0 < m) (t : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    killedDriftDensity v m t x y * (1 - Real.exp (-2 * m * y / v)) / (1 - Real.exp (-2 * m * x / v)) = qKer v m t x y := by
  have h1 : (0 : ℝ) < 1 - Real.exp (-2 * m * x / v) := by
    have : -2 * m * x / v < 0 := div_neg_of_neg_of_pos (by nlinarith [mul_pos hm hx]) hv
    have h2 := Real.exp_lt_exp.2 this
    rw [Real.exp_zero] at h2; linarith
  have e : ∀ z : ℝ, Real.exp (-(z ^ 2) / (2 * v * t)) / √(2 * π * v * t) = gKer v t z := fun z => by
    unfold gKer; rw [div_eq_inv_mul, mul_assoc (2 * π), mul_assoc 2 v]
  have e2 : (m * (y - x) - m ^ 2 * t / 2) / v = m * (y - x) / v - m ^ 2 * t / (2 * v) := by field_simp
  have hc : v / (2 * m) ≠ 0 := by positivity
  simp only [killedDriftDensity, qKer, hx.ne', ite_false, pKill, sFun, hm.ne', e, e2]
  field_simp

/-- **The kernel of Section 76 is that of `MoT`**, also from zero, where the limit exists. -/
theorem density_eq {v m t : ℝ} (hv : 0 < v) (hm : 0 < m) (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    positiveDriftDensity v m t x y = qKer v m t x y := by
  unfold positiveDriftDensity
  rcases hx.eq_or_lt with rfl | hx
  · simp only [lt_irrefl, ite_false]
    refine Tendsto.limUnder_eq ?_
    let k : ℝ → ℝ := fun x => (4 * π * shc (m * x / v))⁻¹ * (y ^ 2 * cKer v m t x y * (4 * π * shc (x * y / (v * t))) *
      (4 * π * shc (m * y / v)))
    have hs := continuous_shc
    have hc : Continuous k := by
      have h1 : Continuous fun x => (4 * π * shc (m * x / v))⁻¹ :=
        (by fun_prop : Continuous fun x => 4 * π * shc (m * x / v)).inv₀ fun x =>
          (mul_pos (by positivity) (shc_pos _)).ne'
      have h2 : Continuous fun x => cKer v m t x y := by unfold cKer; fun_prop
      exact h1.mul (by fun_prop)
    rw [qKer_eq hv ht m le_rfl hy]
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    rw [density_pos hv hm t ha y, qKer_eq hv ht m ha.le hy]
  · simp only [hx, ite_true]
    exact density_pos hv hm t hx y

/-- The law after the time `t`, from `x`. -/
def nxt (v m t x : ℝ) : Measure ℝ := weight (volume.restrict (Ioi 0)) (qKer v m t x)

theorem nxt_eq {v m t : ℝ} (hv : 0 < v) (hm : 0 < m) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t x) = nxt v m t x := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [density_eq hv hm ht hx hy]

theorem measurable_nxt (v m t : ℝ) : Measurable (nxt v m t) := by
  have h : Measurable (Function.uncurry fun x y => ENNReal.ofReal (qKer v m t x y)) := (measurable_qKer v m t).ennreal_ofReal
  have e : nxt v m t = (Kernel.withDensity (Kernel.const ℝ (volume.restrict (Ioi (0 : ℝ))))
      fun x y => ENNReal.ofReal (qKer v m t x y)) := by
    funext x
    rw [Kernel.withDensity_apply _ h, Kernel.const_apply]; rfl
  rw [e]; exact Kernel.measurable _

theorem lintegral_nxt (v m t x : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂nxt v m t x = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer v m t x y) * g y :=
  lintegral_withDensity_eq_lintegral_mul _ ((measurable_qKer v m t).comp measurable_prodMk_left).ennreal_ofReal hg

/-! ## The motion given its past -/

variable {v m : ℝ}

theorem eval_law (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g (w t) ∂condPosFrom v m x = ∫⁻ y, g y ∂nxt v m t x := by
  have h := markov (d := m) hv hx ht (Φ := fun p => g p.1) (hg.comp measurable_fst)
  have hp := isProbabilityMeasure_condPosFrom v m
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [h, lintegral_nxt _ _ _ _ hg]

theorem isProb_nxt (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) : IsProbabilityMeasure (nxt v m t x) := by
  have h := eval_law (m := m) hv hx ht (g := fun _ => 1) measurable_const
  have := isProbabilityMeasure_condPosFrom v m x
  simp only [lintegral_const, measure_univ, one_mul] at h
  exact ⟨h.symm⟩

theorem measurable_lnxt (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable fun x => ∫⁻ y, g y ∂nxt v m t x :=
  (Measure.measurable_lintegral hg).comp (measurable_nxt v m t)

/-- One time of the past. -/
theorem past_one (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {φ g : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hg : Measurable g) :
    ∫⁻ w, φ (w s) * g (w (s + t)) ∂condPosFrom v m x = ∫⁻ w, φ (w s) * ∫⁻ y, g y ∂nxt v m t (w s) ∂condPosFrom v m x := by
  have hp := isProbabilityMeasure_condPosFrom v m
  rcases eq_zero_or_pos s with rfl | hs
  · have h0 := ae_condPosFrom_zero v m hx
    have e1 : ∫⁻ w, φ (w 0) * g (w (0 + t)) ∂condPosFrom v m x = ∫⁻ w, φ x * g (w t) ∂condPosFrom v m x :=
      lintegral_congr_ae (h0.mono fun w hw => by simp only [hw, zero_add])
    have e2 : ∫⁻ w, φ (w 0) * ∫⁻ y, g y ∂nxt v m t (w 0) ∂condPosFrom v m x =
        ∫⁻ _, φ x * ∫⁻ y, g y ∂nxt v m t x ∂condPosFrom v m x :=
      lintegral_congr_ae (h0.mono fun w hw => by simp only [hw])
    rw [e1, e2, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (f := fun w : Path => g (w t)) (hg.comp (measurable_eval t)), eval_law hv hx ht hg]
  · have h1 := markov (d := m) hv hx hs (Φ := fun p => φ p.1 * g (p.2 t))
      ((hφ.comp measurable_fst).mul (hg.comp ((measurable_eval t).comp measurable_snd)))
    have h2 := markov (d := m) hv hx hs (Φ := fun p => φ p.1 * ∫⁻ y, g y ∂nxt v m t p.1)
      ((hφ.comp measurable_fst).mul ((measurable_lnxt _ hg).comp measurable_fst))
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    dsimp only
    rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (f := fun w : Path => g (w t)) (hg.comp (measurable_eval t)),
      eval_law hv (le_of_lt hy) ht hg]

/-- Finitely many times of the past, all cut at `s`. -/
theorem past_fin (hv : 0 < v) {t : ℝ≥0} (ht : 0 < t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∀ {x : ℝ}, 0 ≤ x → ∀ (s : ℝ≥0) (τ : Fin n → ℝ≥0), StrictMono τ → (∀ i, 0 < τ i) → ∀ Φ : (Fin n → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ w, Φ (fun i => w (min s (τ i))) * g (w (s + t)) ∂condPosFrom v m x =
        ∫⁻ w, Φ (fun i => w (min s (τ i))) * ∫⁻ y, g y ∂nxt v m t (w s) ∂condPosFrom v m x := by
  induction n with
  | zero =>
    intro x hx s τ _ _ Φ _
    have h0 : ∀ y : Fin 0 → ℝ, Φ y = Φ 0 := fun y => by rw [Subsingleton.elim y 0]
    simp only [h0 fun i => _]
    exact past_one hv hx s ht (φ := fun _ => Φ 0) measurable_const hg
  | succ n ih =>
    intro x hx s τ hτ hτ0 Φ hΦ
    rcases le_or_gt s (τ 0) with h | h
    · have e : ∀ i, min s (τ i) = s := fun i => min_eq_left (h.trans (hτ.monotone (Fin.zero_le i)))
      simp only [e]
      exact past_one hv hx s ht (φ := fun a => Φ fun _ => a) (hΦ.comp (measurable_pi_iff.2 fun _ => measurable_id)) hg
    · let r : ℝ≥0 := s - τ 0
      have hr : τ 0 + r = s := add_tsub_cancel_of_le h.le
      let σ : Fin n → ℝ≥0 := fun i => τ i.succ - τ 0
      have hlt : ∀ i : Fin n, τ 0 < τ i.succ := fun i => hτ (Fin.succ_pos i)
      have hσ : ∀ i, τ 0 + min r (σ i) = min s (τ i.succ) := fun i => by
        rw [← min_add_add_left, hr, add_tsub_cancel_of_le (hlt i).le]
      let H : ℝ × Path → Fin (n + 1) → ℝ := fun p => Fin.cons p.1 fun i : Fin n => p.2 (min r (σ i))
      have hH : Measurable H := (measurable_cons n).comp
        (measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_eval _).comp measurable_snd))
      have e : ∀ w : Path, H (w (τ 0), shiftPath (τ 0) w) = fun i => w (min s (τ i)) := fun w => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [H, Fin.cons_zero, min_eq_right h.le]
        · simp only [H, Fin.cons_succ, shiftPath, ContinuousMap.coe_mk, hσ]
      have h1 := markov (d := m) hv hx (hτ0 0) (Φ := fun p => Φ (H p) * g (p.2 (r + t)))
        ((hΦ.comp hH).mul (hg.comp ((measurable_eval _).comp measurable_snd)))
      have h2 := markov (d := m) hv hx (hτ0 0) (Φ := fun p => Φ (H p) * ∫⁻ y, g y ∂nxt v m t (p.2 r))
        ((hΦ.comp hH).mul ((measurable_lnxt _ hg).comp ((measurable_eval _).comp measurable_snd)))
      simp only [e] at h1 h2
      simp only [shiftPath, ContinuousMap.coe_mk, ← add_assoc, hr] at h1 h2
      refine h1.trans (Eq.trans ?_ h2.symm)
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      congr 1
      exact ih (le_of_lt hy) r σ (fun i j hij => tsub_lt_tsub_right_of_le (hlt i).le (hτ (Fin.succ_lt_succ_iff.2 hij)))
        (fun i => tsub_pos_of_lt (hlt i)) (fun z => Φ (Fin.cons y z)) (hΦ.comp ((measurable_cons n).comp measurable_prodMk_left))

end MoT.Weld.StripLaw
