import IGBlueprint.Lib.N75_1FinSwi
import IGBlueprint.Lib.N75_0FinDrift
import IGBlueprint.Lib.N76_9FinGir
import QuantumZipper.Proofs.ItoLite.Oscillation

/-!
# Node 75.1: exponential moments of the noise near the ends of the window

`osc_moment`: under the law with density `zn` the oscillation of the noise on the first and the last three units of time of `[-n,n]` has
exponential moments which do not depend on `n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N73_1Fin QuantumZipper.RS QuantumZipper.BMOsc IGBlueprint.Lib.N76_9Fin
open QuantumZipper (bmOsc measurable_bmOsc bmOsc_eq_iSup_subtype)

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

omit mΩ in
theorem osc_bdd {ω : Ω} (hc : Continuous (B · ω)) (t s : ℝ≥0) : BddAbove (range fun x : Icc t (t+s) => |B x ω - B t ω|) := by
  have h := (isCompact_Icc (a := t) (b := t+s)).bddAbove_image (f := fun r => |B r ω - B t ω|) (hc.sub continuous_const).abs.continuousOn
  rwa [image_eq_range] at h

theorem le_osc {ω : Ω} (hc : Continuous (B · ω)) {t s r : ℝ≥0} (hr : r ∈ Icc t (t+s)) : |B r ω - B t ω| ≤ bmOsc B t s ω := by
  rw [bmOsc_eq_iSup_subtype hc]
  exact le_ciSup (osc_bdd hc t s) ⟨r,hr⟩

theorem osc_drf {b : ℝ} {z : ℝ≥0} (hBc : ∀ ω, Continuous (B · ω)) (t s : ℝ≥0) (ω : Ω) :
    bmOsc (drf b z B) t s ω ≤ bmOsc B t s ω + |b| * s := by
  rw [bmOsc_eq_iSup_subtype (continuous_drf hBc ω)]
  haveI : Nonempty (Icc t (t+s)) := ⟨⟨t, le_rfl, le_self_add⟩⟩
  refine ciSup_le fun x => ?_
  have h1 := le_osc (hBc ω) x.2
  have h2 : |((min (x : ℝ≥0) z : ℝ≥0) : ℝ) - (min t z : ℝ≥0)| ≤ s := by
    have a1 : (t : ℝ) ≤ (x : ℝ≥0) := NNReal.coe_le_coe.2 x.2.1
    have a2 : ((x : ℝ≥0) : ℝ) ≤ t+s := by exact_mod_cast x.2.2
    rw [NNReal.coe_min, NNReal.coe_min]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, abs_of_nonneg (by linarith)]
    exact max_le (by linarith) s.2
  have h3 : drf b z B x ω - drf b z B t ω = (B x ω - B t ω) + b*(((min (x : ℝ≥0) z : ℝ≥0) : ℝ) - (min t z : ℝ≥0)) := by unfold drf; ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- Exponential moments of the oscillation of a Brownian motion. -/
theorem osc_exp (lam : ℝ) (hl : 0 ≤ lam) (s : ℝ≥0) (hs : 0 < s) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → (∀ t, Measurable (B t)) →
      (∀ ω, Continuous (B · ω)) → ∀ t, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam*bmOsc B t s ω)) ∂P ≤ M := by
  have hs' : (0 : ℝ) < s := hs
  set c := lam + (lam+1)^2*s/2
  let a (k : ℕ) : ℝ := 2*Real.exp c*Real.exp (-(k : ℝ))
  have ha : Summable a := Real.summable_exp_neg_nat.mul_left _
  refine ⟨ENNReal.ofReal (Real.exp lam) + ∑' k, ENNReal.ofReal (a k), ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha.tsum_ofReal_ne_top⟩, ?_⟩
  intro Ω _ P B hB hBm hBc t
  haveI := hB.isGaussianProcess.isProbabilityMeasure
  have hO := measurable_bmOsc hBm hBc t s
  let A (k : ℕ) : Set Ω := {ω | (k+1 : ℝ) < bmOsc B t s ω}
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_lt measurable_const hO
  let w (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam*(k+2)))
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (lam*bmOsc B t s ω)) ≤ ENNReal.ofReal (Real.exp lam) + ∑' k, (A k).indicator (fun _ => w k) ω := by
    rcases le_or_gt (bmOsc B t s ω) 1 with h | h
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
      nlinarith
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k+1 : ℝ) < bmOsc B t s ω ∧ bmOsc B t s ω ≤ k+2 := by
        have h1 : 2 ≤ ⌈bmOsc B t s ω⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h)
        refine ⟨⌈bmOsc B t s ω⌉₊ - 2, ?_, ?_⟩
        · have h2 := Nat.ceil_lt_add_one (a := bmOsc B t s ω) (by linarith)
          rw [Nat.cast_sub h1, Nat.cast_ofNat]; linarith
        · have h2 := Nat.le_ceil (bmOsc B t s ω)
          rw [Nat.cast_sub h1, Nat.cast_ofNat]; linarith
      refine le_trans ?_ (le_trans (ENNReal.le_tsum k) le_add_self)
      rw [indicator_of_mem (show ω ∈ A k from hk1)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk2 hl))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum fun k => (measurable_const.indicator (hA k)).aemeasurable]
  refine add_le_add (by simp) (ENNReal.tsum_le_tsum fun k => ?_)
  rw [lintegral_indicator_const (hA k)]
  refine (mul_le_mul_right (bmOsc_tail hB hBm hBc t s hs (show (0 : ℝ) < k+1 by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : lam*(k+2) + -((k+1 : ℝ)^2)/(2*s) ≤ c + -(k : ℝ) := by
    have h4 : 0 ≤ ((k+1 : ℝ)-(lam+1)*s)^2/(2*s) := by positivity
    have h5 : ((k+1 : ℝ)-(lam+1)*s)^2/(2*s) = (k+1 : ℝ)^2/(2*s) - (lam+1)*(k+1) + (lam+1)^2*s/2 := by field_simp; ring
    rw [h5] at h4
    rw [neg_div]
    simp only [c]
    linarith
  calc Real.exp (lam*(k+2))*(2*Real.exp (-((k+1 : ℝ)^2)/(2*s))) = 2*Real.exp (lam*(k+2) + -((k+1 : ℝ)^2)/(2*s)) := by rw [Real.exp_add]; ring
    _ ≤ 2*Real.exp (c + -(k : ℝ)) := by gcongr
    _ = a k := by rw [Real.exp_add]; simp only [a]; ring

/-- The same under the density of a drift. -/
theorem osc_tilt (lam b : ℝ) (hl : 0 ≤ lam) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → (∀ t, Measurable (B t)) →
      (∀ ω, Continuous (B · ω)) → ∀ (z t : ℝ≥0),
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam*(bmOsc B 0 3 ω + 2*bmOsc B t 3 ω))) ∂weight P (dns b z B) ≤ M := by
  obtain ⟨M₁, h1, H1⟩ := osc_exp (2*lam) (by positivity) 3 (by norm_num)
  obtain ⟨M₂, h2, H2⟩ := osc_exp (4*lam) (by positivity) 3 (by norm_num)
  let k := ENNReal.ofReal (Real.exp (lam*(9*|b|)))
  refine ⟨k*(M₁+M₂), by finiteness, fun Ω _ P B hB hBm hBc z t => ?_⟩
  have hp := hB.toIsPreBrownianReal
  let F (f : QuantumZipper.RS.CPath) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam*(bmOsc canonBM 0 3 f + 2*bmOsc canonBM t 3 f)))
  have hO (u : ℝ≥0) := measurable_bmOsc measurable_canonBM continuous_canonBM u 3
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((hO 0).add ((hO t).const_mul 2)).const_mul lam))
  have hm1 := measurable_toCPath hBm hBc
  have hm2 := measurable_toCPath (measurable_drf (b := b) (z := z) hBm) (continuous_drf hBc)
  have e1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam*(bmOsc B 0 3 ω + 2*bmOsc B t 3 ω))) ∂weight P (dns b z B) =
      ∫⁻ f, F f ∂(weight P (dns b z B)).map (toCPath B hBc) := (lintegral_map hF hm1).symm
  rw [e1, cm_drift hB hBm hBc, lintegral_map hF hm2]
  have o1 := measurable_bmOsc hBm hBc 0 3
  have o2 := measurable_bmOsc hBm hBc t 3
  have m1 : Measurable fun ω => ENNReal.ofReal (Real.exp (2*lam*bmOsc B 0 3 ω)) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (o1.const_mul _))
  have m2 : Measurable fun ω => ENNReal.ofReal (Real.exp (4*lam*bmOsc B t 3 ω)) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (o2.const_mul _))
  calc ∫⁻ ω, F (toCPath (drf b z B) (continuous_drf hBc) ω) ∂P
      ≤ ∫⁻ ω, k*(ENNReal.ofReal (Real.exp (2*lam*bmOsc B 0 3 ω)) + ENNReal.ofReal (Real.exp (4*lam*bmOsc B t 3 ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        have a1 := osc_drf (b := b) (z := z) hBc 0 3 ω
        have a2 := osc_drf (b := b) (z := z) hBc t 3 ω
        have a3 : F (toCPath (drf b z B) (continuous_drf hBc) ω) =
          ENNReal.ofReal (Real.exp (lam*(bmOsc (drf b z B) 0 3 ω + 2*bmOsc (drf b z B) t 3 ω))) := rfl
        rw [a3, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        set x := bmOsc B 0 3 ω
        set y := bmOsc B t 3 ω
        have a4 : lam*(bmOsc (drf b z B) 0 3 ω + 2*bmOsc (drf b z B) t 3 ω) ≤ lam*(9*|b|) + lam*(x+2*y) := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hl
          push_cast at a1 a2
          linarith
        refine (Real.exp_le_exp.2 a4).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rcases le_total (2*y) x with h | h
        · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
          nlinarith
        · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
          nlinarith
    _ = k*(∫⁻ ω, ENNReal.ofReal (Real.exp (2*lam*bmOsc B 0 3 ω)) ∂P + ∫⁻ ω, ENNReal.ofReal (Real.exp (4*lam*bmOsc B t 3 ω)) ∂P) := by
        exact (lintegral_const_mul k (m1.add m2)).trans (congrArg (k * ·) (lintegral_add_left m1 _))
    _ ≤ k*(M₁+M₂) := by
        gcongr
        · exact H1 Ω P B hp hBm hBc 0
        · exact H2 Ω P B hp hBm hBc t

end

/-! ### The noise of the ray -/

variable {q ρ μ : ℝ}

/-- The noise from time `s`, continuous for all rays. -/
def bn (q ρ s : ℝ) (t : ℝ≥0) (e : PlaneRay) : ℝ := ns q ρ (planeContinuous e) (s+t) - ns q ρ (planeContinuous e) s

theorem ns_cont (e : PlaneRay) : Continuous (ns q ρ (planeContinuous e)) := by
  have h := planeContinuous_cont e
  have hU := h.1.1
  have hX := h.2
  unfold ns readNoise
  fun_prop

theorem ns_meas (t : ℝ) : Measurable fun e : PlaneRay => ns q ρ (planeContinuous e) t :=
  (measurable_readNoise q ρ 0 t).comp measurable_planeContinuous

theorem pc_eq {e : PlaneRay} (h : e.generated ∧ Continuous e.X) : planeContinuous e = e := by
  have hc : e ∈ planeCont := ⟨continuous_of_generated h.1, h.2⟩
  rw [planeContinuous, if_pos hc]

theorem bn_meas (s : ℝ) (t : ℝ≥0) : Measurable (bn q ρ s t) := (ns_meas _).sub (ns_meas _)

theorem bn_cont (s : ℝ) (e : PlaneRay) : Continuous (bn q ρ s · e) :=
  ((ns_cont e).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const

theorem ns_center' (q ρ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (e : PlaneRay) (s t : ℝ) :
    e.reciprocalCenter ρ t - e.reciprocalCenter ρ s = -2*(Real.sqrt q*(ns q ρ e t - ns q ρ e s))/(ρ+2) := by
  have hn : ρ + 2 ≠ 0 := by linarith
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  simp only [ns, N20_0.readNoise, PlaneRay.reciprocalCenter, PlaneRay.reciprocalU, PlaneRay.reciprocalGap]
  field_simp
  ring

theorem bn_brown (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) : IsBrownianReal (bn q ρ s) (wpLaw q ρ 0) := by
  obtain ⟨B, hBm, hB, h⟩ := N75_0Fin.driftStep q ρ 0 hq hρ s
  have hn : ρ + 2 ≠ 0 := by linarith
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have he (t : ℝ≥0) (e : PlaneRay) : B t e = ns q ρ e (s+t) - ns q ρ e s := by
    have h1 := h e t
    rw [ns_center' q ρ hq hρ] at h1
    rw [mul_zero, zero_mul, add_zero] at h1
    have h2 := (div_left_inj' hn).1 h1
    exact mul_left_cancel₀ hs (by linarith)
  refine ⟨hB.toIsPreBrownianReal.congr fun t => ?_, ae_of_all _ (bn_cont s)⟩
  filter_upwards [wp_gen (μ := 0) hq hρ] with e hg
  rw [he, bn, pc_eq hg]

/-- **Exponential moments at the ends of the window.** -/
theorem osc_moment (hq : 0 < q) (hρ : -2 < ρ) (μ : ℝ) (lam : ℝ) (hl : 0 ≤ lam) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (n : ℕ) (t : ℝ≥0),
    ∫⁻ e, ENNReal.ofReal (Real.exp (lam*(bmOsc (bn q ρ (-n)) 0 3 e + 2*bmOsc (bn q ρ (-n)) t 3 e))) ∂weight (wpLaw q ρ 0) (zn q ρ μ n) ≤ M := by
  obtain ⟨M, hM, H⟩ := osc_tilt lam (Real.sqrt q*μ) hl
  refine ⟨M, hM, fun n t => ?_⟩
  have h := H PlaneRay (wpLaw q ρ 0) (bn q ρ (-n)) (bn_brown hq hρ _) (bn_meas _) (bn_cont _) (2*n) t
  have e : weight (wpLaw q ρ 0) (dns (Real.sqrt q*μ) (2*n) (bn q ρ (-n))) = weight (wpLaw q ρ 0) (zn q ρ μ n) := by
    refine withDensity_congr_ae ?_
    filter_upwards [wp_gen (μ := 0) hq hρ] with e hg
    unfold dns zn bn
    rw [pc_eq hg]
    push_cast
    rw [show -(n : ℝ)+2*n = n by ring]
  rwa [e] at h

end IGBlueprint.Lib.N75_1Fin
