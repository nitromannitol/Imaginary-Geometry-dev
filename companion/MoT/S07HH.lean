import MoT.S07HF
import MoT.S07HG

/-!
# S07H, file H: from a zero generator to a martingale, for a pair of points

`martingale_state`: a function of the state and of `B` which is annihilated by the generator and bounded up to `L` is a martingale up to
`L`. The integral of `|c|` and `B` are localized by the exit times `ex`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07H

open InteractingSLE.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {γ r : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {u₀ v₀ : Ω → ℝ}
  {c : ℝ → Ω → ℝ}

/-- The region of the state where the observables are smooth. -/
def reg (z z' : ℂ) : Set (St × ℝ) := {p | ‖z‖ * Real.exp (p.1.1.1).re < 1 ∧ ‖z'‖ * Real.exp (p.1.1.2.1).re < 1}

theorem isOpen_reg (z z' : ℂ) : IsOpen (reg z z') := by
  have h1 : Continuous fun p : St × ℝ => ‖z‖ * Real.exp (p.1.1.1).re :=
    continuous_const.mul (Real.continuous_exp.comp (Complex.continuous_re.comp (by fun_prop)))
  have h2 : Continuous fun p : St × ℝ => ‖z'‖ * Real.exp (p.1.1.2.1).re :=
    continuous_const.mul (Real.continuous_exp.comp (Complex.continuous_re.comp (by fun_prop)))
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

def cpt' (R : ℝ) : Set (St × ℝ) := Metric.closedBall 0 R ∩ {p | (p.1.1.1).re ≤ 0 ∧ (p.1.1.2.1).re ≤ 0}

theorem isCompact_cpt' (R : ℝ) : IsCompact (cpt' R) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  exact (isClosed_le (Complex.continuous_re.comp (by fun_prop)) continuous_const).inter
    (isClosed_le (Complex.continuous_re.comp (by fun_prop)) continuous_const)

theorem cpt'_subset {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (R : ℝ) : cpt' R ⊆ reg z z' := fun p hp => by
  have h {z : ℂ} (hz : z ∈ D) {a : ℝ} (ha : a ≤ 0) : ‖z‖ * Real.exp a < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ha)).trans_lt (mem_D.1 hz)
  exact ⟨h hz hp.2.1, h hz' hp.2.2⟩

/-- The bound for `E` on the disk of radius `ρ`. -/
def Cb (ρ : ℝ) : ℝ := 2 / ((1 - ρ) * (1 - ρ)) + 1

theorem Cb_nonneg (ρ : ℝ) : 0 ≤ Cb ρ := by have := mul_self_nonneg (1 - ρ); unfold Cb; positivity

/-- The process which is localized. -/
def Jp (B : ℝ≥0 → Ω → ℝ) (c : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := (∫ s in (0 : ℝ)..t, |c s ω|) + |B t ω|

namespace Drive

variable (H : Drive γ r 𝓕 P B u₀ v₀ c)
include H

theorem contJ (ω : Ω) : Continuous (Jp B c · ω) :=
  ((intervalIntegral.continuous_primitive (fun a b => (H.intc ω a b).abs) 0).comp NNReal.continuous_coe).add (H.contB ω).abs

theorem Ic_le (ω : Ω) (t : ℝ≥0) : |Ic c t ω| ≤ Jp B c t ω := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := (c · ω)) (μ := volume) t.coe_nonneg
  have h2 := abs_nonneg (B t ω)
  unfold Ic Jp; linarith

theorem continuous_state {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (ω : Ω) : Continuous (state γ r B u₀ v₀ c z z' · ω) := by
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have h {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) : Continuous fun t : ℝ≥0 => lq (uu γ r B u₀ c ω) t a b :=
    (continuous_iff_continuousAt.2 fun s => (lq_deriv (H.contU ω) ha hb s).continuousAt).comp NNReal.continuous_coe
  exact ((h hz h0).prodMk ((h hz' h0).prodMk (h hz hz'))).prodMk (((h hz hz).prodMk (h hz' hz')).prodMk
    (((H.contα ω).comp NNReal.continuous_coe).prodMk (((H.contβ ω).comp NNReal.continuous_coe).prodMk NNReal.continuous_coe)))

theorem norm_state_le {z z' : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) (ω : Ω) {t L : ℝ≥0} (ht : t ≤ L) {N : ℝ}
    (hN : Jp B c t ω ≤ N) :
    (state γ r B u₀ v₀ c z z' t ω, B t ω) ∈ cpt' (Cb ρ * L + L + 10 + (|r| / 2 + 1) * N) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hz
  have hu := H.contU ω
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..t, |c s ω| := intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => abs_nonneg _
  have hI := (H.Ic_le ω t).trans hN
  have hBN : |B t ω| ≤ N := by unfold Jp at hN; linarith
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hBN
  have htL : (t : ℝ) ≤ L := by exact_mod_cast ht
  have hL0 := L.coe_nonneg
  have hC := Cb_nonneg ρ
  have hCL : 0 ≤ Cb ρ * L := by positivity
  have hr := abs_nonneg r
  have hrN : 0 ≤ |r| / 2 * N := by positivity
  have hl {a b : ℂ} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) : ‖lq (uu γ r B u₀ c ω) t a b‖ ≤ Cb ρ * L + L + 10 + (|r| / 2 + 1) * N := by
    have h1 := norm_lq_le hu hρ ha hb t
    rw [abs_of_nonneg t.coe_nonneg] at h1
    have h2 : Cb ρ * t ≤ Cb ρ * L := by gcongr
    unfold Cb at *
    linarith
  have hα : |alp r u₀ c t ω| ≤ Cb ρ * L + L + 10 + (|r| / 2 + 1) * N := by
    have h1 : |r / 2 * Ic c t ω| ≤ |r| / 2 * N := by rw [abs_mul, abs_div, abs_two]; gcongr
    have h2 := abs_sub (u₀ ω) (r / 2 * Ic c t ω)
    have h3 := H.bu ω
    rw [alp, max_eq_left t.coe_nonneg]; linarith
  have hβ : |bet v₀ c t ω| ≤ Cb ρ * L + L + 10 + (|r| / 2 + 1) * N := by
    have h2 := abs_sub (v₀ ω) (Ic c t ω)
    have h3 := H.bv ω
    rw [bet, max_eq_left t.coe_nonneg]; linarith
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa
  have hzD := mem_D.2 (hz.trans_lt hρ)
  have hzD' := mem_D.2 (hz'.trans_lt hρ)
  refine ⟨mem_closedBall_zero_iff.2 ?_, re_lq_nonpos hu hzD t.coe_nonneg, re_lq_nonpos hu hzD' t.coe_nonneg⟩
  simp only [state, Prod.norm_def, Real.norm_eq_abs]
  refine max_le (max_le (max_le (hl hz h0) (max_le (hl hz' h0) (hl hz hz'))) (max_le (max_le (hl hz hz) (hl hz' hz'))
    (max_le hα (max_le hβ ?_)))) ?_
  · rw [abs_of_nonneg t.coe_nonneg]; linarith
  · linarith

theorem norm_vel_le {z z' : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) (ω : Ω) (s : ℝ) :
    ‖vel γ r B u₀ c z z' s ω‖ ≤ (Cb ρ + 1) + (|r| / 2 + 1) * |c s ω| := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hz
  have hu := H.contU ω
  have hC := Cb_nonneg ρ
  have hc := abs_nonneg (c s ω)
  have hrc : 0 ≤ |r| / 2 * |c s ω| := by positivity
  have hx := (norm_xr_le hu (mem_D.2 (hz.trans_lt hρ)) s).trans hz
  have hy := (norm_xr_le hu (mem_D.2 (hz'.trans_lt hρ)) s).trans hz'
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa
  have hE {a b : ℂ} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) : ‖-EE a b‖ ≤ (Cb ρ + 1) + (|r| / 2 + 1) * |c s ω| := by
    rw [norm_neg]; have h1 := norm_EE_le hρ ha hb; unfold Cb at *; linarith
  simp only [vel, Prod.norm_def]
  refine max_le (max_le (hE hx h0) (max_le (hE hy h0) (hE hx hy))) (max_le (max_le (hE hx hx) (hE hy hy)) (max_le ?_ (max_le ?_ ?_)))
  · rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_two]; linarith
  · rw [Real.norm_eq_abs, abs_neg]; linarith
  · rw [norm_one]; linarith

theorem martingale_state {z z' : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) {Φ : St × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 3 Φ (reg z z'))
    (hgen : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, 0 < s → itoGen Φ (state γ r B u₀ v₀ c z z' s.toNNReal ω, B s.toNNReal ω) (vel γ r B u₀ c z z' s ω) = 0)
    {L : ℝ≥0} {K : ℝ} (hK : ∀ ω, ∀ t ≤ L, |Φ (state γ r B u₀ v₀ c z z' t ω, B t ω)| ≤ K) :
    Martingale (fun t ω => Φ (state γ r B u₀ v₀ c z z' (min t L) ω, B (min t L) ω)) 𝓕 P := by
  have hP := H.bm.isProbabilityMeasure'
  have hzD := mem_D.2 (hz.trans_lt hρ)
  have hzD' := mem_D.2 (hz'.trans_lt hρ)
  let Λ := state γ r B u₀ v₀ c z z'
  have hΛc := H.continuous_state hzD hzD'
  have hΛm := H.adapted_state hzD hzD'
  have hJm (t : ℝ≥0) : Measurable[𝓕 t] (Jp B c t) := (H.mI t).add (continuous_abs.measurable.comp (H.bm.2.1 t))
  have hJ0 (ω : Ω) : Jp B c 0 ω = 0 := by simp [Jp, H.zeroB ω]
  let σ (n : ℕ) (ω : Ω) : ℝ≥0 := ex (Jp B c) L n ω
  have hσ (n : ℕ) : IsStoppingTime 𝓕 fun ω => (σ n ω : WithTop ℝ≥0) := ex_stop hJm H.contJ n
  have hσL (n : ℕ) (ω : Ω) : σ n ω ≤ L := ex_le n ω
  have hreg (t : ℝ≥0) (ω : Ω) : (Λ t ω, B t ω) ∈ reg z z' := cpt'_subset hzD hzD' _ (H.norm_state_le hρ hz hz' ω le_rfl le_rfl)
  have hΦc (ω : Ω) : Continuous fun t : ℝ≥0 => Φ (Λ t ω, B t ω) :=
    hΦ.continuousOn.comp_continuous ((hΛc ω).prodMk (H.contB ω)) fun t => hreg t ω
  have hΦm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω => Φ (Λ t ω, B t ω) := by
    have h1 : Measurable (reg z z' |>.indicator Φ) := by
      classical
      have := hΦ.continuousOn.measurable_piecewise (g := 0) continuousOn_const (isOpen_reg z z').measurableSet
      rwa [Set.piecewise_eq_indicator] at this
    have h2 : (fun ω => Φ (Λ t ω, B t ω)) = (reg z z').indicator Φ ∘ fun ω => (Λ t ω, B t ω) := by
      funext ω; simp only [Function.comp, indicator_of_mem (hreg t ω)]
    rw [h2]
    exact (h1.comp ((hΛm t).prodMk (H.bm.2.1 t))).stronglyMeasurable
  have hstop {β : Type} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] {X : ℝ≥0 → Ω → β}
      (hX : ∀ t, StronglyMeasurable[𝓕 t] (X t)) (hc : ∀ ω, Continuous (X · ω)) {τ : Ω → ℝ≥0}
      (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω => X (min t (τ ω)) ω := by
    have h1 := (StronglyAdapted.stoppedProcess (f := 𝓕) (u := X) hX hc hτ) t
    have h2 : stoppedProcess X (fun ω => (τ ω : WithTop ℝ≥0)) t = fun ω => X (min t (τ ω)) ω := by
      funext ω; simp only [stoppedProcess, ← WithTop.coe_min]; rfl
    rwa [h2] at h1
  -- the localized martingales
  have hloc (n : ℕ) : Martingale (fun t ω => Φ (Λ (min t (σ n ω)) ω, B (min t (σ n ω)) ω)) 𝓕 P := by
    have hle (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ n ω) : Jp B c t ω ≤ n + 1 := le_of_le_ex H.contJ hJ0 ht
    have hint (ω : Ω) : ∫ s in (0 : ℝ)..(σ n ω), ‖vel γ r B u₀ c z z' s ω‖ ≤ (Cb ρ + 1) * L + (|r| / 2 + 1) * (n + 1) := by
      have hi := (H.intc ω 0 (σ n ω)).abs
      have h1 := intervalIntegral.integral_mono_on (σ n ω).coe_nonneg (H.state_eq hzD hzD' ω (σ n ω)).1.norm
        ((intervalIntegrable_const (c := Cb ρ + 1)).add (hi.const_mul (|r| / 2 + 1))) fun s _ => H.norm_vel_le hρ hz hz' ω s
      refine h1.trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h2 : ((σ n ω : ℝ≥0) : ℝ) ≤ L := by exact_mod_cast hσL n ω
      have h3 : ∫ s in (0 : ℝ)..(σ n ω), |c s ω| ≤ n + 1 := by
        have := hle ω _ le_rfl
        have h4 := abs_nonneg (B (σ n ω) ω)
        unfold Jp at this; linarith
      have hC := Cb_nonneg ρ
      have hr := abs_nonneg r
      have h5 : (σ n ω : ℝ) * (Cb ρ + 1) ≤ (Cb ρ + 1) * L := by rw [mul_comm]; gcongr
      have h6 : (|r| / 2 + 1) * ∫ s in (0 : ℝ)..(σ n ω), |c s ω| ≤ (|r| / 2 + 1) * (n + 1) := by gcongr
      linarith
    have hM := martingale_itoLocalized H.bm H.contB (isOpen_reg z z') hΦ (isCompact_cpt' (Cb ρ * L + L + 10 + (|r| / 2 + 1) * (n + 1)))
      (cpt'_subset hzD hzD' _) (hσ n) (Λ := Λ) (lam := vel γ r B u₀ c z z')
      (fun t => (hstop (fun t => (hΛm t).stronglyMeasurable) hΛc (hσ n) t).measurable)
      (fun ω => (H.state_eq hzD hzD' ω _).1) (fun ω t _ => (H.state_eq hzD hzD' ω t).2) hint
      fun ω t ht => H.norm_state_le hρ hz hz' ω (ht.trans (hσL n ω)) (hle ω t ht)
    refine martingale_congr (hstop hΦm hΦc (hσ n)) hM fun t => ?_
    filter_upwards [hgen] with ω hω
    rw [intervalIntegral.integral_zero_ae, sub_zero]
    filter_upwards [hω] with s h1 h2
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at h2
    exact h1 h2.1
  refine martingale_lim (K := K) (fun t => ?_) hloc (fun n t => Eventually.of_forall fun ω => hK ω _ ((min_le_right _ _).trans (hσL n ω)))
    fun t => Eventually.of_forall fun ω => ?_
  · exact (hΦm (min t L)).mono (𝓕.mono (min_le_left _ _))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ex_eventually (L := L) H.contJ ω] with n hn
    simp only [σ, hn]
    rfl

end Drive

end MoT.S07H
