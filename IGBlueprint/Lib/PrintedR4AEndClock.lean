import InteractingSLE.Spec.Sec6.Prop65DDSProd
import InteractingSLE.Stochastic.BrownianSupport
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# A process with exponential martingales is a Brownian motion in its clock

`M` and `s` are processes, `s` a strictly increasing clock, and `exp (a M - a² s / 2)` is a
martingale up to each of the times `σ n`. Then, on the whole of `⋃ n, [0, σ n]`,

* if the clock stays bounded, `M` is uniformly continuous as a function of the clock
  (`ae_modulus`);
* if the clock is unbounded, then for infinitely many integers `k` the process `M` stays close to
  a straight line while the clock runs from `k` to `k + 1`, the slope being chosen at the start of
  that interval (`ae_tube`).

No limit of `M` at the end of the lifetime is used, only the Brownian motions obtained from the
times `σ n`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open InteractingSLE.Sec6.Prop65

namespace IGBlueprint.PrintedIV.EndClock

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {σ : ℕ → Ω → ℝ≥0} {M s : ℝ≥0 → Ω → ℝ}

/-- The data: the times, the process and its clock, and the exponential martingales. -/
structure Data (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (σ : ℕ → Ω → ℝ≥0) (M s : ℝ≥0 → Ω → ℝ) :
    Prop where
  stop : ∀ n, IsStoppingTime 𝓕 fun ω => (σ n ω : WithTop ℝ≥0)
  mono : ∀ ω, Monotone fun n => σ n ω
  adM : ∀ n t, Measurable[𝓕 t] fun ω => M (min t (σ n ω)) ω
  ads : ∀ n t, Measurable[𝓕 t] fun ω => s (min t (σ n ω)) ω
  le : ∀ n ω, σ n ω ≤ n
  cM : ∀ n ω, ContinuousOn (M · ω) (Iic (σ n ω))
  cs : ∀ n ω, ContinuousOn (s · ω) (Iic (σ n ω))
  s0 : ∀ ω, s 0 ω = 0
  M0 : ∀ ω, M 0 ω = 0
  strict : ∀ n ω, StrictMonoOn (s · ω) (Iic (σ n ω))
  mart : ∀ n (a : ℝ), Martingale (fun t ω =>
    Real.exp (a * M (min t (σ n ω)) ω - a ^ 2 * s (min t (σ n ω)) ω / 2)) 𝓕 P

namespace Data

variable (h : Data 𝓕 P σ M s)
include h

theorem contM (n : ℕ) (ω : Ω) : Continuous fun t => M (min t (σ n ω)) ω :=
  (h.cM n ω).comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right t (σ n ω))

theorem conts (n : ℕ) (ω : Ω) : Continuous fun t => s (min t (σ n ω)) ω :=
  (h.cs n ω).comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right t (σ n ω))

theorem smono (n : ℕ) (ω : Ω) : Monotone fun t => s (min t (σ n ω)) ω := fun _ _ hab =>
  (h.strict n ω).monotoneOn (mem_Iic.2 (min_le_right _ (σ n ω))) (mem_Iic.2 (min_le_right _ (σ n ω)))
    (min_le_min_right _ hab)

theorem s_nonneg {n : ℕ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ σ n ω) : 0 ≤ s t ω := by
  have := (h.strict n ω).monotoneOn (mem_Iic.2 (zero_le' : (0 : ℝ≥0) ≤ σ n ω)) ht zero_le'
  simpa [h.s0] using this

/-! ### The clock -/

/-- The first time at which the clock reads `u`, or `σ n`. -/
def tau (_ : Data 𝓕 P σ M s) (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf {t | (u : ℝ) ≤ s (min t (σ n ω)) ω ∨ σ n ω ≤ t}

/-- The last value of the clock. -/
def S (_ : Data 𝓕 P σ M s) (n : ℕ) (ω : Ω) : ℝ := s (σ n ω) ω

theorem S_nonneg (n : ℕ) (ω : Ω) : 0 ≤ h.S n ω := h.s_nonneg le_rfl

theorem tau_mem (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    (u : ℝ) ≤ s (min (h.tau n u ω) (σ n ω)) ω ∨ σ n ω ≤ h.tau n u ω := by
  have hc : IsClosed {t | (u : ℝ) ≤ s (min t (σ n ω)) ω ∨ σ n ω ≤ t} :=
    (isClosed_le continuous_const (h.conts n ω)).union isClosed_Ici
  exact hc.csInf_mem ⟨σ n ω, Or.inr le_rfl⟩ (OrderBot.bddBelow _)

theorem tau_le_iff (n : ℕ) (u : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    h.tau n u ω ≤ t ↔ (u : ℝ) ≤ s (min t (σ n ω)) ω ∨ σ n ω ≤ t := by
  refine ⟨fun hle => ?_, fun ht => csInf_le (OrderBot.bddBelow _) ht⟩
  rcases h.tau_mem n u ω with h1 | h1
  · exact Or.inl (h1.trans (h.smono n ω hle))
  · exact Or.inr (h1.trans hle)

theorem tau_le (n : ℕ) (u : ℝ≥0) (ω : Ω) : h.tau n u ω ≤ σ n ω :=
  (h.tau_le_iff n u ω _).2 (Or.inr le_rfl)

/-- At `tau` the clock reads `min u (S n)`. -/
theorem s_tau (n : ℕ) (u : ℝ≥0) (ω : Ω) : s (h.tau n u ω) ω = min (u : ℝ) (h.S n ω) := by
  have hτ := h.tau_le n u ω
  rcases le_total (u : ℝ) (h.S n ω) with hu | hu
  · rw [min_eq_left hu]
    have hge : (u : ℝ) ≤ s (h.tau n u ω) ω := by
      rcases h.tau_mem n u ω with h1 | h1
      · rwa [min_eq_left hτ] at h1
      · rw [le_antisymm hτ h1]; exact hu
    refine le_antisymm ?_ hge
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ Icc 0 (σ n ω), s t ω = (u : ℝ) := by
      have := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ σ n ω)
        ((h.cs n ω).mono Icc_subset_Iic_self)
      exact this ⟨by simp [h.s0], hu⟩
    have hle : h.tau n u ω ≤ t :=
      (h.tau_le_iff n u ω t).2 (Or.inl (by rw [min_eq_left ht.2, hst]))
    exact hst ▸ (h.strict n ω).monotoneOn hτ ht.2 hle
  · rw [min_eq_right hu]
    rcases h.tau_mem n u ω with h1 | h1
    · rw [min_eq_left hτ] at h1
      exact le_antisymm ((h.strict n ω).monotoneOn hτ self_mem_Iic hτ) (hu.trans h1)
    · rw [le_antisymm hτ h1]; rfl

/-- The clock is inverted by `tau`. -/
theorem tau_s {n : ℕ} {ω : Ω} {t u : ℝ≥0} (ht : t ≤ σ n ω) (hu : (u : ℝ) = s t ω) :
    h.tau n u ω = t := by
  have huS : (u : ℝ) ≤ h.S n ω := hu ▸ (h.strict n ω).monotoneOn ht self_mem_Iic ht
  have := h.s_tau n u ω
  rw [min_eq_left huS, hu] at this
  exact (h.strict n ω).injOn (h.tau_le n u ω) ht this

theorem tau_mono (n : ℕ) (ω : Ω) : Monotone fun u => h.tau n u ω := by
  intro u v huv
  refine (h.tau_le_iff n u ω _).2 ?_
  rcases h.tau_mem n v ω with h1 | h1
  · exact Or.inl ((NNReal.coe_le_coe.2 huv).trans h1)
  · exact Or.inr h1

theorem continuous_tau (n : ℕ) (ω : Ω) : Continuous fun u => h.tau n u ω := by
  have hc : Continuous fun t : Iic (σ n ω) => s (t : ℝ≥0) ω :=
    continuousOn_iff_continuous_restrict.1 (h.cs n ω)
  have : CompactSpace (Iic (σ n ω)) :=
    isCompact_iff_compactSpace.1 (by
      have : Iic (σ n ω) = Icc 0 (σ n ω) := by ext; simp
      rw [this]; exact isCompact_Icc)
  have he : IsEmbedding fun t : Iic (σ n ω) => s (t : ℝ≥0) ω :=
    (hc.isClosedEmbedding fun a b hab =>
      Subtype.ext ((h.strict n ω).injOn a.2 b.2 hab)).isEmbedding
  have h2 : Continuous fun u : ℝ≥0 => (⟨h.tau n u ω, h.tau_le n u ω⟩ : Iic (σ n ω)) := by
    rw [he.continuous_iff]
    have e : (fun t : Iic (σ n ω) => s (t : ℝ≥0) ω) ∘
        (fun u : ℝ≥0 => (⟨h.tau n u ω, h.tau_le n u ω⟩ : Iic (σ n ω)))
        = fun u : ℝ≥0 => min (u : ℝ) (h.S n ω) := funext fun u => h.s_tau n u ω
    rw [e]
    exact NNReal.continuous_coe.min continuous_const
  exact continuous_subtype_val.comp h2

theorem isStoppingTime_tau (n : ℕ) (u : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (h.tau n u ω : WithTop ℝ≥0) := by
  intro t
  have e : {ω | (h.tau n u ω : WithTop ℝ≥0) ≤ t}
      = {ω | (u : ℝ) ≤ s (min t (σ n ω)) ω} ∪ {ω | σ n ω ≤ t} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, WithTop.coe_le_coe]
    exact h.tau_le_iff n u ω t
  rw [e]
  refine (measurableSet_le measurable_const (h.ads n t)).union ?_
  have := h.stop n t
  simpa only [WithTop.coe_le_coe] using this

/-- The σ-algebra at the time the clock reads `u`. -/
def clockF (n : ℕ) : Filtration ℝ≥0 mΩ where
  seq u := (h.isStoppingTime_tau n u).measurableSpace
  mono' _ _ huv := IsStoppingTime.measurableSpace_mono _ _ fun ω =>
    WithTop.coe_le_coe.2 (h.tau_mono n ω huv)
  le' u := IsStoppingTime.measurableSpace_le _

/-- `M` at clock time `u`. -/
def N (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ := M (h.tau n u ω) ω

/-- The part of `[0, u]` which the clock has run through. -/
def ell (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ≥0 := (s (h.tau n u ω) ω).toNNReal

theorem coe_ell (n : ℕ) (u : ℝ≥0) (ω : Ω) : (h.ell n u ω : ℝ) = min (u : ℝ) (h.S n ω) := by
  rw [ell, h.s_tau, Real.coe_toNNReal _ (le_min u.coe_nonneg (h.S_nonneg n ω))]

theorem measurable_stopped {X : ℝ≥0 → Ω → ℝ} {n : ℕ}
    (had : ∀ t, Measurable[𝓕 t] fun ω => X (min t (σ n ω)) ω)
    (hc : ∀ ω, Continuous fun t => X (min t (σ n ω)) ω) (u : ℝ≥0) :
    Measurable[(h.isStoppingTime_tau n u).measurableSpace] fun ω => X (h.tau n u ω) ω := by
  have hprog : IsStronglyProgressive 𝓕 fun t ω => X (min t (σ n ω)) ω :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (had t).stronglyMeasurable) hc
  have := measurable_stoppedValue hprog (h.isStoppingTime_tau n u)
  have e : stoppedValue (fun t ω => X (min t (σ n ω)) ω)
      (fun ω => (h.tau n u ω : WithTop ℝ≥0)) = fun ω => X (h.tau n u ω) ω := by
    funext ω
    change X (min (h.tau n u ω) (σ n ω)) ω = _
    rw [min_eq_left (h.tau_le n u ω)]
  rwa [e] at this

/-- The exponential martingale at the times `tau`. -/
theorem lintegral_exp [IsProbabilityMeasure P] (n : ℕ) (a : ℝ) {u v : ℝ≥0} (huv : u ≤ v)
    (W : Ω → ℝ≥0∞) (hW : Measurable[(h.isStoppingTime_tau n u).measurableSpace] W) :
    ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (a * h.N n v ω - a ^ 2 * (h.ell n v ω : ℝ) / 2)) ∂P =
      ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (a * h.N n u ω - a ^ 2 * (h.ell n u ω : ℝ) / 2)) ∂P := by
  set Z : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (a * M (min t (σ n ω)) ω - a ^ 2 * s (min t (σ n ω)) ω / 2) with hZ
  have hM : Martingale Z 𝓕 P := h.mart n a
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    Real.continuous_exp.comp (((h.contM n ω).const_mul a).sub
      (((h.conts n ω).const_mul (a ^ 2)).div_const 2))
  set ρ : ℝ≥0 → Ω → WithTop ℝ≥0 := fun w ω => (h.tau n w ω : WithTop ℝ≥0) with hρ
  have hsv : ∀ w, stoppedValue Z (ρ w) = fun ω =>
      Real.exp (a * h.N n w ω - a ^ 2 * (h.ell n w ω : ℝ) / 2) := by
    intro w
    funext ω
    change Z (h.tau n w ω) ω = _
    simp only [hZ, N, min_eq_left (h.tau_le n w ω), h.coe_ell, h.s_tau]
  have hle : ρ u ≤ ρ v := fun ω => WithTop.coe_le_coe.2 (h.tau_mono n ω huv)
  have hbd : ∀ ω, ρ v ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun ω =>
    WithTop.coe_le_coe.2 ((h.tau_le n v ω).trans (h.le n ω))
  have hce := InteractingSLE.Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hM
    (fun ω t => (hZc ω).continuousWithinAt) (h.isStoppingTime_tau n u)
    (h.isStoppingTime_tau n v) hle hbd
  have hint : ∀ w, Integrable (stoppedValue Z (ρ w)) P := by
    intro w
    have hbdw : ∀ ω, ρ w ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun ω =>
      WithTop.coe_le_coe.2 ((h.tau_le n w ω).trans (h.le n ω))
    have := InteractingSLE.Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hM
      (fun ω t => (hZc ω).continuousWithinAt) (h.isStoppingTime_tau n w)
      (isStoppingTime_const 𝓕 (n : ℝ≥0)) hbdw (fun _ => le_rfl)
    exact integrable_condExp.congr this.symm
  have hm := (h.isStoppingTime_tau n u).measurableSpace_le
  have key : (P.withDensity fun ω => ENNReal.ofReal (stoppedValue Z (ρ v) ω)).trim hm
      = (P.withDensity fun ω => ENNReal.ofReal (stoppedValue Z (ρ u) ω)).trim hm := by
    refine @Measure.ext Ω (h.isStoppingTime_tau n u).measurableSpace _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
      withDensity_apply _ (hm _ hA), withDensity_apply _ (hm _ hA)]
    have hpos : ∀ w, 0 ≤ᵐ[P.restrict A] stoppedValue Z (ρ w) := fun w =>
      ae_of_all _ fun ω => by rw [hsv w]; exact (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hint v).integrableOn (hpos v),
      ← ofReal_integral_eq_lintegral_ofReal (hint u).integrableOn (hpos u)]
    congr 1
    rw [← setIntegral_condExp hm (hint v) hA]
    exact setIntegral_congr_ae (hm _ hA) (by filter_upwards [hce] with ω hω _ using hω.symm)
  have hgen : ∀ w, ∫⁻ ω, W ω * ENNReal.ofReal (stoppedValue Z (ρ w) ω) ∂P
      = ∫⁻ ω, W ω ∂((P.withDensity fun ω => ENNReal.ofReal (stoppedValue Z (ρ w) ω)).trim hm) := by
    intro w
    rw [lintegral_trim hm hW, lintegral_withDensity_eq_lintegral_mul₀
      (hint w).aemeasurable.ennreal_ofReal (hW.mono hm le_rfl).aemeasurable]
    exact lintegral_congr fun ω => mul_comm _ _
  have e := (hgen v).trans ((congrArg (fun μ => ∫⁻ ω, W ω ∂μ) key).trans (hgen u).symm)
  simpa only [hsv] using e

theorem isTC [IsProbabilityMeasure P] (n : ℕ) : IsTCExpMartingale P (h.clockF n) (h.N n) (h.ell n)
    where
  measurable_N u := h.measurable_stopped (h.adM n) (h.contM n) u
  measurable_ℓ u := (h.measurable_stopped (h.ads n) (h.conts n) u).real_toNNReal
  le u ω := by
    rw [← NNReal.coe_le_coe, h.coe_ell]; exact min_le_left _ _
  min_eq v u ω hvu := by
    rw [← NNReal.coe_inj, NNReal.coe_min, h.coe_ell, h.coe_ell, ← min_assoc,
      min_eq_left (NNReal.coe_le_coe.2 hvu)]
  cont ω := by
    have e : (fun u => h.N n u ω)
        = (fun t => M (min t (σ n ω)) ω) ∘ fun u => h.tau n u ω := by
      funext u
      simp only [N, Function.comp, min_eq_left (h.tau_le n u ω)]
    rw [e]
    exact (h.contM n ω).comp (h.continuous_tau n ω)
  zero ω := by
    have h0 : h.tau n 0 ω = 0 := by
      refine le_antisymm ((h.tau_le_iff n 0 ω 0).2 (Or.inl ?_)) zero_le
      simp [h.s0]
    simp [N, h0, h.M0]
  exp a u v huv W hW := h.lintegral_exp n a huv W hW

end Data

end IGBlueprint.PrintedIV.EndClock
