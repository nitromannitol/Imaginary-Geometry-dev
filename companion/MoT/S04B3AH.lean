import MoT.S04B3AF
import MoT.S04B3AG
import MoT.Pf.S02_B6b

/-!
# 4.B3a, part H: the index of the zero set is `1/2 - a`

* `clock_id`: `1 = 2^{-β} + J β` for the index `β` of a local time, from `E ℓ_t = c t^β` and `ℓ_1 = ℓ_{1/2} + (ℓ_1 - ℓ_D) 1_{D ≤ 1}`;
* `uniq`: the equation `1 = 2^{-γ} + J γ` has at most one solution, as both terms decrease in `γ`;
* `index`: with `bessel_id`, `β = 1/2 - a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel
open scoped NNReal ENNReal

namespace MoT.S04B3A

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a β : ℝ} {B X : ℝ≥0 → Ω → ℝ}
  {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The mean of the clock. -/
def mL (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, (ℓ t ω : ℝ≥0∞) ∂P

omit [IsProbabilityMeasure P] in
theorem gap_pw {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (h : Lev.GapClock β F l) : PW β F l := fun t =>
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ t)

theorem mL_scale (h : Bes 𝓕 a B X P) (h0 : 0 < β) (h1 : β < 1) (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P) (t : ℝ≥0) :
    mL P ℓ t = ENNReal.ofReal ((t : ℝ) ^ β) * mL P ℓ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : mL P ℓ 0 = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hℓ.clock] with ω hc
      have : ℓ 0 ω = 0 := hc.zero
      simp [this]
    rw [this, NNReal.coe_zero, Real.zero_rpow h0.ne', ENNReal.ofReal_zero, zero_mul]
  have ht1 : 0 < t := pos_iff_ne_zero.2 ht
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht1
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have m : Measurable fun f : C(ℝ≥0, ℝ) => G2 β (f, 1) := (measurable_G2 β).comp measurable_prodMk_right
  have e := ((h.scale ht).comp m).lintegral_eq
  have e1 : ∫⁻ ω, G2 β (Lev.toC fun u => (√(t : ℝ))⁻¹ * X (t * u) ω, 1) ∂P = ((t ^ (-β) : ℝ≥0) : ℝ≥0∞) * mL P ℓ t := by
    rw [mL, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [h.aeC, hℓ.gaps h1, hℓ.clock] with ω a1 a2 a3
    have hc : Continuous fun u => (√(t : ℝ))⁻¹ * X (t * u) ω := continuous_const.mul (a1.comp (continuous_const.mul continuous_id))
    have hZ : Z (Lev.toC fun u => (√(t : ℝ))⁻¹ * X (t * u) ω) = {s | t * s ∈ {t | X t ω = 0}} := by
      rw [Z_toC hc]; ext s
      simp only [mem_ofPred_eq, mul_eq_zero, inv_eq_zero, hs.ne', false_or]
    have hp := pw_scale (gap_pw a2) ht1
    rw [← hZ] at hp
    have hl : Continuous fun s => t ^ (-β) * Lev.path ℓ ω (t * s) := continuous_const.mul (a3.cont.comp (continuous_const.mul continuous_id))
    rw [G2_eq hp hl 1, mul_one, ENNReal.coe_mul]; rfl
  have e2 : ∫⁻ ω, G2 β (Lev.toC (X · ω), 1) ∂P = mL P ℓ 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.aeC, hℓ.gaps h1, hℓ.clock] with ω a1 a2 a3
    have hp := gap_pw a2
    rw [← Z_toC a1] at hp
    exact G2_eq hp a3.cont 1
  have e3 : ((t ^ (-β) : ℝ≥0) : ℝ≥0∞) * mL P ℓ t = mL P ℓ 1 := e1.symm.trans (e.trans e2)
  have e4 : ENNReal.ofReal ((t : ℝ) ^ β) = ((t ^ β : ℝ≥0) : ℝ≥0∞) := by rw [← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]
  rw [← e3, ← mul_assoc, e4, ← ENNReal.coe_mul, ← NNReal.rpow_add ht, add_neg_cancel, NNReal.rpow_zero, ENNReal.coe_one, one_mul]

theorem mL_ne_top (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P) : mL P ℓ 1 ≠ ⊤ := by
  have m1 : Measurable (ℓ 1) := (hℓ.adapted 1).mono (𝓕.le 1) le_rfl
  have e : mL P ℓ 1 = ∫⁻ v in Ioi (0 : ℝ), P {ω | v < (ℓ 1 ω : ℝ)} := by
    rw [← lintegral_eq_lintegral_meas_lt P (.of_forall fun ω => (ℓ 1 ω).coe_nonneg) m1.coe_nnreal_real.aemeasurable]
    exact lintegral_congr fun ω => (ENNReal.ofReal_coe_nnreal).symm
  have hb : ∀ v ∈ Ioi (0 : ℝ), P {ω | v < (ℓ 1 ω : ℝ)} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-1 * v)) := by
    intro v hv
    lift v to ℝ≥0 using (le_of_lt hv)
    have h1 := hℓ.sub.laplace v 1 zero_le_one
    rw [Real.one_rpow, mul_one, one_mul] at h1
    have hi : Integrable (fun ω => Real.exp (-1 * (Lev.invR (Lev.path ℓ ω) v : ℝ))) P := by
      by_contra hn
      rw [integral_undef hn] at h1
      exact (Real.exp_pos _).ne h1
    have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => (Real.exp_pos _).le) hi (Real.exp (-1))
    rw [h1] at h2
    have h3 : P.real {ω | v < (ℓ 1 ω : ℝ)} ≤ P.real {ω | Real.exp (-1) ≤ Real.exp (-1 * (Lev.invR (Lev.path ℓ ω) v : ℝ))} := by
      refine measureReal_mono fun ω (hω : (v : ℝ) < ℓ 1 ω) => Real.exp_le_exp.2 ?_
      have h4 : Lev.invR (Lev.path ℓ ω) v ≤ 1 := csInf_le (OrderBot.bddBelow _) (NNReal.coe_lt_coe.1 hω)
      have h5 : (Lev.invR (Lev.path ℓ ω) v : ℝ) ≤ 1 := by exact_mod_cast h4
      linarith
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have h7 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-1)).le).trans h2) (Real.exp_pos 1).le
    rw [← mul_assoc, h6, one_mul] at h7
    rwa [neg_one_mul]
  rw [e]
  refine ((setLIntegral_mono' measurableSet_Ioi hb).trans_lt ?_).ne
  exact ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul (Real.exp 1)).lintegral_lt_top

theorem mL_ne_zero (h : Bes 𝓕 a B X P) (h0 : 0 < β) (h1 : β < 1) (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P) :
    mL P ℓ 1 ≠ 0 := by
  intro e
  have hz : ∀ᵐ ω ∂P, ∀ n : ℕ, ℓ (n : ℝ≥0) ω = 0 := by
    refine ae_all_iff.2 fun n => ?_
    have e1 := mL_scale h h0 h1 hℓ (n : ℝ≥0)
    rw [e, mul_zero] at e1
    have m : Measurable fun ω => (ℓ (n : ℝ≥0) ω : ℝ≥0∞) := ((hℓ.adapted _).mono (𝓕.le _) le_rfl).coe_nnreal_ennreal
    filter_upwards [(lintegral_eq_zero_iff m).1 e1] with ω hω
    exact ENNReal.coe_eq_zero.1 hω
  obtain ⟨ω, a1, a2⟩ := (hz.and hℓ.clock).exists
  have t1 : Tendsto (fun n : ℕ => Lev.path ℓ ω (n : ℝ≥0)) atTop atTop := a2.top.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (t1.eventually_ge_atTop 1).exists
  have : (1 : ℝ≥0) ≤ ℓ (n : ℝ≥0) ω := hn
  rw [a1 n] at this
  exact absurd this (by norm_num)

/-- **The exponent of the clock.** -/
theorem clock_id (h : Bes 𝓕 a B X P) (h0 : 0 < β) (h1 : β < 1) (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P)
    {D : Ω → ℝ≥0} (hD : IsD 𝓕 X P D) : 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ β) + J P D β := by
  classical
  refine cancel (C := mL P ℓ 1) (mL_ne_zero h h0 h1 hℓ) (mL_ne_top hℓ) (mL_scale h h0 h1 hℓ) ?_
  have mD : Measurable D := QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hD.stop
  have ms : MeasurableSet {ω | D ω ≤ 1} := measurableSet_le mD measurable_const
  have mh : Measurable fun ω => (ℓ hf ω : ℝ≥0∞) := ((hℓ.adapted _).mono (𝓕.le _) le_rfl).coe_nnreal_ennreal
  have e1 := split h hD (measurable_G2 β)
  have e2 : ∀ t, ∫⁻ ω', G2 β (Lev.toC (X · ω'), t) ∂P = mL P ℓ t := fun t => by
    refine lintegral_congr_ae ?_
    filter_upwards [h.aeC, hℓ.gaps h1, hℓ.clock] with ω a1 a2 a3
    have hp := gap_pw a2
    rw [← Z_toC a1] at hp
    exact G2_eq hp a3.cont t
  simp only [e2] at e1
  rw [← e1, ← lintegral_indicator ms, mL, mL, ← lintegral_add_left mh]
  refine lintegral_congr_ae ?_
  filter_upwards [h.aeC, hℓ.clock, Pf.S02_B6b.localTime_shift h0 h1 hℓ, hD.zero, hD.ge, hD.le] with ω a1 a2 a3 a4 a5 a6
  by_cases hω : D ω ≤ 1
  · rw [indicator_of_mem (show ω ∈ {ω | D ω ≤ 1} from hω)]
    have hf1 : ℓ hf ω = ℓ (D ω) ω := flat a2 a5 fun u hu hz => (a6 u hu.1.le hz).not_gt hu.2
    have hc : Continuous fun t => X (D ω + t) ω := a1.comp (continuous_const.add continuous_id)
    have hp := gap_pw (a3 (D ω) a4)
    have hZ : Z (Lev.toC fun t => X (D ω + t) ω) = Lev.shiftSet {t | X t ω = 0} (D ω) := Z_toC hc
    rw [← hZ] at hp
    have hl : Continuous fun t => ℓ (D ω + t) ω - ℓ (D ω) ω := (a2.cont.comp (continuous_const.add continuous_id)).sub continuous_const
    rw [G2_eq hp hl, add_tsub_cancel_of_le hω, hf1, ← ENNReal.coe_add, add_tsub_cancel_of_le (show ℓ (D ω) ω ≤ ℓ 1 ω from a2.mono hω)]
  · rw [indicator_of_notMem (show ω ∉ {ω | D ω ≤ 1} from hω), add_zero]
    have hf1 : ℓ hf ω = ℓ 1 ω := flat a2 hf_le fun u hu hz => hω ((a6 u hu.1.le hz).trans hu.2.le)
    rw [hf1]

omit [IsProbabilityMeasure P] in
/-- Both terms decrease in the exponent. -/
theorem uniq_aux {D : Ω → ℝ≥0} {γ γ' : ℝ} (h0 : 0 < γ) (e : 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ γ) + J P D γ)
    (e' : 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ γ') + J P D γ') : γ' ≤ γ := by
  refine not_lt.1 fun hlt => ?_
  have h1 : J P D γ' ≤ J P D γ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (by exact_mod_cast tsub_le_self) h0.le hlt.le)
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ γ') < ENNReal.ofReal ((1 / 2 : ℝ) ^ γ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt)
  have h3 : J P D γ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (e' ▸ le_add_self)
  exact (ENNReal.add_lt_add_of_lt_of_le h3 h2 h1).ne (e'.symm.trans e)

/-- **The index of the zero set is `1/2 - a`.** -/
theorem index (h : Bes 𝓕 a B X P) (h0 : 0 < β) (h1 : β ≤ 1) (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P) : β = 1 / 2 - a := by
  have hlt : β < 1 := by
    refine lt_of_le_of_ne h1 fun e => ?_
    subst e
    obtain ⟨ω, a1, a2⟩ := ((Pf.S02_B6b.localTime_one hℓ).and (ae_ne h one_ne_zero)).exists
    exact a2 (show (1 : ℝ≥0) ∈ {t | X t ω = 0} from a1.1 ▸ mem_univ _)
  obtain ⟨D, hD⟩ := exists_D h
  have e1 := bessel_id h hD
  have e2 := clock_id h h0 hlt hℓ hD
  exact le_antisymm (uniq_aux (by linarith [h.pos.2]) e1 e2) (uniq_aux h0 e2 e1)

end MoT.S04B3A
