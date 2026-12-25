import MoT.S04B3AD
import MoT.S07CN

/-!
# 4.B3a, part F: the exponent `1/2 - a` of the Bessel process

`D` is the first zero after the time `1/2`. For an exponent `γ` put `J γ = E((1 - D)^γ; D ≤ 1)`.
* `split`: after `D` the path starts afresh, so functions of the path after `D` can be averaged separately;
* `bessel_id`: `1 = 2^{-γ} + J γ` for `γ = 1/2 - a`, from `E X_t^{1-2a} = c t^{1/2-a}` and the harmonic identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel
open scoped NNReal ENNReal

namespace MoT.S04B3A

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ} {B X : ℝ≥0 → Ω → ℝ}

/-- `E((1 - D)^γ; D ≤ 1)`. -/
def J (P : Measure Ω) (D : Ω → ℝ≥0) (γ : ℝ) : ℝ≥0∞ := ∫⁻ ω in {ω | D ω ≤ 1}, ENNReal.ofReal (((1 - D ω : ℝ≥0) : ℝ) ^ γ) ∂P

/-- The first zero after `1/2`, as a stopping time. -/
structure IsD (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (D : Ω → ℝ≥0) : Prop where
  stop : IsStoppingTime 𝓕 fun ω => (D ω : WithTop ℝ≥0)
  zero : ∀ᵐ ω ∂P, X (D ω) ω = 0
  ge : ∀ᵐ ω ∂P, hf ≤ D ω
  le : ∀ᵐ ω ∂P, ∀ u, hf ≤ u → X u ω = 0 → D ω ≤ u

omit [IsProbabilityMeasure P] in
theorem exists_D (h : Bes 𝓕 a B X P) : ∃ D, IsD 𝓕 X P D := by
  obtain ⟨D, h1, h2⟩ := h.exists_next hf
  have h3 : ∀ᵐ ω ∂P, X (Lev.next {t | X t ω = 0} hf) ω = 0 ∧ hf ≤ Lev.next {t | X t ω = 0} hf := by
    filter_upwards [h.aeC, h.unb] with ω a1 a2 using next_mem (isClosed_eq a1 continuous_const) a2 hf
  refine ⟨D, h1, ?_, ?_, ?_⟩
  · filter_upwards [h2, h3] with ω b1 b2; rw [b1]; exact b2.1
  · filter_upwards [h2, h3] with ω b1 b2; rw [b1]; exact b2.2
  · filter_upwards [h2] with ω b1 u hu h0; rw [b1]; exact next_le h0 hu

omit [IsProbabilityMeasure P] in
theorem zev_iff (h : Bes 𝓕 a B X P) {D : Ω → ℝ≥0} (hD : IsD 𝓕 X P D) : ∀ᵐ ω ∂P, ω ∈ Zev X hf_le ↔ D ω ≤ 1 := by
  filter_upwards [h.aeC, hD.zero, hD.ge, hD.le] with ω a1 a2 a3 a4
  exact (zero_iff a1 hf_le).symm.trans ⟨fun ⟨u, hu, h0⟩ => (a4 u hu.1 h0).trans hu.2, fun hle => ⟨D ω, ⟨a3, hle⟩, a2⟩⟩

/-- **After `D` the path starts afresh.** -/
theorem split (h : Bes 𝓕 a B X P) {D : Ω → ℝ≥0} (hD : IsD 𝓕 X P D) {G : C(ℝ≥0, ℝ) × ℝ≥0 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in {ω | D ω ≤ 1}, G (Lev.toC fun t => X (D ω + t) ω, 1 - D ω) ∂P =
      ∫⁻ ω in {ω | D ω ≤ 1}, (∫⁻ ω', G (Lev.toC (X · ω'), 1 - D ω) ∂P) ∂P := by
  classical
  obtain ⟨r1, r2⟩ := h.restart hD.stop hD.zero
  have mD : Measurable D := QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hD.stop
  have mR := r1.aemeasurable_fst
  set R : Ω → C(ℝ≥0, ℝ) := fun ω => Lev.toC fun t => X (D ω + t) ω with hR
  have hind : IndepFun D R P := indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => r2 _ (S07C.st_meas hD.stop hs) t ht
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map mD.aemeasurable mR).1 hind
  have ms : MeasurableSet {ω | D ω ≤ 1} := measurableSet_le mD measurable_const
  set H : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun q => if q.1 ≤ 1 then G (q.2, 1 - q.1) else 0 with hH
  have mH : Measurable H := Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (hG.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))) measurable_const
  have mI : Measurable fun d => ∫⁻ f, H (d, f) ∂P.map R := mH.lintegral_prod_right'
  have e1 : ∫⁻ ω in {ω | D ω ≤ 1}, G (R ω, 1 - D ω) ∂P = ∫⁻ ω, H (D ω, R ω) ∂P := by
    rw [← lintegral_indicator ms]; rfl
  have e2 : ∀ d, ∫⁻ f, H (d, f) ∂P.map R = ∫⁻ ω', H (d, Lev.toC (X · ω')) ∂P := fun d => by
    rw [r1.map_eq]
    exact lintegral_map' (mH.comp measurable_prodMk_left).aemeasurable r1.aemeasurable_snd
  rw [e1, ← lintegral_map' (f := H) (g := fun ω => (D ω, R ω)) mH.aemeasurable (mD.aemeasurable.prodMk mR), hjoint, lintegral_prod _ mH.aemeasurable,
    lintegral_map mI mD, ← lintegral_indicator ms]
  refine lintegral_congr fun ω => ?_
  rw [e2]
  by_cases hω : D ω ≤ 1
  · rw [indicator_of_mem (show ω ∈ {ω | D ω ≤ 1} from hω)]
    exact lintegral_congr fun ω' => ite_eq_left hω
  · rw [indicator_of_notMem (show ω ∉ {ω | D ω ≤ 1} from hω)]
    simp [hH, hω]

omit [IsProbabilityMeasure P] in
/-- The identity for an exponent, from the splitting of a mean which scales. -/
theorem cancel {D : Ω → ℝ≥0} {γ : ℝ} {C : ℝ≥0∞} (h0 : C ≠ 0) (ht : C ≠ ⊤) {g : ℝ≥0 → ℝ≥0∞} (hg : ∀ t, g t = ENNReal.ofReal ((t : ℝ) ^ γ) * C)
    (e : C = g hf + ∫⁻ ω in {ω | D ω ≤ 1}, g (1 - D ω) ∂P) : 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ γ) + J P D γ := by
  simp only [hg] at e
  rw [lintegral_mul_const' _ _ ht, ← add_mul] at e
  have e2 : (hf : ℝ) = 1 / 2 := by simp [hf]
  rw [e2] at e
  refine (ENNReal.mul_left_inj h0 ht).1 ?_
  rw [one_mul]; exact e

/-- The mean of the harmonic function at a time. -/
def mN (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (X t ω ^ (1 - 2 * a)) ∂P

theorem mN_scale (h : Bes 𝓕 a B X P) (t : ℝ≥0) : mN P X a t = ENNReal.ofReal ((t : ℝ) ^ (1 / 2 - a)) * mN P X a 1 := by
  have hp : 0 < 1 - 2 * a := by linarith [h.pos.2]
  have hq : 0 < 1 / 2 - a := by linarith [h.pos.2]
  rcases eq_or_ne t 0 with rfl | ht
  · have : mN P X a 0 = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h.start] with ω h0
      simp only [h0, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    rw [this, NNReal.coe_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul]
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have m : Measurable fun f : C(ℝ≥0, ℝ) => ENNReal.ofReal (f 1 ^ (1 - 2 * a)) := ((S08I.measurable_eval' 1).pow_const _).ennreal_ofReal
  have e := ((h.scale ht).comp m).lintegral_eq
  have e1 : ∫⁻ ω, ENNReal.ofReal ((Lev.toC fun u => (√(t : ℝ))⁻¹ * X (t * u) ω) 1 ^ (1 - 2 * a)) ∂P =
      ENNReal.ofReal ((√(t : ℝ))⁻¹ ^ (1 - 2 * a)) * mN P X a t := by
    rw [mN, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [h.path] with ω h1
    have hc : Continuous fun u => (√(t : ℝ))⁻¹ * X (t * u) ω := continuous_const.mul (h1.1.comp (continuous_const.mul continuous_id))
    rw [toC_apply hc, mul_one, Real.mul_rpow (inv_pos.2 hs).le (h1.2.1 t), ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.2 hs).le _)]
  have e2 : ∫⁻ ω, ENNReal.ofReal ((Lev.toC (X · ω)) 1 ^ (1 - 2 * a)) ∂P = mN P X a 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.aeC] with ω h1
    rw [toC_apply h1]
  have e3 : ENNReal.ofReal ((√(t : ℝ))⁻¹ ^ (1 - 2 * a)) * mN P X a t = mN P X a 1 := e1.symm.trans (e.trans e2)
  rw [← e3, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
  have : (t : ℝ) ^ (1 / 2 - a) * (√(t : ℝ))⁻¹ ^ (1 - 2 * a) = 1 := by
    rw [Real.inv_rpow hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, show 1 / 2 * (1 - 2 * a) = 1 / 2 - a by ring]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos ht0 _).ne'
  rw [this, ENNReal.ofReal_one, one_mul]

/-- **The exponent of the Bessel process.** -/
theorem bessel_id (h : Bes 𝓕 a B X P) {D : Ω → ℝ≥0} (hD : IsD 𝓕 X P D) : 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 - a)) + J P D (1 / 2 - a) := by
  obtain ⟨h1, h2⟩ := harm h
  have hsc := mN_scale h
  have m1 : Measurable fun ω => ENNReal.ofReal (X 1 ω ^ (1 - 2 * a)) := ((h.measX 1).pow_const _).ennreal_ofReal
  refine cancel (C := mN P X a 1) ?_ ?_ hsc ?_
  · intro e0
    obtain ⟨ω, a1, a2, a3⟩ := (((lintegral_eq_zero_iff m1).1 e0).and ((ae_ne h one_ne_zero).and h.path)).exists
    have : 0 < X 1 ω := lt_of_le_of_ne (a3.2.1 1) a2.symm
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos this _)).ne' a1
  · intro et
    have := hsc hf
    rw [et, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hf_pos) _)).ne'] at this
    exact h2 this
  · have mZ : MeasurableSet (Zev X hf_le) := 𝓕.le 1 _ (measurableSet_Zev h.adapted hf_le)
    have hz : (Zev X hf_le : Set Ω) =ᵐ[P] {ω | D ω ≤ 1} := (zev_iff h hD).mono fun ω h => propext h
    have mG : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 => ENNReal.ofReal (q.1 q.2 ^ (1 - 2 * a)) :=
      ((S08F.measurable_at (p := fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1) (fun s => (S08I.measurable_eval' s).comp measurable_fst)
        measurable_snd).pow_const _).ennreal_ofReal
    have e1 := split h hD mG
    have mD : Measurable D := QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hD.stop
    have ms : MeasurableSet {ω | D ω ≤ 1} := measurableSet_le mD measurable_const
    have e2 : ∫⁻ ω in {ω | D ω ≤ 1}, ENNReal.ofReal (X 1 ω ^ (1 - 2 * a)) ∂P =
        ∫⁻ ω in {ω | D ω ≤ 1}, ENNReal.ofReal ((Lev.toC fun t => X (D ω + t) ω) (1 - D ω) ^ (1 - 2 * a)) ∂P := by
      refine setLIntegral_congr_fun_ae ms ?_
      filter_upwards [h.aeC] with ω a1 a2
      have hc : Continuous fun t => X (D ω + t) ω := a1.comp (continuous_const.add continuous_id)
      rw [toC_apply hc, add_tsub_cancel_of_le (show D ω ≤ 1 from a2)]
    have e3 : ∀ t, ∫⁻ ω', ENNReal.ofReal ((Lev.toC (X · ω')) t ^ (1 - 2 * a)) ∂P = mN P X a t := fun t =>
      lintegral_congr_ae (h.aeC.mono fun ω h1 => by simp only [toC_apply h1])
    simp only [e3] at e1
    have e4 := lintegral_add_compl (μ := P) (fun ω => ENNReal.ofReal (X 1 ω ^ (1 - 2 * a))) mZ
    rw [h1, setLIntegral_congr hz, e2, e1, add_comm] at e4
    exact e4.symm

end MoT.S04B3A
