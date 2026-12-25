import MoT.S15A1B
import MoT.S04B3A
import MoT.S15A1A

/-!
# 15.A1, part C: the clock of the contacts, and the driver after an inverse time

`regen`: 4.B3a on the space of drivers. `ae_clock`: almost every driver has the clock `Ck`, with `T_0 = 0`. `markov`: `T_v` is almost surely a stopping time `S`, and the
driver after it is independent of the past of `S` and has the law `mu` again; `strong`: the same for integrals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w : Dr} {γ W : ℝ} {T t s v r : ℝ≥0}

/-- The index of the clock. -/
def bet (γ W : ℝ) : ℝ := (1 - 2 * W / γ ^ 2) / 2

theorem bet_eq (γ W : ℝ) : 1 / 2 - W / γ ^ 2 = bet γ W := by unfold bet; ring

theorem coef_mem (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : W / γ ^ 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨by positivity, by rw [div_lt_iff₀ (sq_pos hγ)]; linarith⟩

theorem bet_mem (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : bet γ W ∈ Ioo (0 : ℝ) (1 / 2) := by
  have := coef_mem hγ hW hW'
  rw [← bet_eq]; constructor <;> linarith [this.1, this.2]

/-! ## The driver from the gap -/

/-- The integrand is regularized, so that this is a Borel map on all functions. -/
def PhiF (γ : ℝ) (t : ℝ≥0) (y : ℝ≥0 → ℝ) : ℝ :=
  2 / γ * (∫ r in (0 : ℝ)..t, (Lib.StageLaw.reg y r.toNNReal)⁻¹) - γ * Lib.StageLaw.reg y t

/-- The driver whose normalized gap is `y`. -/
def Phi (γ : ℝ) (y : ℝ≥0 → ℝ) : Dr := ⟨Lib.StageLaw.reg fun t => PhiF γ t y, Lib.StageLaw.continuous_reg _⟩

theorem measurable_Phi (γ : ℝ) : Measurable (Phi γ) := by
  have h0 : ∀ t : ℝ≥0, Measurable fun y : ℝ≥0 → ℝ => Lib.StageLaw.reg y t := fun t =>
    (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg (X := fun (t : ℝ≥0) (y : ℝ≥0 → ℝ) => y t) fun s => measurable_pi_apply s)
  have h1 : ∀ t : ℝ≥0, Measurable (PhiF γ t) := fun t =>
    ((S07N4.measurable_primitive (F := fun (t : ℝ≥0) (y : ℝ≥0 → ℝ) => Lib.StageLaw.reg y t) t (fun s _ => h0 s)
      fun y => Lib.StageLaw.continuous_reg y).const_mul _).sub ((h0 t).const_mul _)
  exact ContinuousMap.measurable_iff_eval.2 fun t => (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg h1)

theorem Phi_eq {y : ℝ≥0 → ℝ} (hy : Continuous y) (h : ∀ t, w t = 2 / γ * (∫ r in (0 : ℝ)..t, (y r.toNNReal)⁻¹) - γ * y t) : Phi γ y = w := by
  have e : (fun t => PhiF γ t y) = w := funext fun t => by rw [PhiF, Lib.StageLaw.reg_eq hy, h t]
  ext t
  show Lib.StageLaw.reg (fun t => PhiF γ t y) t = w t
  rw [e, Lib.StageLaw.reg_eq w.continuous]

/-- The almost sure facts on the driver. -/
def Good (γ : ℝ) (w : Dr) : Prop := w 0 = 0 ∧ ∀ t, im 0 w t = 2 / γ * JJ γ t w

theorem Good.eq (hγ : 0 < γ) (h : Good γ w) (t : ℝ≥0) : w t = 2 / γ * JJ γ t w - γ * X γ t w := by
  rw [← h.2 t, X, gap0_apply]; field_simp; ring

theorem Phi_X (hγ : 0 < γ) (h : Good γ w) : Phi γ (X γ · w) = w := Phi_eq (continuous_X γ w) (h.eq hγ)

theorem X_aft (hT : gap0 w T = 0) (t : ℝ≥0) : X γ t (aft T w) = X γ (T + t) w := by rw [X, gap0_aft hT]; rfl

theorem Phi_aft (hγ : 0 < γ) (h : Good γ w) (hT : gap0 w T = 0) : Phi γ (fun t => X γ (T + t) w - X γ T w) = aft T w := by
  have h0 : X γ T w = 0 := by rw [X, hT, zero_div]
  have e : (fun t => X γ (T + t) w - X γ T w) = (X γ · (aft T w)) := funext fun t => by rw [h0, sub_zero, X_aft hT]
  rw [e]
  refine Phi_eq (continuous_X γ _) fun t => ?_
  have h1 : JJ γ (T + t) w = JJ γ T w + ∫ r in (0 : ℝ)..t, (X γ r.toNNReal (aft T w))⁻¹ := by
    have h2 := intervalIntegral.integral_add_adjacent_intervals (integrable_X γ w T) ((integrable_X γ w T).symm.trans (integrable_X γ w (T + t)))
    have h3 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) (fun r : ℝ => (X γ r.toNNReal w)⁻¹) T
    rw [add_zero, ← NNReal.coe_add] at h3
    rw [JJ, JJ, ← h2, ← h3]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    show (X γ ((T : ℝ) + r).toNNReal w)⁻¹ = _
    rw [X_aft hT, Real.toNNReal_add T.coe_nonneg hr.1, Real.toNNReal_coe]
  rw [aft_apply, h.eq hγ, h.eq hγ T, h1, X_aft hT, h0]; ring

/-! ## Regeneration and the clock -/

theorem zeros_X (hγ : 0 < γ) (w : Dr) : {t | X γ t w = 0} = {t | gap0 w t = 0} := by
  ext t; simp only [mem_ofPred_eq, X, div_eq_zero_iff, hγ.ne', or_false]

theorem regen (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) :
    Lev.IsRegen (FF γ W) (fun w => {t | X γ t w = 0}) (X γ) (mu γ W) ∧
      ∃ ℓ : ℝ≥0 → Dr → ℝ≥0, Lev.IsLocalTime (FF γ W) (fun w => {t | X γ t w = 0}) (X γ) (bet γ W) ℓ (mu γ W) := by
  have := prob_mu hγ W
  have h := S04B3A.n4_B3a (coef_mem hγ hW hW') (brown hγ hW) (incr hγ hW) (X_adapted hγ hW) (ae_of_all _ (bessel hγ W))
  rwa [bet_eq] at h

/-- **Almost every driver has a clock.** -/
theorem ae_clock (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) :
    ∀ᵐ w ∂mu γ W, Tv (bet γ W) 0 w = 0 ∧ ∃ ℓ, Ck (bet γ W) w ℓ := by
  obtain ⟨-, ℓ, hℓ⟩ := regen hγ hW hW'
  filter_upwards [hℓ.clock, hℓ.gaps (by linarith [(bet_mem hγ hW hW').2]), Pf.S02_B6b.ae_invR_zero hℓ] with w h1 h2 h3
  rw [zeros_X hγ] at h1 h2
  have h : Ck (bet γ W) w (Lev.path ℓ w) := ⟨h1, h2⟩
  exact ⟨(Tv_eq h 0).trans h3, _, h⟩

theorem measurable_aft {S : Dr → ℝ≥0} (hS : Measurable S) : Measurable fun w => aft (S w) w :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (measurable_atT measurable_id (hS.add_const t)).sub (measurable_atT measurable_id hS)

theorem measurable_stop {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Dr)} {S : Dr → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun w => (S w : WithTop ℝ≥0)) : Measurable[hS.measurableSpace] S :=
  (WithTop.measurable_untopA (ι := ℝ≥0)).comp hS.measurable

/-- **The driver after `T_v` is independent of the past and has the same law.** -/
theorem markov (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (v : ℝ≥0) :
    ∃ (S : Dr → ℝ≥0) (hS : IsStoppingTime (FF γ W) fun w => (S w : WithTop ℝ≥0)), (∀ᵐ w ∂mu γ W, S w = Tv (bet γ W) v w) ∧
      ∀ G, MeasurableSet[hS.measurableSpace] G → ∀ A, MeasurableSet A → mu γ W (G ∩ {w | aft (S w) w ∈ A}) = mu γ W G * mu γ W A := by
  have := prob_mu hγ W
  have hb := bet_mem hγ hW hW'
  obtain ⟨hR, ℓ, hℓ⟩ := regen hγ hW hW'
  obtain ⟨S, hS, hae⟩ := Pf.S02_B6b.localTime_stop hR hb.1 (by linarith [hb.2]) hℓ v
  have hF : ∀ᵐ w ∂mu γ W, S w ∈ {t | X γ t w = 0} := hae.mono fun w h => h.2.2.2
  obtain ⟨h1, h2⟩ := hR.restart S hS hF
  refine ⟨S, hS, ?_, fun G hG A hA => ?_⟩
  · filter_upwards [hℓ.clock, hℓ.gaps (by linarith [hb.2]), hae] with w c1 c2 c3
    rw [zeros_X hγ] at c1 c2
    rw [c3.1, c3.2.1]
    exact (Tv_eq (ℓ := Lev.path ℓ w) ⟨c1, c2⟩ v).symm
  · set B : Set ((ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ)) := Prod.snd ⁻¹' (Phi γ ⁻¹' A) with hB
    have hBm : MeasurableSet B := measurable_snd (measurable_Phi γ hA)
    have e1 : ∀ᵐ w ∂mu γ W, (w ∈ {w | aft (S w) w ∈ A} ↔
        w ∈ {w | (Lev.next (Lev.shiftSet {t | X γ t w = 0} (S w)), fun t => X γ (S w + t) w - X γ (S w) w) ∈ B}) := by
      filter_upwards [hF, ae_force hγ hW] with w c1 c2
      have c1 : gap0 w (S w) = 0 := by
        have c : S w ∈ {t | X γ t w = 0} := c1
        rwa [zeros_X hγ] at c
      show aft (S w) w ∈ A ↔ Phi γ (fun t => X γ (S w + t) w - X γ (S w) w) ∈ A
      rw [Phi_aft hγ c2 c1]
    have e2 : ∀ᵐ w ∂mu γ W, (w ∈ A ↔ w ∈ {w | (Lev.next {t | X γ t w = 0}, Lev.path (X γ) w) ∈ B}) := by
      filter_upwards [ae_force hγ hW] with w c2
      show w ∈ A ↔ Phi γ (X γ · w) ∈ A
      rw [Phi_X hγ c2]
    have e3 : mu γ W (G ∩ {w | aft (S w) w ∈ A}) = mu γ W (G ∩ {w | (Lev.next (Lev.shiftSet {t | X γ t w = 0} (S w)), fun t =>
        X γ (S w + t) w - X γ (S w) w) ∈ B}) := measure_congr (e1.mono fun w h => propext (and_congr_right fun _ => h))
    rw [e3, h2 G hG B hBm, measure_congr (e2.mono fun w h => propext h)]
    congr 1
    exact h1.measure_mem_eq hBm

/-- The same for integrals. -/
theorem strong (hγ : 0 < γ) {S : Dr → ℝ≥0} (hS : IsStoppingTime (FF γ W) fun w => (S w : WithTop ℝ≥0))
    (h : ∀ G, MeasurableSet[hS.measurableSpace] G → ∀ A, MeasurableSet A → mu γ W (G ∩ {w | aft (S w) w ∈ A}) = mu γ W G * mu γ W A)
    {E : Type*} [MeasurableSpace E] {Q : Dr → E} (hQ : Measurable[hS.measurableSpace] Q) {F : E × Dr → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (Q w, aft (S w) w) ∂mu γ W = ∫⁻ w, ∫⁻ w', F (Q w, w') ∂mu γ W ∂mu γ W := by
  have := prob_mu hγ W
  have hle := hS.measurableSpace_le
  have hQ' : Measurable Q := hQ.mono hle le_rfl
  have hSm : Measurable S := (measurable_stop hS).mono hle le_rfl
  have hA := measurable_aft hSm
  have hl : (mu γ W).map (fun w => aft (S w) w) = mu γ W := by
    ext A hAm
    rw [Measure.map_apply hA hAm]
    have := h univ MeasurableSet.univ A hAm
    rwa [univ_inter, measure_univ, one_mul] at this
  have hi : IndepFun Q (fun w => aft (S w) w) (mu γ W) := by
    refine (IndepFun_iff _ _ _).2 ?_
    rintro _ _ ⟨C, hC, rfl⟩ ⟨A, hAm, rfl⟩
    have h1 := h _ (hQ hC) A hAm
    have h3 : mu γ W ((fun w => aft (S w) w) ⁻¹' A) = mu γ W A := by rw [← Measure.map_apply hA hAm, hl]
    exact h1.trans (by rw [h3])
  have e := (indepFun_iff_map_prod_eq_prod_map_map hQ'.aemeasurable hA.aemeasurable).1 hi
  rw [hl] at e
  have : IsProbabilityMeasure ((mu γ W).map Q) := (Measure.isProbabilityMeasure_map_iff hQ'.aemeasurable).2 inferInstance
  rw [← lintegral_map hF (hQ'.prodMk hA), e, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hQ']

end MoT.S15A1
