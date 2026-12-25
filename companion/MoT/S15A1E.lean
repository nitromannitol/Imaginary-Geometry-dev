import MoT.S15A1D
import MoT.S15A1C
import MoT.S15A22F

/-!
# 15.A1, part E: scaling, the clock on stages

`map_dil`: the law of the driver is invariant under dilations (Brownian scaling of the Bessel path). `ex_clock`: the clock of the contacts exists.
`Fq q s`: the probability of `x_s < q`; `Fq_scale`, `Fq_anti`, `Fq_add`: scaling, monotone in `s`, submultiplicative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15 MoT.S08A MoT.Anc
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w : Dr} {γ W : ℝ} {T t s v r c : ℝ≥0} {a : Stage} {ℓ : Stage → ℝ≥0 → ℝ≥0} {q : ℝ}

/-! ## Dilations of the law -/

theorem X_dil (hc : 0 < c) (w : Dr) (t : ℝ≥0) : X γ t (dil c w) = c * X γ ((c ^ 2)⁻¹ * t) w := by
  have h := gap0_dil hc w ((c ^ 2)⁻¹ * t)
  rw [mul_inv_cancel_left₀ (by positivity)] at h
  rw [X, X, h, mul_div_assoc]

theorem JJ_dil (hc : 0 < c) (w : Dr) (t : ℝ≥0) : JJ γ t (dil c w) = c * JJ γ ((c ^ 2)⁻¹ * t) w := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t) (fun r : ℝ => (X γ r.toNNReal w)⁻¹) (c := ((c : ℝ) ^ 2)⁻¹) (by positivity)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have e : JJ γ t (dil c w) = (c : ℝ)⁻¹ * ∫ r in (0 : ℝ)..t, (X γ (((c : ℝ) ^ 2)⁻¹ * r).toNNReal w)⁻¹ := by
    rw [JJ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show (X γ r.toNNReal (dil c w))⁻¹ = _
    rw [X_dil hc, mul_inv, Real.toNNReal_mul (by positivity), Real.toNNReal_inv, Real.toNNReal_pow c.coe_nonneg, Real.toNNReal_coe]
  rw [e, h, JJ, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow]
  field_simp

theorem BB_dil (hc : 0 < c) (w : Dr) (t : ℝ≥0) : BB γ W t (dil c w) = c * BB γ W ((c ^ 2)⁻¹ * t) w := by
  rw [BB, BB, X_dil hc, JJ_dil hc]; ring

theorem Good.dil (hc : 0 < c) (h : Good γ w) : Good γ (dil c w) := by
  refine ⟨?_, fun t => ?_⟩
  · show (c : ℝ) * w ((c ^ 2)⁻¹ * 0) = 0
    rw [mul_zero, h.1, mul_zero]
  · have h1 := im_dil hc 0 w ((c ^ 2)⁻¹ * t)
    rw [mul_inv_cancel_left₀ (by positivity), mul_zero] at h1
    rw [h1, h.2, JJ_dil hc]; ring

theorem measurable_dil (c : ℝ≥0) : Measurable (dil c) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_ev _).const_mul _

/-- **Scaling of the driver.** -/
theorem map_dil (hγ : 0 < γ) (hW : 0 < W) (hc : 0 < c) : (mu γ W).map (dil c) = mu γ W := by
  have := prob_mu hγ W
  have ha : 0 < W / γ ^ 2 := by positivity
  have hB := (brown hγ hW).toIsPreBrownianReal
  have hB' : IsPreBrownianReal (fun t w => BB γ W t (MoT.S15A1.dil c w)) (mu γ W) := by
    have h := hB.smul (c := (c ^ 2)⁻¹) (by positivity)
    refine h.congr fun t => ae_of_all _ fun w => ?_
    show _ = BB γ W t (MoT.S15A1.dil c w)
    rw [BB_dil hc]
    show (√(((c ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ * _ = _
    rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq c.coe_nonneg, inv_inv]
  have hI := S04B3A.law_eq ha hB' (fun t => (measurable_BB γ W t).comp (measurable_dil c)) (fun w => continuous_BB γ W _)
    (Y := fun t w => X γ t (MoT.S15A1.dil c w)) (ae_of_all _ fun w => bessel hγ W _) hB (measurable_BB γ W) (continuous_BB γ W) (ae_of_all _ (bessel hγ W))
  have hm : Measurable fun f : Dr => Phi γ f := (measurable_Phi γ).comp (measurable_pi_iff.2 measurable_ev)
  have h := (hI.comp hm).map_eq
  have hX : ∀ w, (Lev.toC (X γ · w) : ℝ≥0 → ℝ) = (X γ · w) := fun w => funext (S04B3A.toC_apply (continuous_X γ w))
  have e1 : ((fun f : Dr => Phi γ f) ∘ fun w => Lev.toC fun t => X γ t (MoT.S15A1.dil c w)) =ᵐ[mu γ W] MoT.S15A1.dil c :=
    (ae_force hγ hW).mono fun w hw => by
      show Phi γ (Lev.toC (X γ · (MoT.S15A1.dil c w))) = _
      rw [hX]; exact Phi_X hγ (Good.dil hc hw)
  have e2 : ((fun f : Dr => Phi γ f) ∘ fun w => Lev.toC (X γ · w)) =ᵐ[mu γ W] id := (ae_force hγ hW).mono fun w hw => by
      show Phi γ (Lev.toC (X γ · w)) = _
      rw [hX]; exact Phi_X hγ hw
  rw [Measure.map_congr e1, Measure.map_congr e2, Measure.map_id] at h
  exact h

/-! ## The clock on stages -/

theorem Tv_cT {β : ℝ} (h : Gd β ℓ a) (s : ℝ≥0) : Tv β s (drv a) = cT ℓ a s :=
  S08I.inv_eq (by rw [zeros_gap0 h.chord]; exact h.gap) h.clock.cont h.clock.top

theorem ae_drv {p : Dr → Prop} (h : ∀ᵐ w ∂mu γ W, p w) : ∀ᵐ a ∂fwdLaw γ W, p (drv a) := ae_of_ae_map measurable_drv.aemeasurable h

theorem ae_gd (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hℓ : ContactClock γ W ℓ) : ∀ᵐ a ∂fwdLaw γ W, Gd (bet γ W) ℓ a := by
  filter_upwards [ae_chord' hγ hW, hℓ.clock] with a h1 h2 using ⟨h1, h2.1, h2.2⟩

/-- **The clock of the contacts exists.** -/
theorem ex_clock (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : ∃ ℓ, ContactClock γ W ℓ := by
  refine ⟨fun a t => (lcl (bet γ W) (drv a) t).toNNReal, fun t => ((measurable_lcl _ t).comp measurable_drv).real_toNNReal.aemeasurable, ?_⟩
  filter_upwards [ae_chord' hγ hW, ae_drv (ae_clock hγ.1 hW hW')] with a h1 ⟨_, ℓ, h2⟩
  have hz := zeros_gap0 h1
  have h3 : Gd (bet γ W) (fun _ => ℓ) a := ⟨h1, hz ▸ h2.clock, hz ▸ h2.gap⟩
  have e : (fun t => (lcl (bet γ W) (drv a) t).toNNReal) = ℓ := funext fun t => by rw [lcl_eq h3, Real.toNNReal_coe]
  rw [e]
  exact ⟨h3.clock, h3.gap⟩

/-- `x_s < q`, read from the driver. -/
theorem lt_iff {β : ℝ} (h : Gd β ℓ a) (hq : 0 < q) (s : ℝ≥0) : cX ℓ a s < q ↔ gp q (drv a) (Tv β s (drv a)) ≠ 0 := by
  rw [Tv_cT h]
  exact ⟨gp_cT_live h, fun h1 => not_le.1 fun h2 => h1 (gp_cT_dead h hq h2)⟩

theorem cX_zero {β : ℝ} (h : Gd β ℓ a) (h0 : Tv β 0 (drv a) = 0) : cX ℓ a 0 = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) (cX_nonneg h 0)
  have h1 := gp_cT_dead h hp le_rfl
  rw [← Tv_cT h, h0, gp_zero (by rw [drv_eq h.chord.shore.cont]; exact h.chord.shore.zero) hp.le] at h1
  exact hp.ne' h1

/-! ## The probability of `x_s < q` -/

theorem measurable_Tv2 (β : ℝ) : Measurable fun p : ℝ≥0 × Dr => Tv β p.1 p.2 := by
  have h : ∀ m, Measurable fun p : ℝ≥0 × Dr => S08I.clk β (gap0 p.2) (S08I.pt' m) := fun m =>
    (S08I.measurable_clk β _).comp (measurable_gap0D.comp measurable_snd)
  exact (Measurable.iInf fun m => Measurable.ite (measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst) (h m))
    measurable_const measurable_const).ennreal_toNNReal

theorem measurable_Tv (β : ℝ) (s : ℝ≥0) : Measurable (Tv β s) := S08I.measurable_inv' β s |>.comp measurable_gap0D

/-- The event `x_s < q`, jointly in all variables. -/
theorem measurableSet_live (β : ℝ) : MeasurableSet {p : ℝ × ℝ≥0 × Dr | gp p.1 p.2.2 (Tv β p.2.1 p.2.2) ≠ 0} :=
  (measurable_gp measurable_fst (measurable_snd.comp measurable_snd) ((measurable_Tv2 β).comp measurable_snd)) (measurableSet_singleton 0).compl

theorem measurableSet_live1 (β q : ℝ) (s : ℝ≥0) : MeasurableSet {w : Dr | gp q w (Tv β s w) ≠ 0} :=
  (measurable_gp measurable_const measurable_id (measurable_Tv β s)) (measurableSet_singleton 0).compl

/-- The probability of `x_s < q`. -/
def Fq (γ W q : ℝ) (s : ℝ≥0) : ℝ≥0∞ := mu γ W {w | gp q w (Tv (bet γ W) s w) ≠ 0}

theorem Fq_scale (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hc : 0 < c) (q : ℝ) (s : ℝ≥0) :
    Fq γ W q s = Fq γ W (c * q) (c ^ (2 * bet γ W) * s) := by
  unfold Fq
  conv_rhs => rw [← map_dil hγ hW hc, Measure.map_apply (measurable_dil c) (measurableSet_live1 _ _ _)]
  refine measure_congr ?_
  filter_upwards [ae_clock hγ hW hW'] with w ⟨_, ℓ, h⟩
  refine propext ?_
  show gp q w _ ≠ 0 ↔ gp (c * q) (MoT.S15A1.dil c w) _ ≠ 0
  have h1 := Tv_dil hc h s
  have h2 : Tv (bet γ W) (c ^ (2 * bet γ W) * s) (MoT.S15A1.dil c w) = c ^ 2 * Tv (bet γ W) s w := by
    rw [h1, mul_inv_cancel_left₀ (by positivity)]
  rw [h2, gp_dil hc]
  simp [hc.ne']

theorem Fq_anti (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hq : 0 ≤ q) (hst : s ≤ t) : Fq γ W q t ≤ Fq γ W q s := by
  refine measure_mono_ae ?_
  filter_upwards [ae_clock hγ hW hW'] with w ⟨_, ℓ, h⟩ h1 h2
  exact h1 (gp_absorb hq (Tv_mono h hst) h2)

/-- After `T_v` the point `q` is alive exactly if the image of `q` is alive for the driver after `T_v`. -/
theorem live_add {β : ℝ} {l : ℝ≥0 → ℝ≥0} (h : Ck β w l) (q : ℝ) (v r : ℝ≥0) :
    gp q w (Tv β (v + r) w) = gp (gp q w (Tv β v w)) (aft (Tv β v w) w) (Tv β r (aft (Tv β v w) w)) := by
  rw [gp_aft (gap0_Tv h v), Tv_aft h, add_tsub_cancel_of_le (Tv_mono h le_self_add)]

theorem Fq_add (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (s t : ℝ≥0) : Fq γ W 1 (s + t) ≤ Fq γ W 1 s * Fq γ W 1 t := by
  obtain ⟨S, hS, hST, hM⟩ := markov hγ hW hW' s
  have hG : MeasurableSet[hS.measurableSpace] {w | gp 1 w (S w) ≠ 0} :=
    at_stop (Y := fun t w => gp 1 w t) (gp_adapted hγ hW 1) (fun w => (gp 1 w).continuous) hS (measurableSet_singleton 0).compl
  have h1 := hM _ hG _ (measurableSet_live1 (bet γ W) 1 t)
  have e : mu γ W {w | gp 1 w (S w) ≠ 0} = Fq γ W 1 s := measure_congr <| by
    filter_upwards [hST] with w h
    exact propext (by show gp 1 w (S w) ≠ 0 ↔ gp 1 w (Tv _ s w) ≠ 0; rw [h])
  rw [e] at h1
  refine le_trans (measure_mono_ae ?_) h1.le
  filter_upwards [hST, ae_clock hγ hW hW'] with w h ⟨_, l, hl⟩ (h2 : gp 1 w (Tv _ (s + t) w) ≠ 0)
  rw [live_add hl, ← h] at h2
  have h0 : 0 ≤ gp 1 w (S w) := gp_nonneg zero_le_one w _
  refine ⟨fun h3 => h2 ?_, fun h3 => h2 ?_⟩
  · have h3 : gp 1 w (S w) = 0 := h3
    rw [h3]; exact sub_self _
  · exact le_antisymm ((gp_mono (gp_le_self zero_le_one w _) _ _).trans (le_of_eq h3)) (gp_nonneg h0 _ _)

end MoT.S15A1
