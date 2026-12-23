import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.N76_9FinGir
import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N21_1PairGlobalRadial

/-! # Node 76.9: the tilt of the radial law with one mark, and the node

For weight `2 - q` the field coordinate `m = -(W-V)/√q - χ V` of the unweighted law is minus the noise. So the exponential weight is the density
of a drift `b` of the noise, which is the angular velocity `q (b/√q)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_9Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneStrong QuantumZipper.RS
open IGBlueprint.Lib.N20_1R (a1 Sh shP)

variable {q ρ μ w x b : ℝ} {z : ℝ≥0}

/-- The field coordinate. -/
def fc (q : ℝ) (X : Radial) (t : ℝ≥0) : ℝ := -(X.W t-X.V 0 t)/Real.sqrt q - chi q*X.V 0 t

/-- The weight. -/
def wt (q b : ℝ) (z : ℝ≥0) (X : Radial) : ℝ := Real.exp (-b*(fc q X z-fc q X 0)-b^2*z/2)

theorem measurable_fc (t : ℝ≥0) : Measurable fun X : Radial => fc q X t := by
  have h1 := RadTransfer.measurable_W t
  have h2 : Measurable fun X : Radial => X.V 0 t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp RadTransfer.measurable_obs)))
  exact ((h1.sub h2).neg.div_const _).sub (h2.const_mul _)

theorem measurable_wt : Measurable (wt q b z) :=
  Real.measurable_exp.comp ((((measurable_fc z).sub (measurable_fc 0)).const_mul _).sub_const _)

/-- **On the unweighted law the weight is the density of the drift.** -/
theorem wt_radProc (hq : 0 < q) (hq4 : q < 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, wt q b z (radProc q (2-q) 0 w x B ω) = dns b z B ω := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hρ : -2 < 2-q := by linarith
  filter_upwards [ae_fin_eq (q := q) (μ := 0) hB hBm hBc hρ hx] with ω h2
  have h3 := goodGap_gapPath hBc hρ h2.1 h2.2
  have h4 : ∀ t, fc q (radProc q (2-q) 0 w x B ω) t = x/Real.sqrt q - chi q*(w+x) - B t ω := fun t => by
    have h5 := h3.2.2.2 t
    unfold fc
    rw [radProc_W, radProc_V, ite_eq_left h2.1, ite_eq_left h2.1, ite_eq_left rfl]
    set c := cotInt (gapPath q (2-q) 0 x B ω) t
    have h6 : chi q = 2/Real.sqrt q - Real.sqrt q/2 := rfl
    rw [h5, h6]
    field_simp
    linear_combination c*hss
  unfold wt dns
  rw [h4, h4, hB0]
  congr 1
  ring

/-- **The tilt for one mark without turns.** -/
theorem tilt_one (hq : 0 < q) (hq4 : q < 4) (hx : x ∈ Icc 0 (2 * π)) :
    (weight (radial q 0 (CircleWord.one w (w+x) (2-q))) (wt q b z)).map (fun X => X.past z) =
      (radial q (b/Real.sqrt q) (CircleWord.one w (w+x) (2-q))).map (fun X => X.past z) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hρ : -2 < 2-q := by linarith
  have hb : q * (b/Real.sqrt q) = Real.sqrt q * b := by
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := OneUnique.exists_goodBM
  have hR : ∀ μ, Measurable (radProc q (2-q) μ w x canonBM) := fun μ => OneUnique.measurable_radProc_canon hρ
  have hpa := RepDisk.measurable_pastRead z
  have hK := measurable_toCPath hBm hBc
  have hS := measurable_toCPath (measurable_drf (b := b) (z := z) hBm) (continuous_drf hBc)
  rw [OneUnique.radial_eq_map hρ hx hB hBm hBc hB0, OneUnique.radial_eq_map hρ hx hB hBm hBc hB0,
    weight_map (measurable_radProc hBm hBc hρ) measurable_wt]
  have h1 : weight P (wt q b z ∘ radProc q (2-q) 0 w x B) = weight P (dns b z B) := by
    refine withDensity_congr_ae ?_
    filter_upwards [wt_radProc (w := w) (b := b) (z := z) hq hq4 hB hBm hBc hB0 hx] with ω h
    exact congrArg ENNReal.ofReal h
  rw [h1, show radProc q (2-q) 0 w x B = radProc q (2-q) 0 w x canonBM ∘ toCPath B hBc from rfl, ← Measure.map_map (hR 0) hK, cm_drift hB hBm hBc,
    Measure.map_map (hR 0) hS, Measure.map_map hpa ((hR 0).comp hS), Measure.map_map hpa (measurable_radProc hBm hBc hρ)]
  exact Measure.map_congr ((past_drf hB hBm hBc hρ hx hb).mono fun ω h => h.symm)

theorem wt_Sh (c : ℝ) : wt q b z ∘ Sh c = wt q b z := by
  funext X
  have h : ∀ t, fc q (Sh c X) t = fc q X t + (c/Real.sqrt q - chi q*c) := fun t => by
    have h1 : (Sh c X).V 0 t = X.V 0 t + c := by simp [Sh]
    have h2 : (Sh c X).W t = X.W t := rfl
    unfold fc
    rw [h1, h2]; ring
  show Real.exp _ = Real.exp _
  rw [h, h]
  congr 1
  ring

/-- The law for a mark with turns is the shifted law without turns. -/
theorem radial_turns (hq : 0 < q) {v : ℝ} {k : ℤ} (ha : (a1 w v ρ k).ordered) :
    radial q μ (a1 w v ρ k) = (radial q μ (CircleWord.one w (w + (v + 2*π*k - w)) ρ)).map (Sh (-(2*π*k))) := by
  have hx := N20_1R.ordered_a1.1 ha
  have e : CircleWord.one w (w + (v + 2*π*k - w)) ρ = a1 w (v - -(2*π*k)) ρ 0 := by
    show (⟨w, [(_, ρ, 0)]⟩ : CircleWord) = ⟨w, [(_, ρ, 0)]⟩
    rw [show w + (v + 2*π*k - w) = v - -(2*π*k) by ring]
  have ha0 : (a1 w (v - -(2*π*k)) ρ 0).ordered := N20_1R.ordered_a1.2 (by
    have : v - -(2*π*(k:ℝ)) + 2*π*((0:ℤ):ℝ) - w = v + 2*π*k - w := by push_cast; ring
    rw [this]; exact hx)
  rw [e]
  refine (N21_1Pair.existsUnique_radialLaw_all (μ := μ) hq ha).unique
    (Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all (μ := μ) hq ha).exists) ?_
  exact N20_1R.radialLaw_shift (by push_cast; ring) (Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all (μ := μ) hq ha0).exists)

/-- **The tilt for one mark.** -/
theorem tilt_turns (hq : 0 < q) (hq4 : q < 4) {v : ℝ} {k : ℤ} (ha : (a1 w v (2-q) k).ordered) :
    (weight (radial q 0 (a1 w v (2-q) k)) (wt q b z)).map (fun X => X.past z) =
      (radial q (b/Real.sqrt q) (a1 w v (2-q) k)).map (fun X => X.past z) := by
  have hx := N20_1R.ordered_a1.1 ha
  have hSh := N20_1R.measurable_Sh (-(2*π*k))
  have hpa := RepDisk.measurable_pastRead z
  have hpp : (fun X : Radial => X.past z) ∘ Sh (-(2*π*k)) = shP (-(2*π*k)) ∘ fun X => X.past z := funext fun X => N20_1R.past_Sh _ X z
  have hsp := N20_1R.measurable_shP (-(2*π*k))
  rw [radial_turns hq ha, radial_turns hq ha, weight_map hSh measurable_wt, wt_Sh, Measure.map_map hpa hSh, Measure.map_map hpa hSh, hpp,
    ← Measure.map_map hsp hpa, ← Measure.map_map hsp hpa, tilt_one hq hq4 hx]

/-- **The third clause of 76.9.** -/
theorem tilt (hq : 0 < q) (hq4 : q < 4) (a : CircleWord) (z : ℝ≥0) (ha : a.ordered) (hl : a.data.length = 1) (ht : a.total = 2-q) :
    HasLawOn (weight (radial q 0 a) (wt q b z)) (fun X => X.past z) ((radial q (b/Real.sqrt q) a).map (fun X => X.past z)) := by
  refine ⟨(RepDisk.measurable_pastRead z).aemeasurable, ?_⟩
  obtain ⟨w, d⟩ := a
  obtain ⟨⟨v, r, k⟩, rfl⟩ := List.length_eq_one_iff.1 hl
  have hr : r = 2-q := by
    rw [← ht]
    exact (N20_1R.sum_eq (w := w) (v := v) (ρ := r) (k := k) fun i => (a1 w v r k).ρ i).symm
  subst hr
  exact tilt_turns hq hq4 ha

/-- **Node 76.9, corrected.** -/
theorem corrected : Corrected := fun _ hp hq4 =>
  ⟨winding hp, sign hp, fun a z ha hl ht _ => tilt hp.1 hq4 a z ha hl ht⟩

end IGBlueprint.Lib.N76_9Fin
