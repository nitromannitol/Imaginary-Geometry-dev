import IGBlueprint.Lib.N76_9Fin
import IGBlueprint.Lib.N73_1FinKer

/-!
# Node 75.1: the drift of the future of a ray

`tilt_state`: up to a fixed time the future of a ray at drift `μ` is the future at drift zero with an exponential density in the noise. This is
the argument of 76.9 for every force `ρ > -2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneStrong QuantumZipper.RS
open IGBlueprint.Lib.N20_1R (a1 Sh shP)
open IGBlueprint.Lib.N76_9Fin (dns drf weight_map cm_drift past_drf radial_turns measurable_drf continuous_drf)

variable {q ρ μ w x b : ℝ} {z : ℝ≥0}

/-- The noise at drift zero, up to a constant. -/
def nr (q ρ : ℝ) (X : Radial) (t : ℝ≥0) : ℝ := ((X.V 0 t-X.W t) - (ρ+2)/2*X.V 0 t)/Real.sqrt q

/-- The weight. -/
def wr (q ρ b : ℝ) (z : ℝ≥0) (X : Radial) : ℝ := Real.exp (b*(nr q ρ X z-nr q ρ X 0)-b^2*z/2)

theorem measurable_nr (t : ℝ≥0) : Measurable fun X : Radial => nr q ρ X t := by
  have h1 := RadTransfer.measurable_W t
  have h2 : Measurable fun X : Radial => X.V 0 t := RadTransfer.measurable_V 0 t
  exact ((h2.sub h1).sub (h2.const_mul _)).div_const _

theorem measurable_wr : Measurable (wr q ρ b z) :=
  Real.measurable_exp.comp ((((measurable_nr z).sub (measurable_nr 0)).const_mul _).sub_const _)

theorem wr_radProc (hq : 0 < q) (hρ : -2 < ρ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, wr q ρ b z (radProc q ρ 0 w x B ω) = dns (-b) z B ω := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  filter_upwards [ae_fin_eq (q := q) (μ := 0) hB hBm hBc hρ hx] with ω h2
  have h3 := goodGap_gapPath hBc hρ h2.1 h2.2
  have h4 : ∀ t, nr q ρ (radProc q ρ 0 w x B ω) t = (x - (ρ+2)/2*(w+x))/Real.sqrt q - B t ω := fun t => by
    have h5 := h3.2.2.2 t
    unfold nr
    rw [radProc_W, radProc_V, ite_eq_left h2.1, ite_eq_left h2.1, ite_eq_left rfl]
    set c := cotInt (gapPath q ρ 0 x B ω) t
    rw [h5]
    field_simp
    ring
  unfold wr dns
  rw [h4, h4, hB0]
  congr 1
  ring

theorem tilt_one (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    (weight (radial q 0 (CircleWord.one w (w+x) ρ)) (wr q ρ b z)).map (fun X => X.past z) =
      (radial q (-b/Real.sqrt q) (CircleWord.one w (w+x) ρ)).map (fun X => X.past z) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hb : q * (-b/Real.sqrt q) = Real.sqrt q * -b := by
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := OneUnique.exists_goodBM
  have hR : ∀ μ, Measurable (radProc q ρ μ w x canonBM) := fun μ => OneUnique.measurable_radProc_canon hρ
  have hpa := RepDisk.measurable_pastRead z
  have hK := measurable_toCPath hBm hBc
  have hS := measurable_toCPath (measurable_drf (b := -b) (z := z) hBm) (continuous_drf hBc)
  rw [OneUnique.radial_eq_map hρ hx hB hBm hBc hB0, OneUnique.radial_eq_map hρ hx hB hBm hBc hB0,
    weight_map (measurable_radProc hBm hBc hρ) measurable_wr]
  have h1 : weight P (wr q ρ b z ∘ radProc q ρ 0 w x B) = weight P (dns (-b) z B) := by
    refine withDensity_congr_ae ?_
    filter_upwards [wr_radProc (w := w) (b := b) (z := z) hq hρ hB hBm hBc hB0 hx] with ω h
    exact congrArg ENNReal.ofReal h
  rw [h1, show radProc q ρ 0 w x B = radProc q ρ 0 w x canonBM ∘ toCPath B hBc from rfl, ← Measure.map_map (hR 0) hK, cm_drift hB hBm hBc,
    Measure.map_map (hR 0) hS, Measure.map_map hpa ((hR 0).comp hS), Measure.map_map hpa (measurable_radProc hBm hBc hρ)]
  exact Measure.map_congr ((past_drf hB hBm hBc hρ hx hb).mono fun ω h => h.symm)

theorem wr_Sh (c : ℝ) : wr q ρ b z ∘ Sh c = wr q ρ b z := by
  funext X
  have h : ∀ t, nr q ρ (Sh c X) t = nr q ρ X t - ρ/2*c/Real.sqrt q := fun t => by
    have h1 : (Sh c X).V 0 t = X.V 0 t + c := by simp [Sh]
    have h2 : (Sh c X).W t = X.W t := rfl
    unfold nr
    rw [h1, h2]; ring
  show Real.exp _ = Real.exp _
  rw [h, h]
  congr 1
  ring

theorem tilt_turns (hq : 0 < q) (hρ : -2 < ρ) {v : ℝ} {k : ℤ} (ha : (a1 w v ρ k).ordered) :
    (weight (radial q 0 (a1 w v ρ k)) (wr q ρ b z)).map (fun X => X.past z) =
      (radial q (-b/Real.sqrt q) (a1 w v ρ k)).map (fun X => X.past z) := by
  have hx := N20_1R.ordered_a1.1 ha
  have hSh := N20_1R.measurable_Sh (-(2*π*k))
  have hpa := RepDisk.measurable_pastRead z
  have hpp : (fun X : Radial => X.past z) ∘ Sh (-(2*π*k)) = shP (-(2*π*k)) ∘ fun X => X.past z := funext fun X => N20_1R.past_Sh _ X z
  have hsp := N20_1R.measurable_shP (-(2*π*k))
  rw [radial_turns hq ha, radial_turns hq ha, weight_map hSh measurable_wr, wr_Sh, Measure.map_map hpa hSh, Measure.map_map hpa hSh, hpp,
    ← Measure.map_map hsp hpa, ← Measure.map_map hsp hpa, tilt_one hq hρ hx]

/-- **The future at drift `μ` is a tilt of the future at drift zero.** -/
theorem tilt_state (hq : 0 < q) (hρ : -2 < ρ) {y : ℂ × ℝ} (hy : y.2 ∈ Icc 0 (2 * π)) (z : ℝ≥0) :
    (weight (N73_1Fin.fut q ρ 0 y) (wr q ρ (Real.sqrt q*μ) z)).map (fun X => X.past z) =
      (N73_1Fin.fut q ρ μ y).map (fun X => X.past z) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have ha : (a1 (-y.1.arg) (-y.1.arg-y.2) ρ 1).ordered := N20_1R.ordered_a1.2 (by
    push_cast
    exact ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  rw [N73_1Fin.fut_radial hq hρ hy, N73_1Fin.fut_radial hq hρ hy, neg_zero]
  have h := tilt_turns (b := Real.sqrt q*μ) (z := z) hq hρ ha
  rw [show -(Real.sqrt q*μ)/Real.sqrt q = -μ by field_simp] at h
  exact h

end IGBlueprint.Lib.N75_1Fin
