import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinProc

/-! # Node 81.3: Gaussian regression and the wrapped normal law

`regress`: the product of the densities of two independent normal variables is the density of the sum times the conditional density. `unif_bound`: a normal
variable with large variance, read on the circle, is uniform up to a small error in total variation, uniformly in its mean. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0

/-- **Regression** for the densities of two independent normal variables and their sum. -/
theorem regress (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (x y : ℝ) :
    gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ (y - x) =
      gaussianPDFReal (m₁ + m₂) (v₁ + v₂) y * gaussianPDFReal (m₁ + v₁/(v₁+v₂)*(y - m₁ - m₂)) (v₁*v₂/(v₁+v₂)) x := by
  have p₁ : (0 : ℝ) < v₁ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₁)
  have p₂ : (0 : ℝ) < v₂ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₂)
  have hπ := Real.pi_pos
  unfold gaussianPDFReal
  push_cast
  have hr : ∀ a b c d : ℝ, a⁻¹ * b * (c⁻¹ * d) = (a*c)⁻¹ * (b*d) := fun a b c d => by rw [mul_inv]; ring
  rw [hr, hr, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 1
  · congr 2
    field_simp
  · congr 1
    field_simp
    ring

/-- A normal law moved by `h`, tested against a function with values in `[0,1]`. -/
theorem shift_bound (M h : ℝ) {V : ℝ≥0} (hV : V ≠ 0) {ψ : ℝ → ℝ} (hψ : Measurable ψ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1) :
    |(∫ x, ψ x ∂gaussianReal (M + h) V) - ∫ x, ψ x ∂gaussianReal M V| ≤ Real.sqrt (Real.exp (h^2/V) - 1) := by
  have pV : (0 : ℝ) < V := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hV)
  set N := gaussianReal M V
  let r : ℝ → ℝ := fun x => Real.exp (h/V * x) * Real.exp (-(h*M/V) - h^2/(2*V))
  have hr : Measurable r := by fun_prop
  have hpdf : ∀ x, gaussianPDFReal (M+h) V x = gaussianPDFReal M V x * r x := fun x => by
    simp only [gaussianPDFReal, r, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hexp : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) N := fun t => integrable_exp_mul_gaussianReal t
  have hmgf : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂N = Real.exp (M*t + V*t^2/2) := fun t => by
    have := mgf_gaussianReal (p := N) (X := id) (μ := M) (v := V) (by simp [N]) t
    simpa [mgf] using this
  have hri : Integrable r N := (hexp _).mul_const _
  have hr2 : ∀ x, r x ^ 2 = Real.exp (2*h/V * x) * Real.exp (-(2*h*M/V) - h^2/V) := fun x => by
    simp only [r, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    field_simp
    push_cast
    ring
  have hr2i : Integrable (fun x => r x ^ 2) N := by
    simp only [hr2]; exact (hexp _).mul_const _
  have hI1 : ∫ x, r x ∂N = 1 := by
    simp only [r]
    rw [integral_mul_const, hmgf, ← Real.exp_add, Real.exp_eq_one_iff]
    field_simp
    ring
  have hI2 : ∫ x, r x ^ 2 ∂N = Real.exp (h^2/V) := by
    simp only [hr2]
    rw [integral_mul_const, hmgf, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hψi : Integrable ψ N := Integrable.of_bound hψ.aestronglyMeasurable 1 (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hψr : Integrable (fun x => ψ x * r x) N := hri.bdd_mul hψ.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hshift : ∫ x, ψ x ∂gaussianReal (M + h) V = ∫ x, ψ x * r x ∂N := by
    rw [integral_gaussianReal_eq_integral_smul hV, integral_gaussianReal_eq_integral_smul hV]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hpdf, smul_eq_mul]; ring
  rw [hshift, ← integral_sub hψr hψi]
  have habs : Integrable (fun x => |r x - 1|) N := (hri.sub (integrable_const 1)).abs
  have hsq : ∀ x, |r x - 1| ^ 2 = r x ^ 2 - 2 * r x + 1 := fun x => by rw [sq_abs]; ring
  have hsqi : Integrable (fun x => |r x - 1| ^ 2) N := by
    simp only [hsq]
    exact (hr2i.sub (hri.const_mul 2)).add (integrable_const 1)
  have hsqI : ∫ x, |r x - 1| ^ 2 ∂N = Real.exp (h^2/V) - 1 := by
    simp only [hsq]
    have e1 : ∫ x, (r x ^ 2 - 2 * r x + 1) ∂N = (∫ x, (r x ^ 2 - 2 * r x) ∂N) + ∫ _x, (1 : ℝ) ∂N :=
      integral_add (hr2i.sub (hri.const_mul 2)) (integrable_const 1)
    have e2 : ∫ x, (r x ^ 2 - 2 * r x) ∂N = (∫ x, r x ^ 2 ∂N) - ∫ x, 2 * r x ∂N := integral_sub hr2i (hri.const_mul 2)
    rw [e1, e2, integral_const_mul, hI1, hI2]
    simp; ring
  calc |∫ x, (ψ x * r x - ψ x) ∂N| ≤ ∫ x, |ψ x * r x - ψ x| ∂N := abs_integral_le_integral_abs
    _ ≤ ∫ x, |r x - 1| ∂N := by
        refine integral_mono (hψr.sub hψi).abs habs fun x => ?_
        show |ψ x * r x - ψ x| ≤ |r x - 1|
        rw [show ψ x * r x - ψ x = ψ x * (r x - 1) by ring, abs_mul, abs_of_nonneg (h0 x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (h1 x)
    _ ≤ Real.sqrt (Real.exp (h^2/V) - 1) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hsqI]
        set A := ∫ x, |r x - 1| ∂N
        have hv : 0 ≤ ∫ x, (|r x - 1| - A) ^ 2 ∂N := integral_nonneg fun x => sq_nonneg _
        have he : ∀ x, (|r x - 1| - A) ^ 2 = |r x - 1| ^ 2 - 2 * A * |r x - 1| + A ^ 2 := fun x => by ring
        simp only [he] at hv
        have e1 : ∫ x, (|r x - 1| ^ 2 - 2 * A * |r x - 1| + A ^ 2) ∂N = (∫ x, (|r x - 1| ^ 2 - 2 * A * |r x - 1|) ∂N) + ∫ _x, A ^ 2 ∂N :=
          integral_add (hsqi.sub (habs.const_mul _)) (integrable_const _)
        have e2 : ∫ x, (|r x - 1| ^ 2 - 2 * A * |r x - 1|) ∂N = (∫ x, |r x - 1| ^ 2 ∂N) - ∫ x, 2 * A * |r x - 1| ∂N :=
          integral_sub hsqi (habs.const_mul _)
        rw [e1, e2, integral_const_mul] at hv
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hv
        change 0 ≤ _ - 2 * A * A + A ^ 2 at hv
        nlinarith

/-- The uniform angle on one turn. -/
def turnLaw : Measure ℝ := normalize (volume.restrict (Ico (0 : ℝ) fullTurn))

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem turn_univ : (volume.restrict (Ico (0 : ℝ) fullTurn)) univ = ENNReal.ofReal fullTurn := by
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]

instance : IsProbabilityMeasure turnLaw := by
  refine ⟨?_⟩
  unfold turnLaw normalize
  rw [Measure.smul_apply, turn_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 fullTurn_pos).ne' ENNReal.ofReal_ne_top

theorem turn_mem : ∀ᵐ h ∂turnLaw, h ∈ Ico (0 : ℝ) fullTurn := by
  unfold turnLaw normalize
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ico) _

theorem uniform_eq : uniformPhase = turnLaw.map cis := rfl

/-- The uniform phase is invariant under rotations. -/
theorem uniform_rot (a : ℝ) : uniformPhase.map (fun z => cis a * z) = uniformPhase := by
  have hm : Measurable fun z : ℂ => cis a * z := measurable_const.mul measurable_id
  conv_lhs => rw [← circleAngleLaw_map_phase]
  rw [Measure.map_map hm measurable_circlePhase]
  have : (fun z : ℂ => cis a * z) ∘ N20_0.circlePhase = N20_0.circlePhase ∘ fun p => p + (a : AddCircle fullTurn) := by
    funext p
    show cis a * N20_0.circlePhase p = N20_0.circlePhase (p + a)
    rw [← phaseAngle_coe p, ← AddCircle.coe_add, circlePhase_coe, circlePhase_coe, cis_add, mul_comm]
  have hs : Measurable fun p : AddCircle fullTurn => p + (a : AddCircle fullTurn) := measurable_id.add_const _
  rw [this, ← Measure.map_map measurable_circlePhase hs, circleAngleLaw_shift, circleAngleLaw_map_phase]

/-- The error of the wrapped normal law. -/
def wrapErr (V : ℝ) : ℝ := Real.sqrt (Real.exp (fullTurn^2/V) - 1)

/-- **A normal variable with large variance is almost uniform on the circle.** -/
theorem unif_bound (M : ℝ) {V : ℝ≥0} (hV : V ≠ 0) {φ : ℂ → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    |(∫ a, φ (cis a) ∂gaussianReal M V) - ∫ z, φ z ∂uniformPhase| ≤ wrapErr V := by
  have hcis := N73_1Fin.measurable_cis
  have pV : (0 : ℝ) < V := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hV)
  set N := gaussianReal M V
  set I := ∫ a, φ (cis a) ∂N
  have hrot : ∀ a, ∫ h, φ (cis (a + h)) ∂turnLaw = ∫ z, φ z ∂uniformPhase := fun a => by
    conv_rhs => rw [← uniform_rot a]
    have hm : Measurable fun z : ℂ => cis a * z := by fun_prop
    have hm' : Measurable fun z : ℂ => φ (cis a * z) := hφ.comp hm
    rw [integral_map hm.aemeasurable hφ.aestronglyMeasurable, uniform_eq, integral_map hcis.aemeasurable hm'.aestronglyMeasurable]
    simp only [cis_add]
  have hbd : ∀ x, ‖φ x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x
  have hjm : Measurable fun x : ℝ × ℝ => φ (cis (x.1 + x.2)) := hφ.comp (hcis.comp (measurable_fst.add measurable_snd))
  have hji : Integrable (fun x : ℝ × ℝ => φ (cis (x.1 + x.2))) (N.prod turnLaw) :=
    Integrable.of_bound hjm.aestronglyMeasurable 1 (ae_of_all _ fun x => hbd _)
  have hU : ∫ z, φ z ∂uniformPhase = ∫ h, ∫ a, φ (cis (a + h)) ∂N ∂turnLaw := by
    rw [← integral_integral_swap (f := fun a h => φ (cis (a + h))) hji]
    simp only [hrot, integral_const, probReal_univ, one_smul]
  have hinner : ∀ h : ℝ, ∫ a, φ (cis (a + h)) ∂N = ∫ a, φ (cis a) ∂gaussianReal (M + h) V := fun h => by
    have hm : Measurable fun a : ℝ => φ (cis a) := hφ.comp hcis
    rw [← gaussianReal_map_add_const, integral_map (by fun_prop) hm.aestronglyMeasurable]
  have hJ : Integrable (fun h => ∫ a, φ (cis (a + h)) ∂N) turnLaw := hji.integral_prod_right
  have hI : I = ∫ _h, I ∂turnLaw := by rw [integral_const, probReal_univ, one_smul]
  rw [abs_sub_comm, hU, hI, ← integral_sub hJ (integrable_const _)]
  have hfin : ∀ᵐ h ∂turnLaw, ‖(∫ a, φ (cis (a + h)) ∂N) - I‖ ≤ wrapErr V := by
    filter_upwards [turn_mem] with h hh
    rw [hinner, Real.norm_eq_abs]
    refine (shift_bound M h hV (hφ.comp hcis) (fun x => h0 _) fun x => h1 _).trans ?_
    unfold wrapErr
    refine Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.2 ?_) _)
    gcongr
    · exact hh.1
    · exact hh.2.le
  have h := norm_integral_le_of_norm_le_const hfin
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem wrapErr_tendsto {V : ℕ → ℝ} (h : Tendsto V atTop atTop) : Tendsto (fun n => wrapErr (V n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => fullTurn^2/V n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  have h2 : Continuous fun x : ℝ => Real.sqrt (Real.exp x - 1) := by fun_prop
  simpa [wrapErr, Function.comp_def] using (h2.tendsto 0).comp h1

/-- **Scheffé** for densities on a probability space. -/
theorem scheffe {𝕀 : Type} [MeasurableSpace 𝕀] {L : Measure 𝕀} [IsProbabilityMeasure L] {r : ℕ → 𝕀 → ℝ} (hr : ∀ n, Measurable (r n))
    (h0 : ∀ n x, 0 ≤ r n x) (hi : ∀ n, Integrable (r n) L) (h1 : ∀ n, ∫ x, r n x ∂L = 1) (hl : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, |r n x - 1| ∂L) atTop (𝓝 0) := by
  have hc : Continuous fun y : ℝ => max (1 - y) 0 := by fun_prop
  have hlim : Tendsto (fun n => ∫ x, max (1 - r n x) 0 ∂L) atTop (𝓝 (∫ _x, (0 : ℝ) ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hc.measurable.comp (hr n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by have := h0 n x; linarith) zero_le_one
    · have := (hc.tendsto 1).comp (hl x)
      simpa [Function.comp_def] using this
  have he : ∀ n, ∫ x, |r n x - 1| ∂L = 2 * ∫ x, max (1 - r n x) 0 ∂L := fun n => by
    have hm : Integrable (fun x => max (1 - r n x) 0) L := Integrable.of_bound (hc.measurable.comp (hr n)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by have := h0 n x; linarith) zero_le_one)
    have e1 : ∀ x, |r n x - 1| = 2 * max (1 - r n x) 0 + (r n x - 1) := fun x => by
      rcases le_total (r n x) 1 with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    have e2 : ∫ x, (2 * max (1 - r n x) 0 + (r n x - 1)) ∂L = (∫ x, 2 * max (1 - r n x) 0 ∂L) + ∫ x, (r n x - 1) ∂L :=
      integral_add (hm.const_mul 2) ((hi n).sub (integrable_const 1))
    have e3 : ∫ x, (r n x - 1) ∂L = 0 := by
      rw [integral_sub (hi n) (integrable_const 1), h1]; simp
    simp only [e1]
    rw [e2, e3, add_zero, integral_const_mul]
  simp only [he]
  simpa using hlim.const_mul 2

end IGBlueprint.Lib.N81_3Fin
