import MoT.S03A1AC

/-!
# A1a, part D: the general estimate with thick points, integrated over the base points
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {S : Set T}
  {l C L : ℝ} {δ : T → T → ℝ} {W : Fin 3 → T → Ω → ℝ}

theorem abs_mul_le_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

namespace ThickPair
variable (H : ThickPair P S l C L δ W) {m : Measure T} [IsFiniteMeasure m] (hS : ∀ᵐ t ∂m, t ∈ S)
include H hS

theorem int_bd_prod {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) :
    Integrable (fun p : T × Ω => bd c τ P W p.1 p.2) (m.prod P) := by
  have := H.prob
  rw [integrable_prod_iff (H.meas_bd c τ).aestronglyMeasurable]
  refine ⟨hS.mono fun t ht => (H.abs_bd hc le_rfl τ ht).1, ?_⟩
  refine Integrable.mono' (integrable_const (2 : ℝ))
    (H.meas_bd c τ).aestronglyMeasurable.norm.integral_prod_right' (hS.mono fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa using (H.abs_bd hc le_rfl τ ht).2

theorem int_gd_prod {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) :
    Integrable (fun p : T × Ω => gd c τ P W p.1 p.2) (m.prod P) := by
  have := H.prob
  have hsq : ∀ t ∈ S, Integrable (fun ω => gd c τ P W t ω ^ 2) P := fun t ht =>
    (H.int_gd_mul c τ ht ht).congr (Eventually.of_forall fun ω => (sq _).symm)
  have hle : ∀ x : ℝ, ‖x‖ ≤ (1 + x ^ 2) / 2 := fun x => by
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hgi : ∀ t ∈ S, Integrable (fun ω => (1 + gd c τ P W t ω ^ 2) / 2) P := fun t ht =>
    ((integrable_const 1).add (hsq t ht)).div_const 2
  have hmt : ∀ t, AEStronglyMeasurable (gd c τ P W t) P := fun t =>
    ((H.meas_gd c τ).comp measurable_prodMk_left).aestronglyMeasurable
  rw [integrable_prod_iff (H.meas_gd c τ).aestronglyMeasurable]
  refine ⟨hS.mono fun t ht => (hgi t ht).mono' (hmt t) (Eventually.of_forall fun ω => hle _), ?_⟩
  refine Integrable.mono' (integrable_const ((1 + 4 * big c C (l * L) τ) / 2))
    (H.meas_gd c τ).aestronglyMeasurable.norm.integral_prod_right' (hS.mono fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h1 : ∫ ω, ‖gd c τ P W t ω‖ ∂P ≤ ∫ ω, (1 + gd c τ P W t ω ^ 2) / 2 ∂P :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hgi t ht)
      (Eventually.of_forall fun ω => hle _)
  have h2 : ∫ ω, gd c τ P W t ω ^ 2 ∂P ≤ 4 * big c C (l * L) τ := by
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_)))
      (H.abs_cross hc τ ht ht)
    simp only; rw [abs_mul_self, sq]
  refine h1.trans ?_
  rw [integral_div, integral_add (integrable_const 1) (hsq t ht)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **The general estimate.** `θ`, `τ` are free; `thick_rate` makes the choice. -/
theorem core {c θ M : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (τ : ℝ) {f : T → ℝ}
    (hf : Measurable f) (hM : ∀ t, |f t| ≤ M) (hM0 : 0 ≤ M) :
    Integrable (fun p : T × Ω => f p.1 * wdiff c P W p.1 p.2) (m.prod P) ∧
    ∫ ω, |∫ t, f t * wdiff c P W t ω ∂m| ∂P ≤
      M * (√(cst c C * big c C (l * L) τ * ∫ p : T × T, δ p.1 p.2 ∂(m.prod m)) +
        2 * Real.exp (-θ * (τ - c * (l * L + C)) + θ ^ 2 * (l * L + C) / 2) * m.real univ) := by
  have := H.prob
  have hG := H.int_gd_prod hS hc τ
  have hB := H.int_bd_prod hS hc τ
  have hfs : AEStronglyMeasurable (fun p : T × Ω => f p.1) (m.prod P) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  have hfb : ∀ᵐ p ∂(m.prod P), ‖f p.1‖ ≤ M := Eventually.of_forall fun p => hM _
  have hfG : Integrable (fun p : T × Ω => f p.1 * gd c τ P W p.1 p.2) (m.prod P) := hG.bdd_mul hfs hfb
  have hfB : Integrable (fun p : T × Ω => f p.1 * bd c τ P W p.1 p.2) (m.prod P) := hB.bdd_mul hfs hfb
  have hsum : ∀ t ω, f t * wdiff c P W t ω = f t * gd c τ P W t ω + f t * bd c τ P W t ω :=
    fun t ω => by rw [← mul_add, gd_add_bd]
  refine ⟨(hfG.add hfB).congr (Eventually.of_forall fun p => (hsum _ _).symm), ?_⟩
  set A : Ω → ℝ := fun ω => ∫ t, f t * gd c τ P W t ω ∂m with hA
  set B : Ω → ℝ := fun ω => ∫ t, f t * bd c τ P W t ω ∂m with hBd
  set E := 2 * Real.exp (-θ * (τ - c * (l * L + C)) + θ ^ 2 * (l * L + C) / 2) with hE
  set D := cst c C * big c C (l * L) τ with hD
  set J := ∫ p : T × T, δ p.1 p.2 ∂(m.prod m) with hJ
  have hD0 : 0 ≤ D := mul_nonneg (by unfold cst; positivity) (big_pos _ _ _ _).le
  have hAi : Integrable A P := hfG.integral_prod_right
  have hBi : Integrable B P := hfB.integral_prod_right
  have hsplit : ∀ᵐ ω ∂P, ∫ t, f t * wdiff c P W t ω ∂m = A ω + B ω := by
    filter_upwards [hfG.prod_left_ae, hfB.prod_left_ae] with ω h1 h2
    rw [hA, hBd]; simp only
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun t => hsum t ω)
  -- off the good event
  have hBb : ∫ ω, |B ω| ∂P ≤ M * (E * m.real univ) := by
    have hBa : Integrable (fun p : T × Ω => |bd c τ P W p.1 p.2|) (m.prod P) := hB.abs
    calc ∫ ω, |B ω| ∂P ≤ ∫ ω, M * ∫ t, |bd c τ P W t ω| ∂m ∂P := by
          refine integral_mono_ae hBi.abs (hBa.integral_prod_right.const_mul M) ?_
          filter_upwards [hBa.prod_left_ae] with ω h1
          rw [← integral_const_mul]
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (Eventually.of_forall fun _ => abs_nonneg _) (h1.const_mul M)
            (Eventually.of_forall fun t => ?_))
          change |f t * bd c τ P W t ω| ≤ M * |bd c τ P W t ω|
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
      _ = M * ∫ t, ∫ ω, |bd c τ P W t ω| ∂P ∂m := by
          rw [integral_const_mul, ← integral_integral_swap hBa]
      _ ≤ M * (E * m.real univ) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          refine (integral_mono_ae hBa.integral_prod_left (integrable_const E)
            (hS.mono fun t ht => (H.abs_bd hc hθ τ ht).2)).trans (le_of_eq ?_)
          rw [integral_const, smul_eq_mul, mul_comm]
  -- on the good event
  have hSS : ∀ᵐ p ∂(m.prod m), p.1 ∈ S ∧ p.2 ∈ S :=
    (Measure.quasiMeasurePreserving_fst.ae hS).and (Measure.quasiMeasurePreserving_snd.ae hS)
  have hδi : Integrable (fun p : T × T => δ p.1 p.2) (m.prod m) :=
    (integrable_const (1 : ℝ)).mono' H.δ_meas.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.δ_nonneg _ _)]; exact H.δ_le _ _)
  set F : (T × T) × Ω → ℝ := fun q => (f q.1.1 * gd c τ P W q.1.1 q.2) * (f q.1.2 * gd c τ P W q.1.2 q.2)
    with hF
  have hFm : Measurable F :=
    ((hf.comp (measurable_fst.comp measurable_fst)).mul ((H.meas_gd c τ).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
    ((hf.comp (measurable_snd.comp measurable_fst)).mul ((H.meas_gd c τ).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hFe : ∀ (p : T × T) (ω : Ω), F (p, ω) =
      f p.1 * f p.2 * (gd c τ P W p.1 ω * gd c τ P W p.2 ω) := fun p ω => by simp only [hF]; ring
  have hff : ∀ p : T × T, |f p.1 * f p.2| ≤ M ^ 2 := fun p => by
    rw [abs_mul, sq]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0
  have hFi : Integrable F ((m.prod m).prod P) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨hSS.mono fun p hp => ?_, ?_⟩
    · simp_rw [hFe]; exact (H.int_gd_mul c τ hp.1 hp.2).const_mul _
    · refine Integrable.mono' (integrable_const (M ^ 2 * (4 * big c C (l * L) τ)))
        hFm.aestronglyMeasurable.norm.integral_prod_right' (hSS.mono fun p hp => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [hFe, Real.norm_eq_abs, abs_mul (f p.1 * f p.2)]
      rw [integral_const_mul]
      exact mul_le_mul (hff p) (H.abs_cross hc τ hp.1 hp.2)
        (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
  have hA2 : ∀ ω, A ω ^ 2 = ∫ p, F (p, ω) ∂(m.prod m) := fun ω => by
    rw [sq, hA]
    exact (integral_prod_mul (fun t => f t * gd c τ P W t ω) (fun t => f t * gd c τ P W t ω)).symm
  have hA2i : Integrable (fun ω => A ω ^ 2) P :=
    hFi.integral_prod_right.congr (Eventually.of_forall fun ω => (hA2 ω).symm)
  have hcr : ∀ p : T × T, p.1 ∈ S ∧ p.2 ∈ S → |∫ ω, gd c τ P W p.1 ω * gd c τ P W p.2 ω ∂P| ≤ D * δ p.1 p.2 :=
    fun p hp => H.cross hc hC τ hp.1 hp.2
  have hA2b : ∫ ω, A ω ^ 2 ∂P ≤ M ^ 2 * (D * J) := by
    calc ∫ ω, A ω ^ 2 ∂P = ∫ p, ∫ ω, F (p, ω) ∂P ∂(m.prod m) := by
          rw [integral_congr_ae (Eventually.of_forall hA2)]
          exact (integral_integral_swap hFi).symm
      _ ≤ ∫ p : T × T, M ^ 2 * (D * δ p.1 p.2) ∂(m.prod m) := by
          refine integral_mono_ae hFi.integral_prod_left ((hδi.const_mul D).const_mul _)
            (hSS.mono fun p hp => ?_)
          simp_rw [hFe]
          rw [integral_const_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hff p) (hcr p hp) (abs_nonneg _) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hAb : ∫ ω, |A ω| ∂P ≤ M * √(D * J) := by
    have hL2 : MemLp (fun ω => |A ω|) 2 P :=
      ((memLp_two_iff_integrable_sq hAi.aestronglyMeasurable).2 hA2i).abs
    have hv := variance_nonneg (fun ω => |A ω|) P
    rw [variance_eq_sub hL2] at hv
    have h2 : ∫ ω, ((fun ω => |A ω|) ^ 2) ω ∂P = ∫ ω, A ω ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp)
    rw [h2] at hv
    have h3 : (∫ ω, |A ω| ∂P) ^ 2 ≤ M ^ 2 * (D * J) := by linarith
    refine (Real.le_sqrt_of_sq_le h3).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
  calc ∫ ω, |∫ t, f t * wdiff c P W t ω ∂m| ∂P ≤ ∫ ω, (|A ω| + |B ω|) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hAi.abs.add hBi.abs)
          (hsplit.mono fun ω hω => by beta_reduce; rw [hω]; exact abs_add_le _ _)
    _ = ∫ ω, |A ω| ∂P + ∫ ω, |B ω| ∂P := integral_add hAi.abs hBi.abs
    _ ≤ M * √(D * J) + M * (E * m.real univ) := add_le_add hAb hBb
    _ = _ := by ring

end ThickPair

end MoT.S03A1A
