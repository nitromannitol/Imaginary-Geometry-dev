import MoT.S03A9BC
import MoT.S03A9BD

/-!
# A9b, part E: small balls against the central ball of a reference field

`Dat`: the approximants of `h` are Wick exponentials up to constants on the compact set `K`, and they converge vaguely to `M`.
`ball_bound`: `E M(B_r(z))^{-p} ≤ C r^{-D} E M'(B_{1/2}(0))^{-p}` for the reference `M'`, uniformly in `z` and `r`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.S03A1A MoT.S03A2 MoT.S03A5

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]

/-- What is used of a field `h` with the limit measure `M`, on the compact set `K`. -/
def Dat (S : Sch X) (ν : Measure X) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {U : Window} (h : Ω → Fld U) (M : Ω → Measure X)
    (K : Set X) (b : ℝ) : Prop :=
  ∃ (Y : ℝ × X → Ω → ℝ) (s₀ C : ℝ) (A : Set X) (m : Ω → ℕ → Measure X), Wck S P h Y K s₀ b C ∧ IsCompact K ∧ K ⊆ A ∧
    (∀ ω, Rep S ν (h ω) A (m ω)) ∧ (∀ ω, LocFin A (m ω)) ∧ ∀ᵐ ω ∂P, Vg A (m ω) (M ω)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ b C : ℝ}

/-- The uniform probability measure on the scales of number `j` and the ball `B_{1/2}(0)`. -/
def mm (ν : Measure X) (j : ℕ) : Measure (ℝ × X) := (kap j).prod ((ν (Metric.ball 0 (1 / 2)))⁻¹ • ν.restrict (Metric.ball 0 (1 / 2)))

theorem ball_pos : ν (Metric.ball (0 : X) (1 / 2)) ≠ 0 := (Metric.measure_ball_pos ν 0 (by norm_num)).ne'
theorem ball_fin : ν (Metric.ball (0 : X) (1 / 2)) ≠ ⊤ := measure_ball_lt_top.ne

instance unif_prob : IsProbabilityMeasure ((ν (Metric.ball (0 : X) (1 / 2)))⁻¹ • ν.restrict (Metric.ball (0 : X) (1 / 2))) :=
  ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]; exact ENNReal.inv_mul_cancel ball_pos ball_fin⟩

instance mm_prob (j : ℕ) : IsProbabilityMeasure (mm ν j) := by unfold mm; infer_instance

theorem mm_ae {s₁ : ℝ} {j : ℕ} (hj : s₁ ≤ 2 ^ j) : ∀ᵐ i ∂mm ν j, i ∈ Ici s₁ ×ˢ Metric.ball (0 : X) (1 / 2) := by
  have h1 : ∀ᵐ i ∂mm ν j, (2 : ℝ) ^ j ≤ i.1 := Measure.quasiMeasurePreserving_fst.ae (kap_ae j)
  have h2 : ∀ᵐ i ∂mm ν j, i.2 ∈ Metric.ball (0 : X) (1 / 2) :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _)
  filter_upwards [h1, h2] with i a b using ⟨hj.trans a, b⟩

/-- The field `Y` seen from the ball `B_r(z)`. -/
def shf (Y : ℝ × X → Ω → ℝ) (z : X) (r : ℝ) (i : ℝ × X) : Ω → ℝ := Y (i.1, z + r • i.2)

theorem meas_shf (H : TwoLog P Y K s₀ b C) (z : X) (r : ℝ) : Measurable fun q : (ℝ × X) × Ω => wk (shf Y z r) P q.1 q.2 := by
  have : Measurable fun q : (ℝ × X) × Ω => (((q.1.1, z + r • q.1.2) : ℝ × X), q.2) := by fun_prop
  exact H.meas_wk.comp this

/-- The mass of a small ball as an average over the reference ball. -/
theorem Wm_eq (H : TwoLog P Y K s₀ b C) (z : X) {r : ℝ} (hr : 0 < r) (j : ℕ) (ω : Ω) :
    Wm Y P ν j (Metric.ball z (r * (1 / 2))) ω =
      ENNReal.ofReal (r ^ Module.finrank ℝ X) * ν (Metric.ball (0 : X) (1 / 2)) * ∫⁻ i, wk (shf Y z r) P i ω ∂mm ν j := by
  have m1 : Measurable fun q : X × ℝ => wk Y P (q.2, q.1) ω := by
    have : Measurable fun q : X × ℝ => (((q.2, q.1) : ℝ × X), ω) := by fun_prop
    exact H.meas_wk.comp this
  have m2 : Measurable fun i : ℝ × X => wk (shf Y z r) P i ω := (meas_shf H z r).comp (measurable_id.prodMk measurable_const)
  unfold Wm mm
  rw [lint_homothety m1.lintegral_prod_right' z hr, lintegral_prod_symm _ m2.aemeasurable, lintegral_smul_measure, smul_eq_mul, mul_assoc,
    ← mul_assoc (ν _), ENNReal.mul_inv_cancel ball_pos ball_fin, one_mul]
  rfl

theorem shf_one (Y : ℝ × X → Ω → ℝ) : shf Y 0 1 = Y := by funext i; simp [shf]

variable {S : Sch X} {U U' : Window} {h : Ω → Fld U} {M : Ω → Measure X} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {h' : Ω' → Fld U'} {M' : Ω' → Measure X} {p : ℝ}

/-- **Small balls against the reference.** -/
theorem ball_bound (hp : 0 < p) (H : Dat S ν P h M K b) (H' : Dat S ν P' h' M' (Metric.closedBall 0 (1 / 2)) b) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ ∀ z r, 0 < r → r ≤ 1 → Metric.closedBall z r ⊆ K →
      ∫⁻ ω, M ω (Metric.ball z r) ^ (-p) ∂P ≤
        ENNReal.ofReal (C₀ * r ^ (-D)) * ∫⁻ ω, M' ω (Metric.ball 0 (1 / 2)) ^ (-p) ∂P' := by
  obtain ⟨Y, s₀, C, A, m, W, hK, hKA, R, F, V⟩ := H
  obtain ⟨Y', s₀', C', A', m', W', hK', hKA', R', F', V'⟩ := H'
  set d := Module.finrank ℝ X
  set G := Metric.ball (0 : X) (1 / 2)
  have hGK : G ⊆ Metric.closedBall 0 (1 / 2) := Metric.ball_subset_closedBall
  refine ⟨Real.exp (p * C + p * (p + 1) * (C + C') / 2 + p * C'), d * p + p * (p + 1) * b / 2, (Real.exp_pos _).le, ?_⟩
  intro z r hr hr1 hzK
  have iP' : IsProbabilityMeasure P' := W'.gauss.isProbabilityMeasure
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have hbl : 0 ≤ b * -Real.log r := mul_nonneg W.b0 (by linarith)
  set c : ℝ≥0 := ⟨b * -Real.log r + C + C', by linarith [W.C0, W'.C0]⟩ with hc
  have cv : (c : ℝ) = b * -Real.log r + C + C' := rfl
  set J : ℕ → Ω → ℝ≥0∞ := fun j ω => ∫⁻ i, wk (shf Y z r) P i ω ∂mm ν j
  set J' : ℕ → Ω' → ℝ≥0∞ := fun j ω => ∫⁻ i, wk Y' P' i ω ∂mm ν j
  have mJ : ∀ j, Measurable (J j) := fun j => (meas_shf W.toTwoLog z r).lintegral_prod_left'
  have mJ' : ∀ j, Measurable (J' j) := fun j => W'.meas_wk.lintegral_prod_left'
  have hB : Metric.ball z (r * (1 / 2)) ⊆ Metric.closedBall z (r / 2) := by
    rw [mul_one_div]; exact Metric.ball_subset_closedBall
  have hB1 : Metric.closedBall z (r / 2) ⊆ Metric.closedBall z r := Metric.closedBall_subset_closedBall (by linarith)
  set k := Real.log (ν G).toReal
  have hk : ν G = ex k := by
    unfold ex; rw [Real.exp_log (ENNReal.toReal_pos ball_pos ball_fin), ENNReal.ofReal_toReal ball_fin]
  have hrd : ENNReal.ofReal (r ^ d) = ex (d * Real.log r) := by
    unfold ex; rw [mul_comm, Real.exp_mul, Real.exp_log hr, Real.rpow_natCast]
  have large : ∀ s : ℝ, ∀ᶠ j : ℕ in atTop, s ≤ 2 ^ j := fun s => (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s
  set α := ex (-C) * (ENNReal.ofReal (r ^ d) * ν G) with hα
  set β := ex C' * ν G with hβ
  have eα : α = ex (-C + (d * Real.log r + k)) := by rw [hα, hrd, hk, ← ex_add, ← ex_add]
  have eβ : β = ex (C' + k) := by rw [hβ, hk, ← ex_add]
  have main := limit_step (P := P) (P' := P') (J := J) (J' := J') (c := c) hp mJ mJ' (α := α) (β := β) (eα ▸ ex_ne_zero _)
    (eα ▸ ex_ne_top _) (eβ ▸ ex_ne_zero _) (eβ ▸ ex_ne_top _) (M := fun ω => M ω (Metric.ball z r)) (M' := fun ω => M' ω G) ?_ ?_ ?_
  · refine main.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, eα, eβ, ex_rpow, ex_rpow, ← ex_add, ← ex_add]
    congr 1
    unfold ex
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add, cv]
    congr 2; ring
  · filter_upwards [V] with ω hω
    refine le_trans ?_ (vg_closed hω (F ω) hr ((Metric.ball_subset_closedBall.trans hzK).trans hKA))
    refine limsup_le_limsup ?_
    filter_upwards [large s₀] with j hj
    have h1 := (W.mass hK hKA hj (R ω) Metric.isOpen_ball.measurableSet ((hB.trans hB1).trans hzK)).1
    rw [Wm_eq W.toTwoLog z hr, ← mul_assoc] at h1
    exact h1.trans (measure_mono hB)
  · filter_upwards [V'] with ω hω
    refine (vg_open hω Metric.isOpen_ball (hK'.of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      (Metric.closure_ball_subset_closedBall.trans hKA')).trans (liminf_le_liminf ?_)
    filter_upwards [large s₀'] with j hj
    have h1 := (W'.mass hK' hKA' hj (R' ω) Metric.isOpen_ball.measurableSet hGK).2
    have h2 := Wm_eq (ν := ν) W'.toTwoLog 0 one_pos j ω
    rw [one_mul, one_pow, ENNReal.ofReal_one, one_mul, shf_one] at h2
    rw [h2, ← mul_assoc] at h1
    exact h1
  · intro δ hδ
    filter_upwards [large (max s₀ s₀')] with j hj
    have gX : IsGaussianProcess (shf Y z r) P := W.gauss.comp_right fun i : ℝ × X => (i.1, z + r • i.2)
    refine kahane_int hp hδ gX W'.gauss (fun i => W.cent _) W'.cent (meas_shf W.toTwoLog z r) W'.meas_wk c (mm_ae hj) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', u⟩ ⟨hs', hu⟩
    have hin : ∀ t ∈ G, z + r • t ∈ K := fun t ht => hzK (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have := (mem_ball_zero_iff.1 ht).le
      nlinarith)
    have a1 := (abs_le.1 (W.cov s ((le_max_left _ _).trans hs) s' ((le_max_left _ _).trans hs') _ (hin t ht) _ (hin u hu))).2
    have a2 := (abs_le.1 (W'.cov s ((le_max_right _ _).trans hs) s' ((le_max_right _ _).trans hs') t (hGK ht) u (hGK hu))).1
    have e : dist (z + r • t) (z + r • u) = r * dist t u := by
      rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]
    rw [e] at a1
    have a3 := mul_le_mul_of_nonneg_left (cutl_scale hr hr1 (min s s') (dist_nonneg (x := t) (y := u))) W.b0
    rw [mul_add] at a3
    have e2 : covK (shf Y z r) P (s, t) (s', u) = covK Y P (s, z + r • t) (s', z + r • u) := rfl
    rw [e2, cv]
    linarith

end MoT.S03A9B
