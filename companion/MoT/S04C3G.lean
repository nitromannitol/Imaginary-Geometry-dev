import MoT.S04C3C
import MoT.S04C3F

/-!
# 4.C3o, part G: moments of high order, for a log-correlated Gaussian process (abstract)

`Mom q`: `E (∫_A :e^Y: dν)^q ≤ C e^{-(d q + (b/2) q (1-q)) ρ}` for all sets `A` of diameter `2 e^{-ρ}`, at all scales. One point is integrated first; the
tilt adds the covariance with this point to the exponent; the annuli are summed with geometric weights. This leads from the order `q` to `q + 1` as long
as `b (q+1) < 2 d`; the orders in `[1,2)` are those of `S03A5B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S04C3

open MoT.S03A5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [MeasurableSpace X]
  {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ b C d c : ℝ} {ν : Measure X}

/-- Moments of order `q` of all small sets, at all scales. -/
def Mom (P : Measure Ω) (Y : ℝ × X → Ω → ℝ) (K : Set X) (ν : Measure X) (s₀ b d q : ℝ) : Prop :=
  ∃ (C' : ℝ≥0∞) (T : ℝ), C' < ⊤ ∧ s₀ ≤ T ∧ ∀ ρ, T ≤ ρ → ∀ s, s₀ ≤ s → ∀ A ⊆ K, MeasurableSet A →
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 2 * Real.exp (-ρ)) →
    ∫⁻ ω, (∫⁻ x in A, wk Y P (s, x) ω ∂ν) ^ q ∂P ≤ C' * ex (-(expo b d q * ρ))

theorem two_exp (ρ : ℝ) : 2 * Real.exp (-ρ) = Real.exp (-(ρ - Real.log 2)) := by
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]

theorem ex_lt (x : ℝ) : ex x < ⊤ := (ex_ne_top x).lt_top

/-- The volume of a small set. -/
theorem vol (hc : 0 ≤ c) (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) {A : Set X} {σ : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ Real.exp (-σ)) : ν A ≤ ENNReal.ofReal c * ex (-(d * σ)) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · refine (measure_mono fun y hy => Metric.mem_closedBall.2 (hA y hy x hx)).trans ((hν x _ (Real.exp_pos _)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul hc, ← Real.exp_mul]
    unfold ex; congr 3; ring

section
variable (H : LF P Y K s₀ b C)
include H

/-- One point first. -/
theorem first [SFinite ν] (A : Set X) (s : ℝ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (∫⁻ x in A, wk Y P (s, x) ω ∂ν) ^ (1 + p) ∂P =
      ∫⁻ x in A, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ∂ν := by
  have hP := H.prob
  have mF : Measurable fun ω => ∫⁻ y in A, wk Y P (s, y) ω ∂ν := (H.meas_wk_s s).lintegral_prod_right'
  rw [← lintegral_lintegral_swap ((H.meas_wk_s s).mul ((mF.pow_const p).comp measurable_fst)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  have m1 : Measurable fun x => wk Y P (s, x) ω := (H.meas_wk_s s).comp measurable_prodMk_left
  show _ = ∫⁻ x in A, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂ν
  rw [lintegral_mul_const _ m1, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp.le, ENNReal.rpow_one]

/-- The tilt for the values at one scale. -/
theorem tilt_set {A : Set X} (hA : MeasurableSet A) (hfin : ν A < ⊤) {s : ℝ} {x : X} {p L : ℝ} (hp : 0 < p)
    (hL : ∀ y ∈ A, covK Y P (s, y) (s, x) ≤ L) :
    ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤ ex (L * p) * ∫⁻ ω, (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P := by
  have : IsFiniteMeasure (ν.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact tilt_le (Y := fun y => Y (s, y)) (H.gauss.comp_right fun y => (s, y)) (fun y => H.cent _)
    (H.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) x (ν.restrict A) hp
    (ae_restrict_of_forall_mem hA hL)

variable [BorelSpace X] [SecondCountableTopology X] [SFinite ν]

theorem mom_one (hc : 0 ≤ c) (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) : Mom P Y K ν s₀ b d 1 := by
  refine ⟨ENNReal.ofReal c * ex (d * Real.log 2), s₀, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ex_lt _), le_rfl, fun ρ _ s _ A hAK hA hAd => ?_⟩
  have hP := H.prob
  simp only [ENNReal.rpow_one]
  rw [lintegral_lintegral_swap (H.meas_wk_s s).aemeasurable]
  simp only [lintegral_wk H.gauss H.cent, lintegral_one, Measure.restrict_apply_univ]
  refine (vol hc hν (σ := ρ - Real.log 2) (by rwa [← two_exp])).trans (le_of_eq ?_)
  rw [mul_assoc, ← ex_add]; congr 2; unfold expo; ring

/-- **The step** from the order `p` to `1 + p`. -/
theorem mom_step (hc : 0 ≤ c) (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) (hν0 : ∀ x, ν {x} = 0)
    {p : ℝ} (hp : 0 < p) (hθ : 0 < d - b * (1 + p) / 2) (hM : Mom P Y K ν s₀ b d p) : Mom P Y K ν s₀ b d (1 + p) := by
  obtain ⟨C', T, hC', hT, hM⟩ := hM
  have hP := H.prob
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  set θ := p * (d - b * (1 + p) / 2) with hθd
  have hθ0 : 0 < θ := mul_pos hp hθ
  set ε := θ * Real.log 2 / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K₀, hK₀, hs⟩ := sum_rpow hp hε0
  set S : ℝ≥0∞ := ∑' j : ℕ, ee (-(ε * j)) with hS
  have hS' : S < ⊤ := ee_sum hε0
  set D := K₀ * (C' * ex (C * p) * S) with hD
  have hD' : D < ⊤ := ENNReal.mul_lt_top hK₀ (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC' (ex_lt _)) hS')
  refine ⟨ENNReal.ofReal c * D * ex (expo b d (1 + p) * Real.log 2), T + 1,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD') (ex_lt _), by linarith, fun ρ hρ s hs₀ A hAK hA hAd => ?_⟩
  set ρ₁ := ρ - Real.log 2 with hρ₁
  have hAd' : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ Real.exp (-ρ₁) := by rwa [hρ₁, ← two_exp]
  have hAv := vol hc hν hAd'
  have hAf : ν A < ⊤ := hAv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ex_lt _))
  have one : ∀ x ∈ A, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤ D * ex (-(θ * ρ₁)) := by
    intro x hx
    have hann : ∀ j, MeasurableSet (ann x ρ₁ j) := fun j =>
      (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
        (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
    have mF : ∀ B : Set X, Measurable fun ω => (∫⁻ y in B, wk Y P (s, y) ω ∂ν) ^ p := fun B =>
      ((H.meas_wk_s s).lintegral_prod_right').pow_const p
    have hwm : Measurable (wk Y P (s, x)) := H.meas_wk.comp measurable_prodMk_right
    have step1 : ∀ ω, (∫⁻ y in A, wk Y P (s, y) ω ∂ν) ^ p ≤
        K₀ * ∑' j : ℕ, ee (ε * j) * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p := fun ω => by
      refine le_trans (ENNReal.rpow_le_rpow ?_ hp.le) (hs _)
      have hsub : A ⊆ {x} ∪ ⋃ j, (A ∩ ann x ρ₁ j) := fun y hy => by
        by_cases h : y = x
        · exact Or.inl h
        · obtain ⟨j, hj⟩ := ann_cover x ρ₁ (hAd' y hy x hx) h
          exact Or.inr (mem_iUnion.2 ⟨j, hy, hj⟩)
      refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [Measure.restrict_eq_zero.2 (hν0 x), lintegral_zero_measure, zero_add]
      exact lintegral_iUnion_le _ _
    have term : ∀ j : ℕ, ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p ∂P ≤
        C' * ex (C * p) * ex (-(θ * ρ₁) - 2 * (ε * j)) := by
      intro j
      set σ := ρ₁ + j * Real.log 2 with hσ
      have hj : 0 ≤ (j : ℝ) * Real.log 2 := by positivity
      have hσT : T ≤ σ := by rw [hσ, hρ₁]; linarith
      refine (tilt_set H (hA.inter (hann j)) ((measure_mono inter_subset_left).trans_lt hAf) hp (L := b * σ + C) fun y hy => ?_).trans ?_
      · exact H.up σ s s y (hAK hy.1) x (hAK hx) hs₀ hs₀ (Or.inr hy.2.1.le)
      · refine (mul_le_mul' le_rfl (hM σ hσT s hs₀ _ (inter_subset_left.trans hAK) (hA.inter (hann j)) fun y hy z hz => ?_)).trans (le_of_eq ?_)
        · have := dist_triangle_right y z x
          linarith [hy.2.2, hz.2.2]
        · rw [mul_left_comm, ← ex_add, mul_assoc, ← ex_add]
          congr 2
          rw [hε, hθd, hσ]; unfold expo; ring
    calc _ ≤ ∫⁻ ω, K₀ * ∑' j : ℕ, ee (ε * j) * (wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p) ∂P := by
          refine lintegral_mono fun ω => (mul_le_mul' le_rfl (step1 ω)).trans (le_of_eq ?_)
          rw [mul_left_comm, ← ENNReal.tsum_mul_left]
          congr 1; exact tsum_congr fun j => mul_left_comm _ _ _
      _ = K₀ * ∑' j : ℕ, ee (ε * j) * ∫⁻ ω, wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p ∂P := by
          have mT : ∀ j : ℕ, Measurable fun ω => ee (ε * j) * (wk Y P (s, x) ω * (∫⁻ y in A ∩ ann x ρ₁ j, wk Y P (s, y) ω ∂ν) ^ p) :=
            fun j => (hwm.mul (mF _)).const_mul _
          rw [lintegral_const_mul' _ _ hK₀.ne, lintegral_tsum fun j => (mT j).aemeasurable]
          congr 1; exact tsum_congr fun j => lintegral_const_mul' _ _ (ee_top _)
      _ ≤ K₀ * ∑' j : ℕ, C' * ex (C * p) * ex (-(θ * ρ₁)) * ee (-(ε * j)) := by
          refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j => (mul_le_mul' le_rfl (term j)).trans (le_of_eq ?_))
          have e1 : ee (ε * j) * ex (-(θ * ρ₁) - 2 * (ε * j)) = ex (-(θ * ρ₁)) * ee (-(ε * j)) := by
            show ex _ * ex _ = ex _ * ex _
            rw [← ex_add, ← ex_add]; congr 1; ring
          rw [mul_left_comm, e1]; ring
      _ = _ := by rw [ENNReal.tsum_mul_left, hD]; ring
  rw [first H A s hp]
  calc _ ≤ ∫⁻ _ in A, D * ex (-(θ * ρ₁)) ∂ν := setLIntegral_mono measurable_const one
    _ = D * ex (-(θ * ρ₁)) * ν A := setLIntegral_const _ _
    _ ≤ D * ex (-(θ * ρ₁)) * (ENNReal.ofReal c * ex (-(d * ρ₁))) := mul_le_mul' le_rfl hAv
    _ = ENNReal.ofReal c * D * (ex (-(θ * ρ₁)) * ex (-(d * ρ₁))) := by ring
    _ = _ := by
        rw [mul_assoc (ENNReal.ofReal c * D), ← ex_add, ← ex_add]
        congr 2
        rw [hθd, hρ₁]; unfold expo; ring

/-- The orders between one and two. -/
theorem mom_base (hc : 0 ≤ c) (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) (hν0 : ∀ x, ν {x} = 0)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hθ : 0 < d - b * (1 + p) / 2) : Mom P Y K ν s₀ b d (1 + p) := by
  have hP := H.prob
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  set θ := p * (d - b * (1 + p) / 2) with hθd
  obtain ⟨C₁, h1⟩ := H.large hp hp1 hc (mul_pos hp hθ) rfl hν hν0
  set D := ENNReal.ofReal |C₁| + ENNReal.ofReal c ^ p * ex (6 * |C|) with hD
  have hD' : D < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) (ex_lt _)⟩
  refine ⟨ENNReal.ofReal c * D * ex (expo b d (1 + p) * Real.log 2), s₀ + 2,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD') (ex_lt _), by linarith, fun ρ hρ s hs₀ A hAK hA hAd => ?_⟩
  set ρ₁ := ρ - Real.log 2 with hρ₁
  have hAd' : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ Real.exp (-ρ₁) := by rwa [hρ₁, ← two_exp]
  have hAv := vol hc hν hAd'
  suffices h : ∫⁻ ω, (∫⁻ x in A, wk Y P (s, x) ω ∂ν) ^ (1 + p) ∂P ≤ ν A * (D * ex (-(θ * ρ₁))) by
    refine h.trans ((mul_le_mul' hAv le_rfl).trans (le_of_eq ?_))
    rw [show ENNReal.ofReal c * ex (-(d * ρ₁)) * (D * ex (-(θ * ρ₁))) = ENNReal.ofReal c * D * (ex (-(θ * ρ₁)) * ex (-(d * ρ₁))) by ring,
      mul_assoc (ENNReal.ofReal c * D), ← ex_add, ← ex_add]
    congr 2
    rw [hθd, hρ₁]; unfold expo; ring
  rcases le_total ρ₁ s with h | h
  · refine (h1 ρ₁ (by rw [hρ₁]; linarith) s h A hAK hA fun x hx y hy => (hAd' x hx y hy).trans ?_).trans (mul_le_mul' le_rfl ?_)
    · linarith [Real.exp_pos (-ρ₁)]
    · rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
      exact mul_le_mul' ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans le_self_add) le_rfl
  · rw [first H A s hp]
    refine (setLIntegral_mono measurable_const fun x hx => ?_).trans (le_of_eq ((setLIntegral_const A (D * ex (-(θ * ρ₁)))).trans (mul_comm _ _)))
    refine (H.annulus hp hp1 (ρ := s) hs₀ le_rfl (hAK hx) hA (ν := ν) fun y hy => ⟨hAK hy, (hAd' y hy x hx).trans
      (Real.exp_le_exp.2 (by linarith)), Or.inl le_rfl⟩).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hAv hp.le) (ex_mono (y := b * ρ₁ * (p * (1 + p) / 2) + 6 * |C|) ?_)).trans ?_
    · have : b * s ≤ b * ρ₁ := mul_le_mul_of_nonneg_left h H.b0
      have h3 : 0 ≤ p * (1 + p) / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right this h3]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ex_rpow, mul_assoc, ← ex_add]
      refine le_trans (le_of_eq ?_) (mul_le_mul' (le_add_self : _ ≤ D) le_rfl)
      rw [mul_assoc (ENNReal.ofReal c ^ p) (ex (6 * |C|)), ← ex_add]
      congr 2
      rw [hθd]; ring

/-- **Moments of every order** `q ≥ 1` with `b q < 2 d`. -/
theorem mom_all (hc : 0 ≤ c) (hν : ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)) (hν0 : ∀ x, ν {x} = 0)
    {q : ℝ} (hq : 1 ≤ q) (hq' : b * q < 2 * d) : Mom P Y K ν s₀ b d q := by
  have key : ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → b * (1 + r + n) < 2 * d → Mom P Y K ν s₀ b d (1 + r + n) := by
    intro n
    induction n with
    | zero =>
      intro r h0 h1 h2
      rw [Nat.cast_zero, add_zero] at h2 ⊢
      rcases h0.eq_or_lt with rfl | h0
      · rw [add_zero]; exact mom_one H hc hν
      · exact mom_base H hc hν hν0 h0 h1 (by linarith)
    | succ n ih =>
      intro r h0 h1 h2
      push_cast at h2 ⊢
      have hb := H.b0
      rw [show 1 + r + ((n : ℝ) + 1) = 1 + (1 + r + n) by ring] at h2 ⊢
      exact mom_step H hc hν hν0 (by positivity) (by linarith) (ih r h0 h1 (by nlinarith))
  have hf := Nat.floor_le (show 0 ≤ q - 1 by linarith)
  have hf' := Nat.lt_floor_add_one (q - 1)
  have e : 1 + (q - 1 - ⌊q - 1⌋₊) + ⌊q - 1⌋₊ = q := by ring
  have := key ⌊q - 1⌋₊ (q - 1 - ⌊q - 1⌋₊) (by linarith) (by linarith) (by rwa [e])
  rwa [e] at this

end

end MoT.S04C3
