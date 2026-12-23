import IGBlueprint.Lib.MathlibAll

/-!
# Node 29.4: partitions and martingale increments

Helpers for the discrete arguments: dyadic partitions of an interval of `ℝ≥0`, small oscillation
of continuous paths along them, orthogonality of bounded adapted weights to martingale increments,
and the second moment of the discrete square sum of a bounded martingale with a bounded clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4Fin

/-- The dyadic partition of `[a, b]`. -/
def pt (a b : ℝ≥0) (n i : ℕ) : ℝ≥0 := a + i * ((b - a) / 2 ^ n)

theorem pt_zero (a b : ℝ≥0) (n : ℕ) : pt a b n 0 = a := by simp [pt]

theorem pt_mono (a b : ℝ≥0) (n : ℕ) : Monotone (pt a b n) := fun i j h => by
  unfold pt; gcongr

theorem pt_top {a b : ℝ≥0} (h : a ≤ b) (n : ℕ) : pt a b n (2 ^ n) = b := by
  unfold pt
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero), add_tsub_cancel_of_le h]

theorem pt_mem {a b : ℝ≥0} (h : a ≤ b) {n i : ℕ} (hi : i ≤ 2 ^ n) : pt a b n i ∈ Icc a b := by
  constructor
  · have := pt_mono a b n (Nat.zero_le i)
    rwa [pt_zero] at this
  · conv_rhs => rw [← pt_top h n]
    exact pt_mono a b n hi

theorem pt_step (a b : ℝ≥0) (n i : ℕ) :
    ((pt a b n (i + 1) : ℝ≥0) : ℝ) - pt a b n i = ((b - a : ℝ≥0) : ℝ) / 2 ^ n := by
  unfold pt; push_cast; ring

/-- Oscillation on the cells of a fine partition. -/
theorem osc_small {f : ℝ≥0 → ℝ} (hf : Continuous f) (a b : ℝ≥0) (h : a ≤ b) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i < 2 ^ n, ∀ s ∈ Icc (pt a b n i) (pt a b n (i + 1)),
      ∀ t ∈ Icc (pt a b n i) (pt a b n (i + 1)), |f t - f s| ≤ ε := by
  have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hd⟩ := hu ε hε
  have h2 : Tendsto (fun n : ℕ => ((b - a : ℝ≥0) : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [h2.eventually (gt_mem_nhds hδ)] with n hn i hi s hs t ht
  have hsub : Icc (pt a b n i) (pt a b n (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (pt_mem h hi.le).1 (pt_mem h hi).2
  have hst : dist t s < δ := by
    rw [NNReal.dist_eq]
    have e := pt_step a b n i
    have h1 : ((pt a b n i : ℝ≥0) : ℝ) ≤ s := NNReal.coe_le_coe.2 hs.1
    have h2 : (s : ℝ) ≤ pt a b n (i + 1) := NNReal.coe_le_coe.2 hs.2
    have h3 : ((pt a b n i : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 ht.1
    have h4 : (t : ℝ) ≤ pt a b n (i + 1) := NNReal.coe_le_coe.2 ht.2
    rw [abs_lt]; constructor <;> linarith
  have := hd t (hsub ht) s (hsub hs) hst
  rw [Real.dist_eq] at this
  exact this.le

theorem osc_step {f : ℝ≥0 → ℝ} (hf : Continuous f) (a b : ℝ≥0) (h : a ≤ b) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i < 2 ^ n, |f (pt a b n (i + 1)) - f (pt a b n i)| ≤ ε := by
  filter_upwards [osc_small hf a b h hε] with n hn i hi
  exact hn i hi _ (left_mem_Icc.2 (pt_mono a b n (Nat.le_succ i))) _
    (right_mem_Icc.2 (pt_mono a b n (Nat.le_succ i)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem bint [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω)

/-- **Orthogonality**: a bounded weight known at time `s` against a martingale increment. -/
theorem integral_mul_incr [IsFiniteMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X 𝓖 P) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hY : Measurable[𝓖 s] Y)
    {C : ℝ} (hb : ∀ ω, |Y ω| ≤ C) : ∫ ω, Y ω * (X t ω - X s ω) ∂P = 0 := by
  have hYm : Measurable Y := hY.mono (𝓖.le s) le_rfl
  have hD : Integrable (fun ω => X t ω - X s ω) P := (hX.integrable t).sub (hX.integrable s)
  have hYD : Integrable (fun ω => Y ω * (X t ω - X s ω)) P :=
    hD.bdd_mul hYm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω)
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓖 s)
    (f := Y) (g := fun ω => X t ω - X s ω) hY.stronglyMeasurable hYD hD
  have h2 : P[fun ω => X t ω - X s ω | 𝓖 s] =ᵐ[P] 0 := by
    have := condExp_sub (hX.integrable t) (hX.integrable s) (𝓖 s)
    filter_upwards [this, hX.condExp_ae_eq hst, hX.condExp_ae_eq (le_refl s)] with ω h a b
    have h' : (P[fun ω => X t ω - X s ω | 𝓖 s]) ω = (P[X t | 𝓖 s] - P[X s | 𝓖 s]) ω := h
    rw [h', Pi.sub_apply, a, b, sub_self, Pi.zero_apply]
  rw [← integral_condExp (𝓖.le s)]
  have h3 : P[(fun ω => Y ω * (X t ω - X s ω)) | 𝓖 s] =ᵐ[P] 0 := by
    filter_upwards [h1, h2] with ω h a
    have h' : (P[(fun ω => Y ω * (X t ω - X s ω)) | 𝓖 s]) ω =
      Y ω * (P[fun ω => X t ω - X s ω | 𝓖 s]) ω := h
    rw [h', a, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae h3]; simp

/-- Discrete square sum. -/
def sqs (A : ℝ≥0 → Ω → ℝ) (p : ℕ → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, (A (p (i + 1)) ω - A (p i) ω) ^ 2

theorem sq_nonneg' (A : ℝ≥0 → Ω → ℝ) (p : ℕ → ℝ≥0) (k : ℕ) (ω : Ω) : 0 ≤ sqs A p k ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_mono (A : ℝ≥0 → Ω → ℝ) (p : ℕ → ℝ≥0) (ω : Ω) : Monotone fun k => sqs A p k ω :=
  monotone_nat_of_le_succ fun k => by
    simp only [sqs, Finset.sum_range_succ]
    linarith [sq_nonneg (A (p (k + 1)) ω - A (p k) ω)]

section SqSum

variable [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {A κ : ℝ≥0 → Ω → ℝ} {c K : ℝ}
  (hA : Martingale A 𝓖 P) (hAA : Martingale (fun t ω => c ^ 2 * A t ω ^ 2 - κ t ω) 𝓖 P)
  (hAm : ∀ t, Measurable[𝓖 t] (A t)) (hκm : ∀ t, Measurable[𝓖 t] (κ t))
  (hAb : ∀ t ω, |A t ω| ≤ K) (hκb : ∀ t ω, |κ t ω| ≤ K) (hκ : ∀ ω, Monotone (κ · ω))
  {p : ℕ → ℝ≥0} (hp : Monotone p)

include hAm hp in
theorem measurable_sq (k : ℕ) : Measurable[𝓖 (p k)] (sqs A p k) := by
  unfold sqs
  refine Finset.measurable_sum _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  exact (((hAm _).mono (𝓖.mono (hp hi')) le_rfl).sub
    ((hAm _).mono (𝓖.mono (hp hi'.le)) le_rfl)).pow_const 2

include hAb in
theorem step_sq_le (s t : ℝ≥0) (ω : Ω) : (A t ω - A s ω) ^ 2 ≤ 4 * K ^ 2 := by
  have h1 := abs_le.1 (hAb t ω)
  have h2 := abs_le.1 (hAb s ω)
  nlinarith

include hAb in
theorem sq_le (k : ℕ) (ω : Ω) : sqs A p k ω ≤ k * (4 * K ^ 2) := by
  unfold sqs
  refine (Finset.sum_le_sum fun i _ => step_sq_le hAb _ _ ω).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include hA hAA hAm hκm hAb hκb in
/-- `c² E[Y (ΔA)²] = E[Y Δκ]` for a bounded weight known at the left end. -/
theorem integral_mul_sq {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hY : Measurable[𝓖 s] Y)
    {C : ℝ} (hb : ∀ ω, |Y ω| ≤ C) :
    c ^ 2 * ∫ ω, Y ω * (A t ω - A s ω) ^ 2 ∂P = ∫ ω, Y ω * (κ t ω - κ s ω) ∂P := by
  have hYm : Measurable Y := hY.mono (𝓖.le s) le_rfl
  have hAM : ∀ u, Measurable (A u) := fun u => (hAm u).mono (𝓖.le u) le_rfl
  have hκM : ∀ u, Measurable (κ u) := fun u => (hκm u).mono (𝓖.le u) le_rfl
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb (Classical.choice P.nonempty_of_neZero))
  have hK : 0 ≤ K := (abs_nonneg _).trans (hAb 0 (Classical.choice P.nonempty_of_neZero))
  have e1 := integral_mul_incr hAA hst hY hb
  have e2 := integral_mul_incr hA hst (Y := fun ω => Y ω * A s ω) (hY.mul (hAm s))
    (C := C * K) (fun ω => by
      rw [abs_mul]; exact mul_le_mul (hb ω) (hAb s ω) (abs_nonneg _) hC)
  have hY1 : Integrable (fun ω => Y ω * (κ t ω - κ s ω)) P :=
    bint (hYm.mul ((hκM t).sub (hκM s))) (C := C * (K + K)) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hb ω) ((abs_sub _ _).trans (add_le_add (hκb t ω) (hκb s ω)))
        (abs_nonneg _) hC
  have hY2 : Integrable (fun ω => Y ω * (A t ω - A s ω) ^ 2) P :=
    bint (hYm.mul (((hAM t).sub (hAM s)).pow_const 2)) (C := C * (4 * K ^ 2)) fun ω => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (A t ω - A s ω))]
      exact mul_le_mul (hb ω) (step_sq_le hAb s t ω) (sq_nonneg _) hC
  have hY3 : Integrable (fun ω => Y ω * A s ω * (A t ω - A s ω)) P :=
    bint ((hYm.mul (hAM s)).mul ((hAM t).sub (hAM s))) (C := C * K * (K + K)) fun ω => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hb ω) (hAb s ω) (abs_nonneg _) hC)
        ((abs_sub _ _).trans (add_le_add (hAb t ω) (hAb s ω))) (abs_nonneg _) (by positivity)
  have hsplit : ∀ ω, Y ω * ((c ^ 2 * A t ω ^ 2 - κ t ω) - (c ^ 2 * A s ω ^ 2 - κ s ω)) =
      (c ^ 2 * (Y ω * (A t ω - A s ω) ^ 2) + 2 * c ^ 2 * (Y ω * A s ω * (A t ω - A s ω)))
        - Y ω * (κ t ω - κ s ω) := fun ω => by ring
  simp only [hsplit] at e1
  have i1 : Integrable (fun ω => c ^ 2 * (Y ω * (A t ω - A s ω) ^ 2) +
      2 * c ^ 2 * (Y ω * A s ω * (A t ω - A s ω))) P := (hY2.const_mul _).add (hY3.const_mul _)
  rw [integral_sub i1 hY1,
    integral_add (hY2.const_mul _) (hY3.const_mul _), integral_const_mul, integral_const_mul,
    e2] at e1
  linarith

include hA hAA hAm hκm hAb hκb hp in
theorem integral_sq (hc : 0 < c) (k : ℕ) :
    ∫ ω, sqs A p k ω ∂P = (c ^ 2)⁻¹ * ∫ ω, (κ (p k) ω - κ (p 0) ω) ∂P := by
  have hκM : ∀ u, Measurable (κ u) := fun u => (hκm u).mono (𝓖.le u) le_rfl
  have hAM : ∀ u, Measurable (A u) := fun u => (hAm u).mono (𝓖.le u) le_rfl
  have hκi : ∀ s t, Integrable (fun ω => κ t ω - κ s ω) P := fun s t =>
    bint ((hκM t).sub (hκM s)) (C := K + K) fun ω =>
      (abs_sub _ _).trans (add_le_add (hκb t ω) (hκb s ω))
  have hi : ∀ i, Integrable (fun ω => (A (p (i + 1)) ω - A (p i) ω) ^ 2) P := fun i =>
    bint (((hAM _).sub (hAM _)).pow_const 2) (C := 4 * K ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact step_sq_le hAb _ _ ω
  unfold sqs
  rw [integral_finsetSum _ fun i _ => hi i]
  have hs : ∀ i, ∫ ω, (A (p (i + 1)) ω - A (p i) ω) ^ 2 ∂P =
      (c ^ 2)⁻¹ * ∫ ω, (κ (p (i + 1)) ω - κ (p i) ω) ∂P := fun i => by
    have h := integral_mul_sq hA hAA hAm hκm hAb hκb (hp (Nat.le_succ i)) (Y := fun _ => 1)
      measurable_const (C := 1) (fun _ => by simp)
    simp only [one_mul] at h
    rw [← h, inv_mul_cancel_left₀ (by positivity)]
  rw [Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => hκi _ _]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact Finset.sum_range_sub (fun i => κ (p i) ω) k

include hA hAA hAm hκm hAb hκb hκ hp in
/-- **Second moment of the square sum**, uniform over all partitions. -/
theorem integral_sq_sq_le (hc : 0 < c) (k : ℕ) :
    ∫ ω, sqs A p k ω ^ 2 ∂P ≤
      (c ^ 2)⁻¹ * (4 * K) * ((c ^ 2)⁻¹ * (2 * K)) + 4 * K ^ 2 * ((c ^ 2)⁻¹ * (2 * K)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hAb 0 (Classical.choice P.nonempty_of_neZero))
  have hκM : ∀ u, Measurable (κ u) := fun u => (hκm u).mono (𝓖.le u) le_rfl
  have hAM : ∀ u, Measurable (A u) := fun u => (hAm u).mono (𝓖.le u) le_rfl
  have hSm : ∀ k, Measurable (sqs A p k) := fun k => (measurable_sq hAm hp k).mono (𝓖.le _) le_rfl
  have hSi : ∀ k, Integrable (sqs A p k) P := fun k => bint (hSm k) (C := k * (4 * K ^ 2))
    fun ω => by rw [abs_of_nonneg (sq_nonneg' A p k ω)]; exact sq_le hAb k ω
  have hSb : ∀ k ω, |sqs A p k ω| ≤ k * (4 * K ^ 2) := fun k ω => by
    rw [abs_of_nonneg (sq_nonneg' A p k ω)]; exact sq_le hAb k ω
  have hES : ∀ k, ∫ ω, sqs A p k ω ∂P ≤ (c ^ 2)⁻¹ * (2 * K) := fun k => by
    rw [integral_sq hA hAA hAm hκm hAb hκb hp hc k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∫ ω, (κ (p k) ω - κ (p 0) ω) ∂P ≤ ∫ _ω, (2 * K) ∂P :=
          integral_mono (bint ((hκM _).sub (hκM _)) (C := K + K) fun ω =>
            (abs_sub _ _).trans (add_le_add (hκb _ ω) (hκb _ ω))) (integrable_const _)
            fun ω => by linarith [(abs_le.1 (hκb (p k) ω)).2, (abs_le.1 (hκb (p 0) ω)).1]
      _ = 2 * K := by simp
  -- the telescoped square
  have htel : ∀ ω, sqs A p k ω ^ 2 = ∑ i ∈ Finset.range k,
      (2 * (sqs A p i ω * (A (p (i + 1)) ω - A (p i) ω) ^ 2) +
        (A (p (i + 1)) ω - A (p i) ω) ^ 2 * (A (p (i + 1)) ω - A (p i) ω) ^ 2) := fun ω => by
    have := Finset.sum_range_sub (fun i => sqs A p i ω ^ 2) k
    have h0 : sqs A p 0 ω = 0 := by simp [sqs]
    rw [h0] at this
    rw [show sqs A p k ω ^ 2 = sqs A p k ω ^ 2 - 0 ^ 2 by ring, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : sqs A p (i + 1) ω = sqs A p i ω + (A (p (i + 1)) ω - A (p i) ω) ^ 2 := by
      simp only [sqs, Finset.sum_range_succ]
    rw [this]; ring
  have hi1 : ∀ i, Integrable (fun ω => sqs A p i ω * (A (p (i + 1)) ω - A (p i) ω) ^ 2) P :=
    fun i => bint ((hSm i).mul (((hAM _).sub (hAM _)).pow_const 2))
      (C := i * (4 * K ^ 2) * (4 * K ^ 2)) fun ω => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (A (p (i + 1)) ω - A (p i) ω))]
        exact mul_le_mul (hSb i ω) (step_sq_le hAb _ _ ω) (sq_nonneg _) (by positivity)
  have hi2 : ∀ i, Integrable (fun ω => (A (p (i + 1)) ω - A (p i) ω) ^ 2) P := fun i =>
    bint (((hAM _).sub (hAM _)).pow_const 2) (C := 4 * K ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact step_sq_le hAb _ _ ω
  have hi3 : ∀ i, Integrable (fun ω => sqs A p i ω * (κ (p (i + 1)) ω - κ (p i) ω)) P :=
    fun i => bint ((hSm i).mul ((hκM _).sub (hκM _))) (C := i * (4 * K ^ 2) * (K + K))
      fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hSb i ω) ((abs_sub _ _).trans (add_le_add (hκb _ ω) (hκb _ ω)))
          (abs_nonneg _) (by positivity)
  have hi4 : ∀ i, Integrable (fun ω => (A (p (i + 1)) ω - A (p i) ω) ^ 2 *
      (A (p (i + 1)) ω - A (p i) ω) ^ 2) P := fun i =>
    bint ((((hAM _).sub (hAM _)).pow_const 2).mul (((hAM _).sub (hAM _)).pow_const 2))
      (C := 4 * K ^ 2 * (4 * K ^ 2)) fun ω => by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (step_sq_le hAb _ _ ω) (step_sq_le hAb _ _ ω) (sq_nonneg _)
          (by positivity)
  simp only [htel]
  have hi5 : ∀ i, Integrable (fun ω => 2 * (sqs A p i ω * (A (p (i + 1)) ω - A (p i) ω) ^ 2) +
        (A (p (i + 1)) ω - A (p i) ω) ^ 2 * (A (p (i + 1)) ω - A (p i) ω) ^ 2) P :=
    fun i => ((hi1 i).const_mul 2).add (hi4 i)
  rw [integral_finsetSum _ fun i _ => hi5 i]
  have hterm : ∀ i ∈ Finset.range k, ∫ ω, (2 * (sqs A p i ω * (A (p (i + 1)) ω - A (p i) ω) ^ 2) +
        (A (p (i + 1)) ω - A (p i) ω) ^ 2 * (A (p (i + 1)) ω - A (p i) ω) ^ 2) ∂P ≤
      2 * (c ^ 2)⁻¹ * ∫ ω, sqs A p k ω * (κ (p (i + 1)) ω - κ (p i) ω) ∂P +
        4 * K ^ 2 * ∫ ω, (A (p (i + 1)) ω - A (p i) ω) ^ 2 ∂P := fun i hi => by
    rw [integral_add ((hi1 i).const_mul 2) (hi4 i), integral_const_mul]
    have h1 := integral_mul_sq hA hAA hAm hκm hAb hκb (hp (Nat.le_succ i))
      (measurable_sq hAm hp i) (hSb i)
    have h2 : ∫ ω, sqs A p i ω * (A (p (i + 1)) ω - A (p i) ω) ^ 2 ∂P =
        (c ^ 2)⁻¹ * ∫ ω, sqs A p i ω * (κ (p (i + 1)) ω - κ (p i) ω) ∂P := by
      rw [← h1, inv_mul_cancel_left₀ (by positivity)]
    rw [h2]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
      refine integral_mono (hi3 i) ?_ fun ω => ?_
      · exact bint ((hSm k).mul ((hκM _).sub (hκM _))) (C := k * (4 * K ^ 2) * (K + K)) fun ω => by
          rw [abs_mul]
          exact mul_le_mul (hSb k ω) ((abs_sub _ _).trans (add_le_add (hκb _ ω) (hκb _ ω)))
            (abs_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (sq_mono A p ω (Finset.mem_range.1 hi).le)
          (sub_nonneg.2 (hκ ω (hp (Nat.le_succ i))))
    · rw [← integral_const_mul]
      exact integral_mono (hi4 i) ((hi2 i).const_mul _) fun ω =>
        mul_le_mul_of_nonneg_right (step_sq_le hAb _ _ ω) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => hi2 i), ← integral_finsetSum]
  · refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hES k) (by positivity))
    have : ∫ ω, ∑ i ∈ Finset.range k, sqs A p k ω * (κ (p (i + 1)) ω - κ (p i) ω) ∂P ≤
        2 * K * ∫ ω, sqs A p k ω ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ?_ ((hSi k).const_mul _) fun ω => ?_
      · refine integrable_finsetSum _ fun i _ => ?_
        exact bint ((hSm k).mul ((hκM _).sub (hκM _))) (C := k * (4 * K ^ 2) * (K + K)) fun ω => by
          rw [abs_mul]
          exact mul_le_mul (hSb k ω) ((abs_sub _ _).trans (add_le_add (hκb _ ω) (hκb _ ω)))
            (abs_nonneg _) (by positivity)
      · simp only
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => κ (p i) ω), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg' A p k ω)
        linarith [(abs_le.1 (hκb (p k) ω)).2, (abs_le.1 (hκb (p 0) ω)).1]
    calc 2 * (c ^ 2)⁻¹ * _ ≤ 2 * (c ^ 2)⁻¹ * (2 * K * ((c ^ 2)⁻¹ * (2 * K))) := by
          refine mul_le_mul_of_nonneg_left (this.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hES k) (by positivity)
      _ = _ := by ring
  · intro i _
    exact bint ((hSm k).mul ((hκM _).sub (hκM _))) (C := k * (4 * K ^ 2) * (K + K)) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hSb k ω) ((abs_sub _ _).trans (add_le_add (hκb _ ω) (hκb _ ω)))
        (abs_nonneg _) (by positivity)

end SqSum

end IGBlueprint.Lib.N29_4Fin
