import IGBlueprint.Lib.N29_4FinPart
import IGBlueprint.Lib.N29_4

/-!
# Node 29.4: removing the integer

Abstract form of the Jacobi clock argument (IG.tex 12400-12425), done with finite sums. If
`W = A - S - ½ sR R - ½ sL L` with `A` a bounded martingale, `L ≤ W ≤ R` launched from one point,
`1 + sL/2 ≤ -δ < 0 < δ ≤ 1 + sR/2`, and both ends move by `(R - W) dR = (W - L) |dL|`, then the
event is null: `X = (W-L)/(R-L)` stays in `[0,1]` while its drift is at most `-δ d log(R-L)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4Fin

/-- One cell of the ratio. -/
theorem ratio_cell {W W' L L' R R' δ sL sR a s e : ℝ} (hD : 0 < R - L)
    (hL : L' ≤ L) (hR : R ≤ R') (h1 : 1 + sL / 2 ≤ -δ) (h2 : δ ≤ 1 + sR / 2)
    (hW : W' - W = a - s - sR / 2 * (R' - R) - sL / 2 * (L' - L))
    (he : |(R' - W') * (R' - R) - (W' - L') * (L - L')| ≤ e) (hδ : 0 < δ) :
    (W' - L') / (R' - L') - (W - L) / (R - L) ≤
      (R - L)⁻¹ * a + |s| / (R - L) - δ * Real.log ((R' - L') / (R - L)) +
        e / ((R - L) * (R' - L')) := by
  have hD' : 0 < R' - L' := by linarith
  have hlog : Real.log ((R' - L') / (R - L)) ≤ ((R' - R) + (L - L')) / (R - L) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hD' hD)).trans (le_of_eq ?_)
    field_simp; ring
  have h3 : δ * Real.log ((R' - L') / (R - L)) ≤ δ * (((R' - R) + (L - L')) / (R - L)) :=
    mul_le_mul_of_nonneg_left hlog hδ.le
  have hid : (W' - L') / (R' - L') - (W - L) / (R - L) =
      (R - L)⁻¹ * a - s / (R - L) + ((1 + sL / 2) * (L - L') - (1 + sR / 2) * (R' - R)) / (R - L) +
        ((R' - W') * (R' - R) - (W' - L') * (L - L')) / ((R - L) * (R' - L')) := by
    have hW' : W' = W + (a - s - sR / 2 * (R' - R) - sL / 2 * (L' - L)) := by linarith
    have : a = W' - W + s + sR / 2 * (R' - R) + sL / 2 * (L' - L) := by linarith
    subst this
    field_simp
    ring
  rw [hid]
  have h4 : -(s / (R - L)) ≤ |s| / (R - L) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs s) hD.le
  have h5 : ((1 + sL / 2) * (L - L') - (1 + sR / 2) * (R' - R)) / (R - L) ≤
      -(δ * (((R' - R) + (L - L')) / (R - L))) := by
    rw [← mul_div_assoc, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    nlinarith
  have h6 : ((R' - W') * (R' - R) - (W' - L') * (L - L')) / ((R - L) * (R' - L')) ≤
      e / ((R - L) * (R' - L')) :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans he) (by positivity)
  linarith

/-- `(b - a)/√a ≤ 4 (√b - √a)` when `a ≤ b ≤ 2a`... the discrete version of `∫ du/√u`. -/
theorem sqrt_cell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    (b - a) / Real.sqrt a ≤ 3 * (Real.sqrt b - Real.sqrt a) := by
  have h1 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have h2 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have h3 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h4 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (ha.le.trans hab)
  have h5 : Real.sqrt b ≤ 2 * Real.sqrt a := by
    rw [show 2 * Real.sqrt a = Real.sqrt (4 * a) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ h1]
  nlinarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : Filtration ℝ≥0 mΩ}

/-- The data on the bad event, stopped at `τ`. -/
structure ShiftData (𝓖 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (A W L R S : ℝ≥0 → Ω → ℝ)
    (E : Set Ω) (τ : Ω → ℝ≥0) (δ sL sR K C : ℝ) : Prop where
  mart : Martingale A 𝓖 P
  Dm : ∀ t, Measurable[𝓖 t] fun ω => R t ω - L t ω
  Ab : ∀ t ω, |A t ω| ≤ K
  Em : ∀ ε : ℝ≥0, 0 < ε → MeasurableSet[𝓖 ε] (E ∩ {ω | ε ≤ τ ω})
  E0 : MeasurableSet E
  τ0 : ∀ ω ∈ E, 0 < τ ω
  Wc : ∀ ω ∈ E, Continuous (W · ω)
  Lc : ∀ ω ∈ E, Continuous (L · ω)
  Rc : ∀ ω ∈ E, Continuous (R · ω)
  Lb : ∀ t, ∀ ω ∈ E, |L t ω| ≤ K
  Rb : ∀ t, ∀ ω ∈ E, |R t ω| ≤ K
  LW : ∀ t, ∀ ω ∈ E, L t ω ≤ W t ω
  WR : ∀ t, ∀ ω ∈ E, W t ω ≤ R t ω
  La : ∀ ω ∈ E, Antitone (L · ω)
  Rm : ∀ ω ∈ E, Monotone (R · ω)
  D0 : ∀ ω ∈ E, R 0 ω - L 0 ω = 0
  Dl : ∀ t, ∀ ω ∈ E, Real.sqrt (min t (τ ω) : ℝ≥0) ≤ R t ω - L t ω
  Seq : ∀ t, ∀ ω ∈ E, W t ω = A t ω - S t ω - sR / 2 * R t ω - sL / 2 * L t ω
  Sl : ∀ s t, s ≤ t → ∀ ω ∈ E, |S t ω - S s ω| ≤
    C * (((min t (τ ω) : ℝ≥0) : ℝ) - (min s (τ ω) : ℝ≥0))
  cell : ∀ s t, s ≤ t → ∀ ω ∈ E, ∀ η : ℝ, (∀ r ∈ Icc s t, |(R r ω - W r ω) - (R t ω - W t ω)| ≤ η ∧
    |(W r ω - L r ω) - (W t ω - L t ω)| ≤ η) →
    |(R t ω - W t ω) * (R t ω - R s ω) - (W t ω - L t ω) * (L s ω - L t ω)| ≤
      η * ((R t ω - R s ω) + (L s ω - L t ω))

namespace ShiftData

variable {A W L R S : ℝ≥0 → Ω → ℝ} {E : Set Ω} {τ : Ω → ℝ≥0} {δ sL sR K C : ℝ}

/-- The error of the `n`-th partition of `[ε, 1]`. -/
def err (L R W : ℝ≥0 → Ω → ℝ) (ε : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ n), |(R (pt ε 1 n (i + 1)) ω - W (pt ε 1 n (i + 1)) ω) *
      (R (pt ε 1 n (i + 1)) ω - R (pt ε 1 n i) ω) - (W (pt ε 1 n (i + 1)) ω -
        L (pt ε 1 n (i + 1)) ω) * (L (pt ε 1 n i) ω - L (pt ε 1 n (i + 1)) ω)| / ε

theorem pathwise (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) (hδ : 0 < δ) (hC : 0 ≤ C)
    (h1 : 1 + sL / 2 ≤ -δ) (h2 : δ ≤ 1 + sR / 2) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : ε ≤ 1) {ω : Ω}
    (hω : ω ∈ E) (hτ : ε ≤ τ ω) {n : ℕ}
    (hn : ∀ i < 2 ^ n, ((pt ε 1 n (i + 1) : ℝ≥0) : ℝ) - pt ε 1 n i ≤ ε) :
    δ * Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω)) ≤ 1 + 3 * C +
      ∑ i ∈ Finset.range (2 ^ n), (R (pt ε 1 n i) ω - L (pt ε 1 n i) ω)⁻¹ *
        (A (pt ε 1 n (i + 1)) ω - A (pt ε 1 n i) ω) + err L R W ε n ω := by
  set p := pt ε 1 n
  have hp : Monotone p := pt_mono ε 1 n
  have hpε : ∀ i, ε ≤ p i := fun i => (pt_zero ε 1 n).ge.trans (hp (Nat.zero_le i))
  have hmin : ∀ i, ε ≤ min (p i) (τ ω) := fun i => le_min (hpε i) hτ
  have hsq : ∀ t, ε ≤ min t (τ ω) → Real.sqrt ε ≤ R t ω - L t ω := fun t ht =>
    (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 ht)).trans (h.Dl t ω hω)
  have hεs : 0 < Real.sqrt ε := Real.sqrt_pos.2 (NNReal.coe_pos.2 hε)
  have hD : ∀ i, 0 < R (p i) ω - L (p i) ω := fun i => hεs.trans_le (hsq _ (hmin i))
  have hDD : ∀ i, (ε : ℝ) ≤ (R (p i) ω - L (p i) ω) * (R (p (i + 1)) ω - L (p (i + 1)) ω) :=
    fun i => by
      calc (ε : ℝ) = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt ε.coe_nonneg).symm
        _ ≤ _ := mul_le_mul (hsq _ (hmin i)) (hsq _ (hmin (i + 1))) hεs.le (hD i).le
  have hcell : ∀ i ∈ Finset.range (2 ^ n),
      (W (p (i + 1)) ω - L (p (i + 1)) ω) / (R (p (i + 1)) ω - L (p (i + 1)) ω) -
        (W (p i) ω - L (p i) ω) / (R (p i) ω - L (p i) ω) ≤
      (R (p i) ω - L (p i) ω)⁻¹ * (A (p (i + 1)) ω - A (p i) ω) +
        C * (3 * (Real.sqrt (min (p (i + 1)) (τ ω) : ℝ≥0) - Real.sqrt (min (p i) (τ ω) : ℝ≥0))) -
        δ * (Real.log (R (p (i + 1)) ω - L (p (i + 1)) ω) - Real.log (R (p i) ω - L (p i) ω)) +
        |(R (p (i + 1)) ω - W (p (i + 1)) ω) * (R (p (i + 1)) ω - R (p i) ω) -
          (W (p (i + 1)) ω - L (p (i + 1)) ω) * (L (p i) ω - L (p (i + 1)) ω)| / ε := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hle := hp (Nat.le_succ i)
    have hS := h.Sl (p i) (p (i + 1)) hle ω hω
    have hb := ratio_cell (W := W (p i) ω) (W' := W (p (i + 1)) ω)
      (a := A (p (i + 1)) ω - A (p i) ω) (s := S (p (i + 1)) ω - S (p i) ω) (hD i)
      (h.La ω hω hle) (h.Rm ω hω hle) h1 h2
      (by rw [h.Seq _ ω hω, h.Seq (p i) ω hω]; ring) le_rfl hδ
    refine hb.trans ?_
    rw [Real.log_div (hD (i + 1)).ne' (hD i).ne']
    have hm0 : (0 : ℝ) < (min (p i) (τ ω) : ℝ≥0) := NNReal.coe_pos.2 (hε.trans_le (hmin i))
    have hmle : ((min (p i) (τ ω) : ℝ≥0) : ℝ) ≤ (min (p (i + 1)) (τ ω) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (min_le_min hle le_rfl)
    have hm2 : ((min (p (i + 1)) (τ ω) : ℝ≥0) : ℝ) ≤ 2 * (min (p i) (τ ω) : ℝ≥0) := by
      have hh := hn i hi'
      have h3 : ((min (p (i + 1)) (τ ω) : ℝ≥0) : ℝ) - (min (p i) (τ ω) : ℝ≥0) ≤ ε := by
        rw [NNReal.coe_min, NNReal.coe_min]
        have := NNReal.coe_le_coe.2 hle
        rcases le_total (p i : ℝ) (τ ω) with ha | ha
        · rw [min_eq_left ha]
          exact (sub_le_sub_right (min_le_left _ _) _).trans hh
        · rw [min_eq_right ha, min_eq_right (ha.trans this), sub_self]; exact ε.coe_nonneg
      have h4 : (ε : ℝ) ≤ (min (p i) (τ ω) : ℝ≥0) := NNReal.coe_le_coe.2 (hmin i)
      linarith
    have hSs : |S (p (i + 1)) ω - S (p i) ω| / (R (p i) ω - L (p i) ω) ≤
        C * (3 * (Real.sqrt (min (p (i + 1)) (τ ω) : ℝ≥0) -
          Real.sqrt (min (p i) (τ ω) : ℝ≥0))) := by
      have h0 := sqrt_cell hm0 hmle hm2
      have hs0 : 0 < Real.sqrt (min (p i) (τ ω) : ℝ≥0) := Real.sqrt_pos.2 hm0
      calc _ ≤ C * (((min (p (i + 1)) (τ ω) : ℝ≥0) : ℝ) - (min (p i) (τ ω) : ℝ≥0)) /
            Real.sqrt (min (p i) (τ ω) : ℝ≥0) :=
            div_le_div₀ (mul_nonneg hC (sub_nonneg.2 hmle)) hS hs0 (h.Dl _ ω hω)
        _ = C * ((((min (p (i + 1)) (τ ω) : ℝ≥0) : ℝ) - (min (p i) (τ ω) : ℝ≥0)) /
            Real.sqrt (min (p i) (τ ω) : ℝ≥0)) := mul_div_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h0 hC
    have he := div_le_div_of_nonneg_left (abs_nonneg ((R (p (i + 1)) ω - W (p (i + 1)) ω) *
      (R (p (i + 1)) ω - R (p i) ω) - (W (p (i + 1)) ω - L (p (i + 1)) ω) *
      (L (p i) ω - L (p (i + 1)) ω))) (NNReal.coe_pos.2 hε) (hDD i)
    linarith
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_range_sub (fun i => (W (p i) ω - L (p i) ω) / (R (p i) ω - L (p i) ω)),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => Real.sqrt (min (p i) (τ ω) : ℝ≥0)),
    Finset.sum_range_sub (fun i => Real.log (R (p i) ω - L (p i) ω))] at hsum
  have hpt : p (2 ^ n) = 1 := pt_top hε1 n
  have hp0 : p 0 = ε := pt_zero ε 1 n
  rw [hpt, hp0] at hsum
  have hX0 : 0 ≤ (W 1 ω - L 1 ω) / (R 1 ω - L 1 ω) :=
    div_nonneg (sub_nonneg.2 (h.LW 1 ω hω)) (sub_nonneg.2 ((h.LW 1 ω hω).trans (h.WR 1 ω hω)))
  have hDε : 0 < R ε ω - L ε ω := by have := hD 0; rwa [hp0] at this
  have hD1 : 0 < R 1 ω - L 1 ω := by have := hD (2 ^ n); rwa [hpt] at this
  have hX1 : (W ε ω - L ε ω) / (R ε ω - L ε ω) ≤ 1 := by
    rw [div_le_one hDε]; linarith [h.WR ε ω hω]
  have hs1 : Real.sqrt (min 1 (τ ω) : ℝ≥0) - Real.sqrt (min ε (τ ω) : ℝ≥0) ≤ 1 := by
    have h3 : Real.sqrt (min 1 (τ ω) : ℝ≥0) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact_mod_cast min_le_left 1 (τ ω)
    linarith [Real.sqrt_nonneg (min ε (τ ω) : ℝ≥0)]
  have hs2 : C * (3 * (Real.sqrt (min 1 (τ ω) : ℝ≥0) - Real.sqrt (min ε (τ ω) : ℝ≥0))) ≤ 3 * C := by
    nlinarith
  rw [Real.log_div hD1.ne' hDε.ne']
  unfold err
  linarith

omit [IsProbabilityMeasure P] in
theorem err_le (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) {ε : ℝ≥0} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {ω : Ω} (hω : ω ∈ E) {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hn : ∀ i < 2 ^ n, ∀ r ∈ Icc (pt ε 1 n i) (pt ε 1 n (i + 1)),
      |(R r ω - W r ω) - (R (pt ε 1 n (i + 1)) ω - W (pt ε 1 n (i + 1)) ω)| ≤ η ∧
      |(W r ω - L r ω) - (W (pt ε 1 n (i + 1)) ω - L (pt ε 1 n (i + 1)) ω)| ≤ η) :
    err L R W ε n ω ≤ η * (4 * K) / ε := by
  unfold err
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ ε.coe_nonneg
  refine (Finset.sum_le_sum fun i hi => h.cell _ _ (pt_mono ε 1 n (Nat.le_succ i)) ω hω η
    (hn i (Finset.mem_range.1 hi))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub (fun i => R (pt ε 1 n i) ω),
    Finset.sum_range_sub' (fun i => L (pt ε 1 n i) ω)]
  refine mul_le_mul_of_nonneg_left ?_ hη
  linarith [(abs_le.1 (h.Rb (pt ε 1 n (2 ^ n)) ω hω)).2, (abs_le.1 (h.Rb (pt ε 1 n 0) ω hω)).1,
    (abs_le.1 (h.Lb (pt ε 1 n (2 ^ n)) ω hω)).1, (abs_le.1 (h.Lb (pt ε 1 n 0) ω hω)).2]

omit [IsProbabilityMeasure P] in
theorem err_tendsto (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) {ε : ℝ≥0} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {ω : Ω} (hω : ω ∈ E) : Tendsto (fun n => err L R W ε n ω) atTop (𝓝 0) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.Rb 0 ω hω)
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  set η := ρ * ε / (4 * K + 1) / 2 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [osc_small ((h.Rc ω hω).sub (h.Wc ω hω)) ε 1 hε1 hη0,
    osc_small ((h.Wc ω hω).sub (h.Lc ω hω)) ε 1 hε1 hη0] with n h1 h2
  have h0 : 0 ≤ err L R W ε n ω := Finset.sum_nonneg fun i _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine (h.err_le hε hε1 hω hη0.le fun i hi r hr => ⟨h1 i hi _ (right_mem_Icc.2
    (pt_mono ε 1 n (Nat.le_succ i))) r hr, h2 i hi _ (right_mem_Icc.2
    (pt_mono ε 1 n (Nat.le_succ i))) r hr⟩).trans_lt ?_
  rw [hη, div_lt_iff₀ hε', div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ two_pos,
    div_lt_iff₀ (by positivity)]
  have : 0 < ρ * ε := by positivity
  nlinarith [mul_nonneg this.le hK]

/-- The clock has bounded expectation on `[ε, 1]`, uniformly in `ε`. -/
theorem integral_log_le (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (h1 : 1 + sL / 2 ≤ -δ) (h2 : δ ≤ 1 + sR / 2) {ε : ℝ≥0} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    Integrable ((E ∩ {ω | ε ≤ τ ω}).indicator fun ω =>
      δ * Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω))) P ∧
    ∫ ω, (E ∩ {ω | ε ≤ τ ω}).indicator (fun ω =>
      δ * Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω))) ω ∂P ≤ 1 + 3 * C := by
  set G := E ∩ {ω | ε ≤ τ ω} with hG
  have hGε := h.Em ε hε
  have hGm : MeasurableSet G := 𝓖.le ε _ hGε
  have hDM : ∀ t, Measurable fun ω => R t ω - L t ω := fun t => (h.Dm t).mono (𝓖.le t) le_rfl
  have hAM : ∀ t, Measurable (A t) := fun t => ((h.mart.stronglyMeasurable t).measurable).mono
    (𝓖.le t) le_rfl
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hεs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε'
  have hsq : ∀ t, ε ≤ t → ∀ ω ∈ G, Real.sqrt ε ≤ R t ω - L t ω := fun t ht ω hω =>
    (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 (le_min ht hω.2))).trans (h.Dl t ω hω.1)
  have hDu : ∀ t, ∀ ω ∈ G, R t ω - L t ω ≤ 2 * K := fun t ω hω => by
    linarith [(abs_le.1 (h.Rb t ω hω.1)).2, (abs_le.1 (h.Lb t ω hω.1)).1]
  set f : Ω → ℝ := G.indicator fun ω => δ * Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω)) with hf
  have hfm : Measurable f :=
    ((Real.measurable_log.comp ((hDM 1).div (hDM ε))).const_mul δ).indicator hGm
  -- the martingale sums
  set Y : ℕ → ℕ → Ω → ℝ := fun n i => G.indicator fun ω =>
    (R (pt ε 1 n i) ω - L (pt ε 1 n i) ω)⁻¹ with hY
  have hple : ∀ n i, ε ≤ pt ε 1 n i := fun n i => (pt_zero ε 1 n).ge.trans
    (pt_mono ε 1 n (Nat.zero_le i))
  have hYm : ∀ n i, Measurable[𝓖 (pt ε 1 n i)] (Y n i) := fun n i =>
    (h.Dm _).inv.indicator (𝓖.mono (hple n i) _ hGε)
  have hYb : ∀ n i ω, |Y n i ω| ≤ (Real.sqrt ε)⁻¹ := fun n i ω => by
    simp only [hY]
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, abs_of_nonneg (inv_nonneg.2 (hεs.le.trans (hsq _ (hple n i) ω hω)))]
      exact inv_anti₀ hεs (hsq _ (hple n i) ω hω)
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  set M : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (2 ^ n),
    Y n i ω * (A (pt ε 1 n (i + 1)) ω - A (pt ε 1 n i) ω) with hM
  have hMt : ∀ n i, Integrable (fun ω => Y n i ω * (A (pt ε 1 n (i + 1)) ω - A (pt ε 1 n i) ω)) P :=
    fun n i => ((h.mart.integrable _).sub (h.mart.integrable _)).bdd_mul
      ((hYm n i).mono (𝓖.le _) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hYb n i ω)
  have hM0 : ∀ n, Integrable (M n) P ∧ ∫ ω, M n ω ∂P = 0 := fun n => by
    refine ⟨integrable_finsetSum _ fun i _ => hMt n i, ?_⟩
    simp only [hM]
    rw [integral_finsetSum _ fun i _ => hMt n i]
    exact Finset.sum_eq_zero fun i _ => integral_mul_incr h.mart (pt_mono ε 1 n (Nat.le_succ i))
      (hYm n i) (hYb n i)
  have hMm : ∀ n, Measurable (M n) := fun n => Finset.measurable_sum _ fun i _ =>
    ((hYm n i).mono (𝓖.le _) le_rfl).mul ((hAM _).sub (hAM _))
  -- `f` is bounded
  have hfb : ∀ ω, |f ω| ≤ δ * |Real.log (2 * K / Real.sqrt ε)| + δ * |Real.log (Real.sqrt ε / (2 * K))| := by
    intro ω
    simp only [hf]
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, abs_mul, abs_of_pos hδ, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have a1 := hsq 1 hε1 ω hω
      have a2 := hsq ε le_rfl ω hω
      have a3 := hDu 1 ω hω
      have a4 := hDu ε ω hω
      have b1 : 0 < R 1 ω - L 1 ω := hεs.trans_le a1
      have b2 : 0 < R ε ω - L ε ω := hεs.trans_le a2
      have bK : 0 < 2 * K := b1.trans_le a3
      have c1 : Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω)) ≤ Real.log (2 * K / Real.sqrt ε) :=
        Real.log_le_log (by positivity) (div_le_div₀ bK.le a3 hεs a2)
      have c2 : Real.log (Real.sqrt ε / (2 * K)) ≤ Real.log ((R 1 ω - L 1 ω) / (R ε ω - L ε ω)) :=
        Real.log_le_log (by positivity) (div_le_div₀ b1.le a1 b2 a4)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (Real.sqrt ε / (2 * K))),
          abs_nonneg (Real.log (2 * K / Real.sqrt ε))]
      · linarith [le_abs_self (Real.log (2 * K / Real.sqrt ε)),
          abs_nonneg (Real.log (Real.sqrt ε / (2 * K)))]
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  have hfi : Integrable f P := bint hfm hfb
  refine ⟨hfi, ?_⟩
  -- the positive part of the error
  set g : ℕ → Ω → ℝ := fun n ω => max 0 (f ω - G.indicator (fun _ => 1 + 3 * C) ω - M n ω) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_const.max ((hfm.sub (measurable_const.indicator hGm)).sub (hMm n))
  have hmesh : ∀ᶠ n : ℕ in atTop, ∀ i < 2 ^ n,
      ((pt ε 1 n (i + 1) : ℝ≥0) : ℝ) - pt ε 1 n i ≤ ε := by
    filter_upwards [osc_step (f := fun t : ℝ≥0 => (t : ℝ)) NNReal.continuous_coe ε 1 hε1 hε']
      with n hn i hi
    exact (le_abs_self _).trans (hn i hi)
  have hgle : ∀ᶠ n in atTop, ∀ ω, g n ω ≤ G.indicator (err L R W ε n) ω := by
    filter_upwards [hmesh] with n hn ω
    have he0 : 0 ≤ err L R W ε n ω := Finset.sum_nonneg fun i _ => by positivity
    simp only [hg, hf, hM, hY]
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      refine max_le he0 ?_
      have := h.pathwise hδ hC h1 h2 hε hε1 hω.1 hω.2 hn
      linarith
    · simp only [indicator_of_notMem hω]; simp
  have hgt : Tendsto (fun n => ∫ ω, g n ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop) (F := g)
      (f := fun _ => 0) (fun _ => 2 * K * (4 * K) / ε)
      (Eventually.of_forall fun n => (hgm n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · simpa using this
    · filter_upwards [hgle] with n hn
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      refine (hn ω).trans ?_
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω]
        refine h.err_le hε hε1 hω.1 (by positivity) fun i _ r _ => ?_
        have q := fun t => (⟨h.LW t ω hω.1, h.WR t ω hω.1, hDu t ω hω⟩ :
          L t ω ≤ W t ω ∧ W t ω ≤ R t ω ∧ R t ω - L t ω ≤ 2 * K)
        obtain ⟨a1, a2, a3⟩ := q r
        obtain ⟨b1, b2, b3⟩ := q (pt ε 1 n (i + 1))
        constructor <;> rw [abs_le] <;> constructor <;> linarith
      · rw [indicator_of_notMem hω]; positivity
    · refine ae_of_all _ fun ω => ?_
      by_cases hω : ω ∈ G
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h.err_tendsto hε hε1 hω.1) (Eventually.of_forall fun n => le_max_left _ _) ?_
        filter_upwards [hgle] with n hn
        have := hn ω
        rwa [indicator_of_mem hω] at this
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hg, hf, hM, hY, indicator_of_notMem hω]
  have hfin : ∀ n, ∫ ω, f ω ∂P ≤ (1 + 3 * C) + ∫ ω, g n ω ∂P := fun n => by
    have hi1 : Integrable (G.indicator fun _ => 1 + 3 * C : Ω → ℝ) P :=
      (integrable_const _).indicator hGm
    have hgi : Integrable (g n) P := (integrable_const 0).sup ((hfi.sub hi1).sub (hM0 n).1)
    have hle : ∀ ω, f ω ≤ (G.indicator (fun _ => 1 + 3 * C) ω + M n ω) + g n ω := fun ω => by
      have := le_max_right 0 (f ω - G.indicator (fun _ => 1 + 3 * C) ω - M n ω)
      show f ω ≤ _ + max 0 (f ω - G.indicator (fun _ => 1 + 3 * C) ω - M n ω)
      linarith
    have hi2 : Integrable (fun ω => G.indicator (fun _ => 1 + 3 * C) ω + M n ω) P :=
      hi1.add (hM0 n).1
    refine (integral_mono hfi (hi2.add hgi) hle).trans ?_
    have e := integral_add hi2 hgi
    simp only [Pi.add_apply]
    rw [e, integral_add hi1 (hM0 n).1, (hM0 n).2, add_zero]
    refine add_le_add_left ?_ _
    rw [integral_indicator_const _ hGm, smul_eq_mul]
    have : P.real G ≤ 1 := measureReal_le_one
    nlinarith
  have := ge_of_tendsto' (tendsto_const_nhds.add hgt) hfin
  simpa using this

/-- **The integer vanishes.** -/
theorem null (h : ShiftData 𝓖 P A W L R S E τ δ sL sR K C) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (h1 : 1 + sL / 2 ≤ -δ) (h2 : δ ≤ 1 + sR / 2) : P E = 0 := by
  set ε : ℕ → ℝ≥0 := fun k => 1 / ((k : ℝ≥0) + 1) with hε
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [hε]; rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left zero_le
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDM : ∀ t, Measurable fun ω => R t ω - L t ω := fun t => (h.Dm t).mono (𝓖.le t) le_rfl
  refine IGBlueprint.Lib.N29_4.fatou_null P h.E0 (Ak := fun k => E ∩ {ω | ε k ≤ τ ω})
    (Y := fun k ω => ENNReal.ofReal (δ * Real.log ((R 1 ω - L 1 ω) / (R (ε k) ω - L (ε k) ω))))
    (K := ENNReal.ofReal (1 + 3 * C)) (fun k => 𝓖.le _ _ (h.Em _ (hε0 k))) (fun k =>
      ((Real.measurable_log.comp ((hDM 1).div (hDM _))).const_mul δ).ennreal_ofReal)
    ENNReal.ofReal_lt_top (fun k => ?_) (ae_of_all _ fun ω hω => ⟨?_, ?_⟩)
  · have hGm : MeasurableSet (E ∩ {ω | ε k ≤ τ ω}) := 𝓖.le _ _ (h.Em _ (hε0 k))
    obtain ⟨hi, hle⟩ := h.integral_log_le hδ hC hK h1 h2 (hε0 k) (hε1 k)
    rw [← lintegral_indicator hGm]
    have e : ∀ ω, (E ∩ {ω | ε k ≤ τ ω}).indicator (fun ω => ENNReal.ofReal
        (δ * Real.log ((R 1 ω - L 1 ω) / (R (ε k) ω - L (ε k) ω)))) ω =
        ENNReal.ofReal ((E ∩ {ω | ε k ≤ τ ω}).indicator (fun ω =>
          δ * Real.log ((R 1 ω - L 1 ω) / (R (ε k) ω - L (ε k) ω))) ω) := fun ω => by
      by_cases hω : ω ∈ E ∩ {ω | ε k ≤ τ ω}
      · simp only [indicator_of_mem hω]
      · simp only [indicator_of_notMem hω, ENNReal.ofReal_zero]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => ?_)]
    · exact ENNReal.ofReal_le_ofReal hle
    · refine indicator_nonneg (fun ω hω => ?_) ω
      have hp : 0 < Real.sqrt (min (ε k) (τ ω) : ℝ≥0) :=
        Real.sqrt_pos.2 (NNReal.coe_pos.2 (lt_min (hε0 k) (h.τ0 ω hω.1)))
      have hD : 0 < R (ε k) ω - L (ε k) ω := hp.trans_le (h.Dl _ ω hω.1)
      refine mul_nonneg hδ.le (Real.log_nonneg ((one_le_div hD).2 ?_))
      have := h.Rm ω hω.1 (hε1 k)
      have := h.La ω hω.1 (hε1 k)
      simp only at *
      linarith
  · have := (tendsto_order.1 hεt).2 (τ ω) (h.τ0 ω hω)
    filter_upwards [this] with k hk
    exact ⟨hω, hk.le⟩
  · refine ENNReal.tendsto_ofReal_nhds_top.2 (Tendsto.const_mul_atTop hδ ?_)
    refine Real.tendsto_log_atTop.comp ?_
    have h1p : 0 < R 1 ω - L 1 ω :=
      (Real.sqrt_pos.2 (NNReal.coe_pos.2 (lt_min one_pos (h.τ0 ω hω)))).trans_le (h.Dl 1 ω hω)
    have hc : Tendsto (fun k => R (ε k) ω - L (ε k) ω) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have := (((h.Rc ω hω).sub (h.Lc ω hω)).tendsto 0).comp hεt
        simp only [Function.comp_def, Pi.sub_apply, h.D0 ω hω] at this
        exact this
      · exact (Real.sqrt_pos.2 (NNReal.coe_pos.2 (lt_min (hε0 k) (h.τ0 ω hω)))).trans_le
          (h.Dl _ ω hω)
    simp only [div_eq_mul_inv]
    exact Tendsto.const_mul_atTop h1p (tendsto_inv_nhdsGT_zero.comp hc)

end ShiftData

end IGBlueprint.Lib.N29_4Fin
