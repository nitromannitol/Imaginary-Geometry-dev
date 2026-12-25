import MoT.S03A1AB
import MoT.S03A1ADef

/-!
# A1a, part C: the general estimate with thick points

`thick_core`: for two regularizations `W 1`, `W 2` of a log-correlated field (`ThickPair`), the integrals
of `f` against the two Wick exponentials differ in `L¹` by the second moment on the good event
`{W 0 ≤ τ}`, plus the mean off the good event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {S : Set T}
  {l C L : ℝ} {δ : T → T → ℝ} {W : Fin 3 → T → Ω → ℝ}

/-- The difference of the two Wick exponentials. -/
def wdiff (c : ℝ) (P : Measure Ω) (W : Fin 3 → T → Ω → ℝ) (t : T) (ω : Ω) : ℝ :=
  wick c P (W 1 t) ω - wick c P (W 2 t) ω

/-- Its part on the good event. -/
def gd (c τ : ℝ) (P : Measure Ω) (W : Fin 3 → T → Ω → ℝ) (t : T) (ω : Ω) : ℝ :=
  {ω | W 0 t ω ≤ τ}.indicator (wdiff c P W t) ω

/-- Its part off the good event. -/
def bd (c τ : ℝ) (P : Measure Ω) (W : Fin 3 → T → Ω → ℝ) (t : T) (ω : Ω) : ℝ :=
  {ω | τ < W 0 t ω}.indicator (wdiff c P W t) ω

omit [MeasurableSpace T] in
theorem gd_add_bd (c τ : ℝ) (t : T) (ω : Ω) : gd c τ P W t ω + bd c τ P W t ω = wdiff c P W t ω := by
  unfold gd bd
  by_cases h : W 0 t ω ≤ τ
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by exact not_lt.2 h), add_zero]
  · rw [indicator_of_notMem (by exact h), indicator_of_mem (by exact not_le.1 h), zero_add]

/-- The process of a `ThickPair` on `S`. -/
def proc (S : Set T) (W : Fin 3 → T → Ω → ℝ) (p : Fin 3 × S) (ω : Ω) : ℝ := W p.1 p.2 ω

namespace ThickPair
variable (H : ThickPair P S l C L δ W)
include H

theorem mt (i : Fin 3) (t : T) : Measurable (W i t) := (H.meas i).comp measurable_prodMk_left

theorem hX : IsGaussianProcess (proc S W) P := H.gauss
theorem hm (p : Fin 3 × S) : Measurable (proc S W p) := H.mt _ _
theorem h0 (p : Fin 3 × S) : ∫ ω, proc S W p ω ∂P = 0 := H.mean _ _ p.2.2
theorem prob : IsProbabilityMeasure P := H.gauss.isProbabilityMeasure

theorem meas_wick (c : ℝ) (i : Fin 3) : Measurable fun p : T × Ω => wick c P (W i p.1) p.2 := by
  have := H.prob
  have h1 : Measurable fun t => ∫ ω, W i t ω ∂P :=
    ((H.meas i).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have h2 : Measurable fun t => cov[W i t, W i t; P] := by
    unfold covariance
    have h3 : Measurable fun p : T × Ω => (W i p.1 p.2 - ∫ ω, W i p.1 ω ∂P) *
        (W i p.1 p.2 - ∫ ω, W i p.1 ω ∂P) :=
      ((H.meas i).sub (h1.comp measurable_fst)).mul ((H.meas i).sub (h1.comp measurable_fst))
    exact (h3.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  unfold wick
  exact Real.measurable_exp.comp (((H.meas i).const_mul c).sub
    (((h2.comp measurable_fst).const_mul _).div_const _))

theorem meas_wdiff (c : ℝ) : Measurable fun p : T × Ω => wdiff c P W p.1 p.2 :=
  (H.meas_wick c 1).sub (H.meas_wick c 2)

theorem meas_gd (c τ : ℝ) : Measurable fun p : T × Ω => gd c τ P W p.1 p.2 := by
  have h : MeasurableSet {p : T × Ω | W 0 p.1 p.2 ≤ τ} := measurableSet_le (H.meas 0) measurable_const
  exact (H.meas_wdiff c).indicator h

theorem meas_bd (c τ : ℝ) : Measurable fun p : T × Ω => bd c τ P W p.1 p.2 := by
  have h : MeasurableSet {p : T × Ω | τ < W 0 p.1 p.2} := measurableSet_lt measurable_const (H.meas 0)
  exact (H.meas_wdiff c).indicator h

theorem int_wick (c : ℝ) (i : Fin 3) {t : T} (ht : t ∈ S) :
    Integrable (wick c P (W i t)) P ∧ ∫ ω, wick c P (W i t) ω ∂P = 1 :=
  wick_one H.hX H.hm H.h0 (i, ⟨t, ht⟩) c

/-! ### Two points -/

/-- `φ_{ij}(t,u)`. -/
theorem phi_int (c τ : ℝ) (i j : Fin 3) {t u : T} (ht : t ∈ S) (hu : u ∈ S) :
    Integrable ({ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator
      fun ω => wick c P (W i t) ω * wick c P (W j u) ω) P :=
  (integrable_wick_mul H.hX H.hm H.h0 (i, ⟨t, ht⟩) (j, ⟨u, hu⟩) c c).indicator
    ((measurableSet_le (H.mt 0 t) measurable_const).inter (measurableSet_le (H.mt 0 u) measurable_const))

omit H [MeasurableSpace T] in
theorem gd_mul (c τ : ℝ) (t u : T) (ω : Ω) : gd c τ P W t ω * gd c τ P W u ω =
    {ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator (fun ω => wick c P (W 1 t) ω * wick c P (W 1 u) ω) ω -
    {ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator (fun ω => wick c P (W 2 t) ω * wick c P (W 1 u) ω) ω -
    ({ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator (fun ω => wick c P (W 1 t) ω * wick c P (W 2 u) ω) ω -
    {ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator (fun ω => wick c P (W 2 t) ω * wick c P (W 2 u) ω) ω) := by
  unfold gd wdiff
  by_cases h1 : W 0 t ω ≤ τ <;> by_cases h2 : W 0 u ω ≤ τ <;> simp [indicator, h1, h2]
  ring

theorem int_gd_mul (c τ : ℝ) {t u : T} (ht : t ∈ S) (hu : u ∈ S) :
    Integrable (fun ω => gd c τ P W t ω * gd c τ P W u ω) P := by
  simp_rw [gd_mul]
  exact ((H.phi_int c τ 1 1 ht hu).sub (H.phi_int c τ 2 1 ht hu)).sub
    ((H.phi_int c τ 1 2 ht hu).sub (H.phi_int c τ 2 2 ht hu))

theorem phi_bd {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) (i j : Fin 2) {t u : T} (ht : t ∈ S) (hu : u ∈ S) :
    phi c τ P (proc S W) (i.succ, ⟨t, ht⟩) (j.succ, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) ≤
      big c C (l * L) τ :=
  phi_le H.hX H.hm H.h0 hc _ _ _ _ (H.cmp i j t ht u hu) (H.var_le t ht) (H.coarse_ge t ht i)

/-- The second moment on the good event, with absolute values. -/
theorem abs_cross {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) {t u : T} (ht : t ∈ S) (hu : u ∈ S) :
    ∫ ω, |gd c τ P W t ω * gd c τ P W u ω| ∂P ≤ 4 * big c C (l * L) τ := by
  have e := fun i j => H.phi_int c τ i j ht hu
  have hn : ∀ i j ω, 0 ≤ {ω | W 0 t ω ≤ τ ∧ W 0 u ω ≤ τ}.indicator
      (fun ω => wick c P (W i t) ω * wick c P (W j u) ω) ω := fun i j ω =>
    indicator_nonneg (fun _ _ => (mul_pos (wick_pos _ _ _) (wick_pos _ _ _)).le) ω
  have h11 := H.phi_bd hc τ 0 0 ht hu
  have h21 := H.phi_bd hc τ 1 0 ht hu
  have h12 := H.phi_bd hc τ 0 1 ht hu
  have h22 := H.phi_bd hc τ 1 1 ht hu
  have key := integral_mono (μ := P) (f := fun ω => |gd c τ P W t ω * gd c τ P W u ω|)
    (H.int_gd_mul c τ ht hu).abs (((e 1 1).add (e 2 1)).add ((e 1 2).add (e 2 2))) fun ω => by
      have a := hn 1 1 ω
      have b := hn 2 1 ω
      have c' := hn 1 2 ω
      have d := hn 2 2 ω
      simp only [Pi.add_apply]
      rw [gd_mul, abs_le]
      constructor <;> linarith
  refine key.trans ?_
  rw [integral_add' ((e 1 1).add (e 2 1)) ((e 1 2).add (e 2 2)), integral_add' (e 1 1) (e 2 1),
    integral_add' (e 1 2) (e 2 2)]
  change phi c τ P (proc S W) (1, ⟨t, ht⟩) (1, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) +
    phi c τ P (proc S W) (2, ⟨t, ht⟩) (1, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) +
    (phi c τ P (proc S W) (1, ⟨t, ht⟩) (2, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) +
    phi c τ P (proc S W) (2, ⟨t, ht⟩) (2, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩)) ≤ _
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h11 h21 h12 h22
  linarith

end ThickPair

/-- The constant of the two-point estimate. -/
def cst (c C : ℝ) : ℝ := 4 + 2 * ((c ^ 2 + c) * C * Real.exp (c ^ 2 * C))

theorem ThickPair.cross (H : ThickPair P S l C L δ W) {c : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (τ : ℝ)
    {t u : T} (ht : t ∈ S) (hu : u ∈ S) :
    |∫ ω, gd c τ P W t ω * gd c τ P W u ω ∂P| ≤ cst c C * big c C (l * L) τ * δ t u := by
  have hB := big_pos c C (l * L) τ
  set E := (c ^ 2 + c) * C * Real.exp (c ^ 2 * C) with hE
  have hE0 : 0 ≤ E := by positivity
  rcases H.far t ht u hu with h | h
  · have h1 := H.abs_cross hc τ ht hu
    have h2 := abs_integral_le_integral_abs (μ := P) (f := fun ω => gd c τ P W t ω * gd c τ P W u ω)
    rw [h, mul_one]
    refine h2.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hB.le))
    unfold cst; linarith
  have e := fun i j => H.phi_int c τ i j ht hu
  have s : ∫ ω, gd c τ P W t ω * gd c τ P W u ω ∂P =
      phi c τ P (proc S W) (1, ⟨t, ht⟩) (1, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) -
      phi c τ P (proc S W) (2, ⟨t, ht⟩) (1, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) -
      (phi c τ P (proc S W) (1, ⟨t, ht⟩) (2, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) -
      phi c τ P (proc S W) (2, ⟨t, ht⟩) (2, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩)) :=
    (integral_congr_ae (Eventually.of_forall fun ω => ThickPair.gd_mul c τ t u ω)).trans
      ((integral_sub' ((e 1 1).sub (e 2 1)) ((e 1 2).sub (e 2 2))).trans
        (congrArg₂ (· - ·) (integral_sub' (e 1 1) (e 2 1)) (integral_sub' (e 1 2) (e 2 2))))
  rw [s]
  have k : ∀ j : Fin 2, |phi c τ P (proc S W) (1, ⟨t, ht⟩) (j.succ, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩) -
      phi c τ P (proc S W) (2, ⟨t, ht⟩) (j.succ, ⟨u, hu⟩) (0, ⟨t, ht⟩) (0, ⟨u, hu⟩)| ≤
      E * δ t u * big c C (l * L) τ := fun j => by
    refine phi_diff H.hX H.hm H.h0 hc hC (H.δ_nonneg t u) (H.δ_le t u) _ _ _ _ _
      (H.cmp 1 j t ht u hu) ?_ (H.var_le t ht) (H.var_le u hu) (H.var_ge u hu) (H.coarse_ge t ht 1)
      (H.coarse_ge u hu j) (H.coarse_eq t ht) (h j.succ) ?_
    · have h3 := H.cmp j 1 u hu t ht
      rw [covariance_comm] at h3
      exact h3
    · have h3 := h 0
      rw [covariance_comm (W 1 t), covariance_comm (W 2 t)] at h3
      exact h3
  have k1 := abs_le.1 (k 0)
  have k2 := abs_le.1 (k 1)
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at k1 k2
  have h4 : cst c C * big c C (l * L) τ * δ t u =
      4 * (big c C (l * L) τ * δ t u) + 2 * (E * δ t u * big c C (l * L) τ) := by
    unfold cst; rw [← hE]; ring
  have h5 : 0 ≤ big c C (l * L) τ * δ t u := mul_nonneg hB.le (H.δ_nonneg t u)
  rw [h4, abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-! ### One point -/

/-- The mean off the good event. -/
theorem ThickPair.abs_bd (H : ThickPair P S l C L δ W) {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) (τ : ℝ)
    {t : T} (ht : t ∈ S) : Integrable (bd c τ P W t) P ∧
      ∫ ω, |bd c τ P W t ω| ∂P ≤
        2 * Real.exp (-θ * (τ - c * (l * L + C)) + θ ^ 2 * (l * L + C) / 2) := by
  have hS : MeasurableSet {ω | τ < W 0 t ω} := measurableSet_lt measurable_const (H.mt 0 t)
  have e := fun i => (H.int_wick c i ht).1.indicator hS
  have hb : ∀ i : Fin 2, ∫ ω, {ω | τ < W 0 t ω}.indicator (wick c P (W i.succ t)) ω ∂P ≤
      Real.exp (-θ * (τ - c * (l * L + C)) + θ ^ 2 * (l * L + C) / 2) := fun i => by
    have h1 := one_point H.hX H.hm H.h0 (i.succ, ⟨t, ht⟩) (0, ⟨t, ht⟩) c τ
    have h2 := tail_ge H.hX H.hm H.h0 (0, ⟨t, ht⟩) hθ
      (τ - c * cov[proc S W (0, ⟨t, ht⟩), proc S W (i.succ, ⟨t, ht⟩); P])
    refine (h1.trans_le h2).trans (Real.exp_le_exp.2 ?_)
    have h3 : cov[proc S W (0, ⟨t, ht⟩), proc S W (i.succ, ⟨t, ht⟩); P] ≤ l * L + C := H.coarse_le t ht i
    have h4 : cov[proc S W (0, ⟨t, ht⟩), proc S W (0, ⟨t, ht⟩); P] ≤ l * L + C := H.var_le t ht
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hθ hc)
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg θ)
    linarith
  have hi : Integrable (bd c τ P W t) P := by
    refine ((e 1).sub (e 2)).congr (Eventually.of_forall fun ω => ?_)
    unfold bd wdiff
    by_cases h : τ < W 0 t ω <;> simp [indicator, h]
  refine ⟨hi, ?_⟩
  have key := integral_mono (μ := P) (f := fun ω => |bd c τ P W t ω|) hi.abs ((e 1).add (e 2)) fun ω => by
    have p1 := wick_pos (P := P) c (W 1 t) ω
    have p2 := wick_pos (P := P) c (W 2 t) ω
    unfold bd wdiff
    by_cases h : τ < W 0 t ω
    · simp only [indicator, mem_ofPred_eq, h, ite_true, Pi.add_apply]
      rw [abs_le]; constructor <;> linarith
    · simp [indicator, h]
  refine key.trans ?_
  rw [integral_add' (e 1) (e 2), two_mul]
  exact add_le_add (hb 0) (hb 1)

end MoT.S03A1A
