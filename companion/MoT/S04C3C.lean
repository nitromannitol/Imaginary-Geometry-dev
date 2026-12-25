import MoT.S04C3B
import MoT.S04L5A

/-!
# 4.C3, part C: sums over the unit bands

The mass of the bead is at most the sum over the unit bands of (supremum of `e^{λ hat}` on the band) times (mass of the band for the lateral field). The
suprema have moments which decay exponentially (4.L5a), the masses of the bands have bounded moments. `band_moment`: so all is finite, for every order `q > 0`.
The text uses subadditivity for `q ≤ 1` and the triangle inequality in `L^q` for `q > 1`; here Hölder's inequality with a geometric weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

/-- `e^x` in `[0,∞]`. -/
def ee (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by unfold ee; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem ee_rpow (x p : ℝ) : ee x ^ p = ee (x * p) := by unfold ee; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]
theorem ee_top (x : ℝ) : ee x ≠ ⊤ := ENNReal.ofReal_ne_top
theorem ee_mono {x y : ℝ} (h : x ≤ y) : ee x ≤ ee y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem ee_one_le {x : ℝ} (h : 0 ≤ x) : 1 ≤ ee x := by
  have := ee_mono h
  unfold ee at this ⊢; rwa [Real.exp_zero, ENNReal.ofReal_one] at this

theorem ee_sum {ε : ℝ} (hε : 0 < ε) : ∑' n : ℕ, ee (-(ε * n)) < ⊤ := by
  have h : Summable fun n : ℕ => Real.exp (-ε) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have e : ∀ n : ℕ, ee (-(ε * n)) = ENNReal.ofReal (Real.exp (-ε) ^ n) := fun n => by
    unfold ee; rw [← Real.exp_nat_mul]; congr 2; ring
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h]
  exact ENNReal.ofReal_lt_top

/-- Powers of a series, at the cost of a geometric weight. -/
theorem sum_rpow {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ a : ℕ → ℝ≥0∞, (∑' n, a n) ^ q ≤ K * ∑' n : ℕ, ee (ε * n) * a n ^ q := by
  rcases le_or_gt q 1 with h1 | h1
  · refine ⟨1, ENNReal.one_lt_top, fun a => ?_⟩
    rw [one_mul]
    have hf : ∀ s : Finset ℕ, (∑ j ∈ s, a j) ^ q ≤ ∑ j ∈ s, a j ^ q := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [ENNReal.zero_rpow_of_pos hq]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le h1).trans (add_le_add le_rfl ih)
    have ht : Tendsto (fun s : Finset ℕ => (∑ j ∈ s, a j) ^ q) atTop (𝓝 ((∑' j, a j) ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ENNReal.summable.hasSum
    refine (le_of_tendsto' ht fun s => (hf s).trans (ENNReal.sum_le_tsum s)).trans (ENNReal.tsum_le_tsum fun n => ?_)
    exact le_mul_of_one_le_left zero_le (ee_one_le (by positivity))
  · set p := q / (q - 1) with hp
    have hq1 : 0 < q - 1 := by linarith
    have hp0 : 0 < p := div_pos hq hq1
    have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent h1).symm
    set δ := ε / q * p with hδ
    refine ⟨((∑' n : ℕ, ee (-(δ * n))) ^ (1 / p)) ^ q, ?_, fun a => ?_⟩
    · exact ENNReal.rpow_lt_top_of_nonneg hq.le (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ee_sum (by positivity)).ne)
    · have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ) hpq (f := fun n : ℕ => ee (-(ε / q * n)))
        (g := fun n : ℕ => ee (ε / q * n) * a n) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
      simp only [lintegral_count, Pi.mul_apply] at h
      have e1 : ∀ n : ℕ, ee (-(ε / q * n)) * (ee (ε / q * n) * a n) = a n := fun n => by
        rw [← mul_assoc, ← ee_add, neg_add_cancel]; simp [ee]
      have e2 : ∀ n : ℕ, ee (-(ε / q * n)) ^ p = ee (-(δ * n)) := fun n => by rw [ee_rpow, hδ]; congr 1; ring
      have e3 : ∀ n : ℕ, (ee (ε / q * n) * a n) ^ q = ee (ε * n) * a n ^ q := fun n => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ee_rpow]; congr 2; field_simp
      simp only [e1, e2, e3] at h
      calc _ ≤ ((∑' n : ℕ, ee (-(δ * n))) ^ (1 / p) * (∑' n : ℕ, ee (ε * n) * a n ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h hq.le
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul _ (1 / q), one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Two terms. -/
theorem add_rpow {q : ℝ} (hq : 0 < q) (a b : ℝ≥0∞) : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h : a + b ≤ 2 * max a b := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  refine mul_le_mul' le_rfl ?_
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-! ## The suprema -/

/-- The supremum of `e^{-λ R}` on the unit interval number `n`. -/
def sup1 (v c lam : ℝ) (b : Fin 3 → HalfPath) (n : ℕ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (n : ℝ≥0) (n + 1), ENNReal.ofReal (Real.exp (-lam * condPos v c b t))

theorem sup1_meas (v c lam : ℝ) (n : ℕ) : Measurable fun b => sup1 v c lam b n := S04L5A.measurable_sup_exp v c lam _

theorem sup1_rpow {q : ℝ} (hq : 0 < q) (v c lam : ℝ) (b : Fin 3 → HalfPath) (n : ℕ) : sup1 v c lam b n ^ q = sup1 v c (q * lam) b n := by
  unfold sup1
  have h := (ENNReal.orderIsoRpow q hq).map_iSup₂ fun (t : ℝ≥0) (_ : t ∈ Icc (n : ℝ≥0) (n + 1)) => ENNReal.ofReal (Real.exp (-lam * condPos v c b t))
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [h]
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring

theorem sup1_moment {q v c lam : ℝ} (hq : 0 < q) (hv : 0 < v) (hc : 0 < c) (hl : 0 < lam) :
    ∃ (C : ℝ≥0∞) (e : ℝ), C < ⊤ ∧ 0 < e ∧ ∀ n : ℕ, ∫⁻ b, sup1 v c lam b n ^ q ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ C * ee (-(e * n)) := by
  obtain ⟨C, e, he, h⟩ := S04L5A.decay_exp hv (mul_pos hq hl) hc
  refine ⟨ENNReal.ofReal C, e, ENNReal.ofReal_lt_top, he, fun n => ?_⟩
  simp only [sup1_rpow hq]
  refine (h n).trans ?_
  rcases le_or_gt 0 C with h0 | h0
  · rw [ENNReal.ofReal_mul h0, neg_mul]; exact le_rfl
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0.le (Real.exp_pos _).le)]; exact zero_le

/-! ## The bands -/

section
variable {E : Type} [MeasurableSpace E] {r : E → ℝ}

/-- The unit band at position `x`. -/
def bnd (r : E → ℝ) (x : ℝ) : Set E := {z | r z ∈ Icc (Real.exp x) (Real.exp (x + 1))}

theorem bnd_meas (hr : Measurable r) (x : ℝ) : MeasurableSet (bnd r x) := hr measurableSet_Icc

theorem wt_le_sup (v c lam : ℝ) (b : TwoSided) {t : ℝ} (ht : 0 < t) :
    (∃ n : ℕ, t ∈ Icc (Real.exp n) (Real.exp (n + 1)) ∧ wt lam v c b t ≤ sup1 v c lam b.2.2 n) ∨
      ∃ n : ℕ, t ∈ Icc (Real.exp (-(n + 1 : ℝ))) (Real.exp (-(n + 1 : ℝ) + 1)) ∧ wt lam v c b t ≤ sup1 v c lam b.2.1 n := by
  have key : ∀ (β : Fin 3 → HalfPath) (y : ℝ), 0 ≤ y → wt lam v c b t = ENNReal.ofReal (Real.exp (-lam * condPos v c β y.toNNReal)) →
      wt lam v c b t ≤ sup1 v c lam β ⌊y⌋₊ := fun β y hy h => by
    rw [h]
    refine le_iSup₂_of_le (f := fun (t : ℝ≥0) (_ : t ∈ Icc ((⌊y⌋₊ : ℕ) : ℝ≥0) (⌊y⌋₊ + 1)) => ENNReal.ofReal (Real.exp (-lam * condPos v c β t)))
      y.toNNReal ⟨?_, ?_⟩ le_rfl
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hy]; exact Nat.floor_le hy
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hy]; push_cast; exact (Nat.lt_floor_add_one y).le
  set x := Real.log t with hx
  have et : t = Real.exp x := (Real.exp_log ht).symm
  rcases le_or_gt 0 x with h | h
  · refine Or.inl ⟨⌊x⌋₊, ⟨?_, ?_⟩, key _ x h ?_⟩
    · rw [et]; exact Real.exp_le_exp.2 (Nat.floor_le h)
    · rw [et]; exact Real.exp_le_exp.2 (Nat.lt_floor_add_one x).le
    · unfold wt hat; rw [← hx, ite_eq_left h, mul_neg, neg_mul]
  · have h' : 0 ≤ -x := by linarith
    refine Or.inr ⟨⌊-x⌋₊, ⟨?_, ?_⟩, key _ (-x) h' ?_⟩
    · rw [et]; exact Real.exp_le_exp.2 (by linarith [Nat.lt_floor_add_one (-x)])
    · rw [et]; exact Real.exp_le_exp.2 (by linarith [Nat.floor_le h'])
    · unfold wt hat; rw [← hx, ite_eq_right (not_le.2 h), mul_neg, neg_mul]

/-- The mass is at most the sum over the bands. -/
theorem mass_le_sum (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z) (v c lam : ℝ) (b : TwoSided) {A : Set E} (hA : MeasurableSet A) {μ : Measure E}
    (h0 : μ (A ∩ {z | r z = 0}) = 0) :
    ∫⁻ z in A, wt lam v c b (r z) ∂μ ≤
      ∑' n : ℕ, sup1 v c lam b.2.2 n * μ (A ∩ bnd r n) + ∑' n : ℕ, sup1 v c lam b.2.1 n * μ (A ∩ bnd r (-(n + 1 : ℝ))) := by
  set B1 : ℕ → Set E := fun n => (A ∩ bnd r n) ∩ {z | wt lam v c b (r z) ≤ sup1 v c lam b.2.2 n}
  set B2 : ℕ → Set E := fun n => (A ∩ bnd r (-(n + 1 : ℝ))) ∩ {z | wt lam v c b (r z) ≤ sup1 v c lam b.2.1 n}
  have hw : Measurable fun z => wt lam v c b (r z) := (wt_meas lam v c).comp (measurable_const.prodMk hr)
  have hs : A ⊆ (A ∩ {z | r z = 0}) ∪ ((⋃ n, B1 n) ∪ ⋃ n, B2 n) := fun z hz => by
    rcases (hr0 z).eq_or_lt with h | h
    · exact Or.inl ⟨hz, h.symm⟩
    · rcases wt_le_sup v c lam b h with ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨n, ⟨hz, h1⟩, h2⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨n, ⟨hz, h1⟩, h2⟩))
  have one : ∀ (S T : Set E) (k : ℝ≥0∞), MeasurableSet S → S ⊆ T → (∀ z ∈ S, wt lam v c b (r z) ≤ k) →
      ∫⁻ z in S, wt lam v c b (r z) ∂μ ≤ k * μ T := fun S T k _ hST h =>
    (setLIntegral_mono measurable_const h).trans (by rw [setLIntegral_const]; exact mul_le_mul' le_rfl (measure_mono hST))
  have mB1 : ∀ n, MeasurableSet (B1 n) := fun n => (hA.inter (bnd_meas hr _)).inter (measurableSet_le hw measurable_const)
  have mB2 : ∀ n, MeasurableSet (B2 n) := fun n => (hA.inter (bnd_meas hr _)).inter (measurableSet_le hw measurable_const)
  refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_measure_zero _ _ h0, zero_add]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun n => one _ _ _ (mB1 n) inter_subset_left fun z hz => hz.2)
  · exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun n => one _ _ _ (mB2 n) inter_subset_left fun z hz => hz.2)

/-- One half: independent suprema and masses. -/
theorem half_moment {q v c lam : ℝ} (hq : 0 < q) (hv : 0 < v) (hc : 0 < c) (hl : 0 < lam) {S : Type} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {m : ℕ → S → ℝ≥0∞} (hm : ∀ n, Measurable (m n)) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ n, ∫⁻ y, m n y ^ q ∂ν ≤ C) :
    ∫⁻ p, (∑' n, sup1 v c lam p.1 n * m n p.2) ^ q ∂((Measure.pi fun _ : Fin 3 => wiener).prod ν) < ⊤ := by
  obtain ⟨C', e, hC', he, h'⟩ := sup1_moment hq hv hc hl
  obtain ⟨K, hK, hs⟩ := sum_rpow hq (half_pos he)
  have m1 : ∀ n, Measurable fun p : (Fin 3 → HalfPath) × S => sup1 v c lam p.1 n ^ q * m n p.2 ^ q := fun n =>
    (((sup1_meas v c lam n).comp measurable_fst).pow_const q).mul (((hm n).comp measurable_snd).pow_const q)
  calc _ ≤ ∫⁻ p, K * ∑' n : ℕ, ee (e / 2 * n) * (sup1 v c lam p.1 n ^ q * m n p.2 ^ q) ∂((Measure.pi fun _ : Fin 3 => wiener).prod ν) := by
        refine lintegral_mono fun p => (hs _).trans (le_of_eq ?_)
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ = K * ∑' n : ℕ, ee (e / 2 * n) * ((∫⁻ b, sup1 v c lam b n ^ q ∂(Measure.pi fun _ : Fin 3 => wiener)) * ∫⁻ y, m n y ^ q ∂ν) := by
        rw [lintegral_const_mul' _ _ hK.ne, lintegral_tsum fun n => ((m1 n).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun n => ?_
        rw [lintegral_const_mul' _ _ (ee_top _), lintegral_prod_mul ((sup1_meas v c lam n).pow_const q).aemeasurable ((hm n).pow_const q).aemeasurable]
    _ ≤ K * ∑' n : ℕ, C' * C * ee (-(e / 2 * n)) := by
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
        refine (mul_le_mul' le_rfl (mul_le_mul' (h' n) (h n))).trans (le_of_eq ?_)
        rw [show -(e / 2 * n) = e / 2 * n + -(e * n) by ring, ee_add]; ring
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top hK (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC' hC) (ee_sum (half_pos he)))

theorem sum_meas (v c lam q : ℝ) {T S : Type} [MeasurableSpace T] [MeasurableSpace S] {pj : T → Fin 3 → HalfPath} (hpj : Measurable pj)
    {m : ℕ → S → ℝ≥0∞} (hm : ∀ n, Measurable (m n)) : Measurable fun p : T × S => (∑' n, sup1 v c lam (pj p.1) n * m n p.2) ^ q :=
  (Measurable.tsum fun n => ((sup1_meas v c lam n).comp (hpj.comp measurable_fst)).mul ((hm n).comp measurable_snd)).pow_const q

/-- The same with the half path read off a larger sample. -/
theorem half_moment' {q v c lam : ℝ} (hq : 0 < q) (hv : 0 < v) (hc : 0 < c) (hl : 0 < lam) {S : Type} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {T : Type} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {pj : T → Fin 3 → HalfPath}
    (hpj : MeasurePreserving pj τ (Measure.pi fun _ : Fin 3 => wiener))
    {m : ℕ → S → ℝ≥0∞} (hm : ∀ n, Measurable (m n)) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ n, ∫⁻ y, m n y ^ q ∂ν ≤ C) :
    ∫⁻ p, (∑' n, sup1 v c lam (pj p.1) n * m n p.2) ^ q ∂(τ.prod ν) < ⊤ :=
  lt_of_eq_of_lt ((hpj.prod (MeasurePreserving.id ν)).lintegral_comp (sum_meas v c lam q measurable_id hm)) (half_moment hq hv hc hl hm hC h)

/-- Two halves together. -/
theorem two_moment {q v c lam : ℝ} (hq : 0 < q) (hv : 0 < v) (hc : 0 < c) (hl : 0 < lam) {S : Type} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {m m' : ℕ → S → ℝ≥0∞} (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ n, ∫⁻ y, m n y ^ q ∂ν ≤ C) (h' : ∀ n, ∫⁻ y, m' n y ^ q ∂ν ≤ C) :
    ∫⁻ p : TwoSided × S, (∑' n, sup1 v c lam p.1.2.2 n * m n p.2 + ∑' n, sup1 v c lam p.1.2.1 n * m' n p.2) ^ q ∂(twoSided.prod ν) < ⊤ := by
  have p1 : MeasurePreserving (fun b : TwoSided => b.2.2) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
    measurePreserving_snd.comp measurePreserving_snd
  have p2 : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
    measurePreserving_fst.comp measurePreserving_snd
  refine lt_of_le_of_lt (lintegral_mono fun p => add_rpow hq _ _) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top),
    lintegral_add_left (sum_meas v c lam q p1.measurable hm)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
    (ENNReal.add_lt_top.2 ⟨half_moment' hq hv hc hl p1 hm hC h, half_moment' hq hv hc hl p2 hm' hC h'⟩)

/-- **Moments of the total mass** from uniform moments of the unit bands. -/
theorem band_moment {q v c lam : ℝ} (hq : 0 < q) (hv : 0 < v) (hc : 0 < c) (hl : 0 < lam) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z)
    {S : Type} [MeasurableSpace S] {ν : Measure S} [SFinite ν] {A : Set E} (hA : MeasurableSet A) {μ : S → Measure E} (hμ : Measurable μ)
    (h0 : ∀ y, μ y (A ∩ {z | r z = 0}) = 0) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ x : ℝ, ∫⁻ y, μ y (A ∩ bnd r x) ^ q ∂ν ≤ C) :
    ∫⁻ p, (∫⁻ z in A, wt lam v c p.1 (r z) ∂μ p.2) ^ q ∂(twoSided.prod ν) < ⊤ := by
  have mm : ∀ x, Measurable fun y => μ y (A ∩ bnd r x) := fun x => (Measure.measurable_coe (hA.inter (bnd_meas hr x))).comp hμ
  exact lt_of_le_of_lt (lintegral_mono fun p => ENNReal.rpow_le_rpow (mass_le_sum hr hr0 v c lam p.1 hA (h0 _)) hq.le)
    (two_moment (ν := ν) hq hv hc hl (m := fun n y => μ y (A ∩ bnd r n)) (m' := fun n y => μ y (A ∩ bnd r (-(n + 1 : ℝ))))
      (fun n => mm _) (fun n => mm _) hC (fun n => h _) fun n => h _)

end

end MoT.S04C3
