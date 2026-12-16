import IGBlueprint.Profiles
import IGBlueprint.Couplings
import IGBlueprint.Lib.N9_5

/-!
# Node 9.8: the uncentered exponential, and constant densities on assignment events

The definitions `stripSide`, `differenceOnSide`, `fieldDifference`, `assigned` of `S09Tilt` are
restated here with identical bodies (`sSide`, `dSide`, `fd`, `asg`; the Lib file cannot import
`S09Tilt`).

* At the critical data `a = b = λ'` the side values are the constants `±2λ'` (`dSide_crit`), so
  `fd` is a bounded measurable step function of `z` (`measurable_fd`, `abs_fd_le`).
* First part (`part1`). If `μ = weight ν (exp ∫ (D - g) f)` with `μ` a probability law, then
  `weight ν (exp ∫ D f)` has total mass `exp (∫ g f) ≠ 1` (`ne_weight`). With
  `g = 2 · verticalMean λ' λ' = 2 λ' Re z` and a bump source `f ≥ 0` in `0 < Re z < 1/2`
  (`exists_source`), `∫ g f > 0`.
* Second part (`part2`). On an assignment event whose two strip sides are disjoint, the density
  is the constant `exp (∑ 2 sᵢ λ' ∫ fᵢ - ∫ g ∑ fᵢ)` (`against_fd_asg`), and a constant positive
  density gives equal conditional laws (`same_of_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_8

open IGBlueprint IGBlueprint.Lib.N9_5

/-! ### Restated definitions -/

/-- `stripSide` of `S09Tilt` (same body). -/
def sSide (c : Curve) (s : Side) : Set ℂ :=
  {z ∈ points strip | stripToH z ∈ points (incident c s.sign).dom}

/-- `differenceOnSide` of `S09Tilt` (same body). -/
def dSide (k a b : ℝ) (c : Curve) (s : Side) (z : ℂ) : ℝ :=
  let p := incident c s.sign
  let ξ := value (InverseOn p.chart half (pt (stripToH z)))
  let d := ξ.arg / π
  let m := s.select d (1-d)
  2 * s.sign * (lp k + (s.select a b - lp k)*m)

/-- `fieldDifference` of `S09Tilt` (same body). -/
def fd (k a b : ℝ) (c : Curve) (z : ℂ) : ℝ :=
  if z ∈ sSide c .left then dSide k a b c .left z
  else if z ∈ sSide c .right then dSide k a b c .right z else 0

/-- `assigned` of `S09Tilt` (same body). -/
def asg {n : ℕ} (f : Fin n → Test strip) (s : Fin n → Side) : Set Curve :=
  {c | ∀ i, tsupport (f i) ⊆ sSide c (s i)}

/-! ### The critical data -/

theorem lp_pos {k : ℝ} (hk : flowing k) : 0 < lp k := by
  show 0 < Real.pi / Real.sqrt (16 / k)
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 (div_pos (by norm_num) hk.1))

theorem dSide_crit (k : ℝ) (c : Curve) (s : Side) (z : ℂ) :
    dSide k (lp k) (lp k) c s z = 2 * s.sign * lp k := by
  simp only [dSide, Side.select, ite_self, sub_self, zero_mul, add_zero]

theorem isOpen_sSide (c : Curve) (s : Side) : IsOpen (sSide c s) := by
  have hc : Continuous stripToH := by
    show Continuous fun z : ℂ => Complex.I * Complex.exp (-Complex.I * (π : ℂ) * z / 2)
    fun_prop
  exact strip.isOpen.inter ((incident c s.sign).dom.isOpen.preimage hc)

theorem fd_crit (k : ℝ) (c : Curve) :
    fd k (lp k) (lp k) c = fun z => if z ∈ sSide c .left then 2 * Side.left.sign * lp k
      else if z ∈ sSide c .right then 2 * Side.right.sign * lp k else 0 := by
  funext z
  simp only [fd, dSide_crit]

theorem measurable_fd (k : ℝ) (c : Curve) : Measurable (fd k (lp k) (lp k) c) := by
  rw [fd_crit]
  exact Measurable.ite (isOpen_sSide c .left).measurableSet measurable_const
    (Measurable.ite (isOpen_sSide c .right).measurableSet measurable_const measurable_const)

theorem abs_fd_le {k : ℝ} (hk : flowing k) (c : Curve) (z : ℂ) :
    |fd k (lp k) (lp k) c z| ≤ 2 * lp k := by
  have h := lp_pos hk
  simp only [fd_crit]
  split_ifs
  · rw [abs_le]; simp only [Side.sign]; constructor <;> linarith
  · rw [abs_le]; simp only [Side.sign]; constructor <;> linarith
  · rw [abs_zero]; linarith

theorem integrable_test (f : Test strip) : Integrable (fun z => f z) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem integrable_fd {k : ℝ} (hk : flowing k) (c : Curve) (f : Test strip) :
    Integrable (fun z => fd k (lp k) (lp k) c z * f z) :=
  (integrable_test f).bdd_mul (c := 2 * lp k) (measurable_fd k c).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_fd_le hk c z)

theorem vMean_crit (a : ℝ) (z : ℂ) : vMean a a z = a * z.re := by
  unfold vMean; ring

theorem integrable_vm (a : ℝ) (f : Test strip) :
    Integrable (fun z => 2 * vMean a a z * f z) :=
  ((continuous_const.mul (continuous_vMean a a)).mul f.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_left

/-! ### First part: the uncentered exponential has the wrong mass -/

theorem ne_weight {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    (D : X → ℂ → ℝ) (g f : ℂ → ℝ) (hD : ∀ c, Integrable (fun z => D c z * f z))
    (hg : Integrable (fun z => g z * f z)) (hL : (∫ z, g z * f z) ≠ 0)
    (hμ : μ = weight ν (fun c => Real.exp (against (fun z => D c z - g z) f))) :
    μ ≠ weight ν (fun c => Real.exp (against (D c) f)) := by
  intro h
  set L := ∫ z, g z * f z with hLdef
  have e : ∀ c, Real.exp (against (D c) f) =
      Real.exp L * Real.exp (against (fun z => D c z - g z) f) := by
    intro c
    rw [← Real.exp_add]
    congr 1
    unfold against
    rw [show (fun z => (D c z - g z) * f z) = fun z => D c z * f z - g z * f z from
      funext fun z => sub_mul _ _ _, integral_sub (hD c) hg]
    ring
  have hw : ∀ w : X → ℝ, weight ν w univ = ∫⁻ c, ENNReal.ofReal (w c) ∂ν := fun w => by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : μ univ = ENNReal.ofReal (Real.exp L) * μ univ := by
    conv_lhs => rw [h]
    rw [hw, hμ, hw]
    simp_rw [e, ENNReal.ofReal_mul (Real.exp_pos L).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [measure_univ, mul_one, eq_comm, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at h1
  exact hL h1

theorem exists_source : ∃ f : Test strip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧
    tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1 / 2} ∧ 0 < ∫ z, z.re * f z := by
  let b : ContDiffBump ((1 / 4 : ℝ) : ℂ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hb : ∀ z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 8), 0 < z.re ∧ z.re < 1 / 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - ((1 / 4 : ℝ) : ℂ))).trans hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hts : tsupport (b : ℂ → ℝ) = Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 8) := b.tsupport_eq
  have hsub : tsupport (b : ℂ → ℝ) ⊆ (strip : Set ℂ) := by
    rw [hts]
    intro z hz
    have hopen : IsOpen {z : ℂ | |z.re| < 1} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    show z ∈ interior {z : ℂ | |z.re| < 1}
    rw [hopen.interior_eq]
    obtain ⟨h1, h2⟩ := hb z hz
    show |z.re| < 1
    rw [abs_lt]
    constructor <;> linarith
  let f : Test strip := ⟨b, b.contDiff, b.hasCompactSupport, hsub⟩
  have hc : f ((1 / 4 : ℝ) : ℂ) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨f, fun h => ?_, fun z => b.nonneg, ?_, ?_⟩
  · have h0 : f ((1 / 4 : ℝ) : ℂ) = 0 := DFunLike.congr_fun h _
    rw [hc] at h0
    exact one_ne_zero h0
  · show tsupport (b : ℂ → ℝ) ⊆ _
    rw [hts]
    exact hb
  · have hnn : 0 ≤ fun z : ℂ => z.re * f z := fun z => by
      by_cases hz : f z = 0
      · simp [hz]
      · have hz2 : z ∈ tsupport (b : ℂ → ℝ) := subset_tsupport _ hz
        rw [hts] at hz2
        exact mul_nonneg (hb z hz2).1.le b.nonneg
    have hint : Integrable (fun z : ℂ => z.re * f z) :=
      (Complex.continuous_re.mul f.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_left
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume ((1 / 4 : ℝ) : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 16)) (measure_mono fun z hz => ?_)
    have hz' : z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 8) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz)
    have h1 : f z = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    show z.re * f z ≠ 0
    rw [h1, mul_one]
    exact (hb z hz').1.ne'

theorem crit_L {a : ℝ} (ha : 0 < a) (f : Test strip) (hpos : 0 < ∫ z, z.re * f z) :
    (∫ z, 2 * vMean a a z * f z) ≠ 0 := by
  have e : ∫ z, 2 * vMean a a z * f z = 2 * a * ∫ z, z.re * f z := by
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [vMean_crit]
    ring
  rw [e]
  exact (mul_pos (mul_pos two_pos ha) hpos).ne'

/-- **First part of 9.8**, from the density identity of 9.5 at the critical data. -/
theorem part1 {k : ℝ} (hk : flowing k) (up down : Test strip → Measure Curve)
    (h95 : ∀ f : Test strip, IsProbabilityMeasure (up f) ∧ IsProbabilityMeasure (down f) ∧
      up f = weight (down f) (fun c => Real.exp (against
        (fun z => fd k (lp k) (lp k) c z - 2 * vMean (lp k) (lp k) z) f))) :
    ∃ f : Test strip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧ tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1 / 2} ∧
      up f ≠ weight (down f) (fun c => Real.exp (against (fd k (lp k) (lp k) c) f)) := by
  obtain ⟨f, hf0, hfn, hfs, hpos⟩ := exists_source
  refine ⟨f, hf0, hfn, hfs, ?_⟩
  obtain ⟨h1, -, h3⟩ := h95 f
  exact ne_weight (fun c => fd k (lp k) (lp k) c) (fun z => 2 * vMean (lp k) (lp k) z) f
    (fun c => integrable_fd hk c f) (integrable_vm _ f) (crit_L (lp_pos hk) f hpos) h3

/-! ### Second part: constant density on an assignment event -/

theorem same_of_const {X : Type} [MeasurableSpace X] {μ ν : Measure X} {r : X → ℝ} {A : Set X}
    (hA : MeasurableSet A) {C : ℝ} (hC : 0 < C) (hr : ∀ᵐ c ∂ν, c ∈ A → r c = C)
    (hμ : μ = weight ν r) :
    (0 < μ A ↔ 0 < ν A) ∧ (0 < μ A → normalize (μ.restrict A) = normalize (ν.restrict A)) := by
  have hres : μ.restrict A = ENNReal.ofReal C • ν.restrict A := by
    rw [hμ, weight, restrict_withDensity hA, ← withDensity_const]
    refine withDensity_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hA).2 hr] with c hc
    rw [hc]
  have hAeq : μ A = ENNReal.ofReal C * ν A := by
    rw [← Measure.restrict_apply_univ, hres, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul]
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  have hCt : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_, fun _ => ?_⟩
  · rw [hAeq, ENNReal.mul_pos_iff]
    exact ⟨fun h => h.2, fun h => ⟨ENNReal.ofReal_pos.2 hC, h⟩⟩
  · rw [hres]
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt),
      mul_comm (ENNReal.ofReal C)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, mul_one]

theorem coe_sum {n : ℕ} (f : Fin n → Test strip) (z : ℂ) : (∑ i, f i) z = ∑ i, f i z := by
  have h : ∀ S : Finset (Fin n), (∑ i ∈ S, f i) z = ∑ i ∈ S, f i z := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  exact h Finset.univ

theorem fd_of_mem {k : ℝ} {c : Curve} (hd : Disjoint (sSide c .left) (sSide c .right)) {z : ℂ} :
    ∀ t : Side, z ∈ sSide c t → fd k (lp k) (lp k) c z = 2 * t.sign * lp k
  | .left, h => by
      rw [fd_crit]
      simp [h]
  | .right, h => by
      have h' : z ∉ sSide c .left := fun hl => Set.disjoint_left.1 hd hl h
      rw [fd_crit]
      simp [h, h']

theorem against_fd_asg {k : ℝ} {n : ℕ} (f : Fin n → Test strip) (s : Fin n → Side) {c : Curve}
    (hc : c ∈ asg f s) (hd : Disjoint (sSide c .left) (sSide c .right)) :
    against (fd k (lp k) (lp k) c) ⇑(∑ i, f i : Test strip) =
      ∑ i, 2 * (s i).sign * lp k * ∫ z, f i z := by
  have hpt : ∀ i z, fd k (lp k) (lp k) c z * f i z = 2 * (s i).sign * lp k * f i z := by
    intro i z
    by_cases hz : f i z = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [fd_of_mem hd (s i) (hc i (subset_tsupport _ hz))]
  unfold against
  have e : (fun z => fd k (lp k) (lp k) c z * (∑ i, f i) z) =
      fun z => ∑ i, 2 * (s i).sign * lp k * f i z := funext fun z => by
    rw [coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hpt i z
  rw [e, integral_finset_sum _ (fun i _ => (integrable_test (f i)).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- **Second part of 9.8**, given the density identity of 9.5, measurability of the assignment
event and disjointness of the two strip sides almost surely. -/
theorem part2 {k : ℝ} (hk : flowing k) {n : ℕ} (f : Fin n → Test strip) (s : Fin n → Side)
    {μ ν : Measure Curve}
    (hμ : μ = weight ν (fun c => Real.exp (against
      (fun z => fd k (lp k) (lp k) c z - 2 * vMean (lp k) (lp k) z) ⇑(∑ i, f i : Test strip))))
    (hA : MeasurableSet (asg f s))
    (hd : ∀ᵐ c ∂ν, Disjoint (sSide c .left) (sSide c .right)) :
    (0 < μ (asg f s) ↔ 0 < ν (asg f s)) ∧
      (0 < μ (asg f s) → normalize (μ.restrict (asg f s)) = normalize (ν.restrict (asg f s))) := by
  refine same_of_const hA (Real.exp_pos ((∑ i, 2 * (s i).sign * lp k * ∫ z, f i z) -
    ∫ z, 2 * vMean (lp k) (lp k) z * (∑ i, f i) z)) ?_ hμ
  filter_upwards [hd] with c hc hcA
  have h1 := against_fd_asg (k := k) f s hcA hc
  unfold against at h1
  have e : against (fun z => fd k (lp k) (lp k) c z - 2 * vMean (lp k) (lp k) z)
      ⇑(∑ i, f i : Test strip) =
      (∑ i, 2 * (s i).sign * lp k * ∫ z, f i z) -
        ∫ z, 2 * vMean (lp k) (lp k) z * (∑ i, f i) z := by
    unfold against
    rw [← h1, ← integral_sub (integrable_fd hk c _) (integrable_vm _ _)]
    congr 1
    funext z
    ring
  show Real.exp _ = _
  rw [e]

end IGBlueprint.Lib.N9_8
