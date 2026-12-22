import IGBlueprint.Lib.N22_1FinPolar
import LQGMetric.Field.MarkovVer2Riesz
import IGBlueprint.S21Entrance

/-!
# Node 22.1: unit tests of vanishing variance at the origin

`nearTest n` is an average of `4ⁿ` rescaled radial bumps of mass one with disjoint supports near
the origin. Off a connected set through the origin its pairing with a smooth function costs at most
a constant times `4⁻ⁿ` times the energy (`nearTest_bound`), and its support shrinks to the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology QuantumZipper
open scoped Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric

/-- the profile, supported in `(1, 2)` -/
def prof : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem prof_zero {x : ℝ} (hx : prof x ≠ 0) : 1 < x ∧ x < 2 := by
  have h : x ∈ Function.support prof := hx
  rw [prof.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  have e : prof.rOut = 1 / 2 := rfl
  rw [e] at h
  constructor <;> linarith [h.1, h.2]

/-- the unnormalised bump -/
def bump0 (z : ℂ) : ℝ := prof (‖z‖ ^ 2)

theorem contDiff_bump0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump0 :=
  prof.contDiff.comp (contDiff_norm_sq ℝ)

theorem bump0_support {z : ℂ} (hz : bump0 z ≠ 0) : ‖z‖ ≤ 2 := by
  have h := (prof_zero hz).2
  nlinarith [norm_nonneg z]

theorem hcs_bump0 : HasCompactSupport bump0 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun x hx => by
    by_contra h
    exact hx (by simpa using bump0_support h)

theorem bump0_nonneg (z : ℂ) : 0 ≤ bump0 z := prof.nonneg

/-- the mass of the bump -/
def bmass : ℝ := ∫ z, bump0 z

theorem bmass_pos : 0 < bmass := by
  refine contDiff_bump0.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs_bump0
    bump0_nonneg (x := ((Real.sqrt (3 / 2) : ℝ) : ℂ)) ?_
  unfold bump0
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  rw [prof.one_of_mem_closedBall (by simp [prof])]
  exact one_ne_zero

/-- the radial profile at scale `2⁻ⁱ` -/
def wI (i : ℕ) (s : ℝ) : ℝ := bmass⁻¹ * 4 ^ i * prof (4 ^ i * s ^ 2)

theorem wI_norm (i : ℕ) (z : ℂ) : wI i ‖z‖ = bmass⁻¹ * 4 ^ i * bump0 ((2 : ℝ) ^ i • z) := by
  unfold wI bump0
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, ← pow_mul, mul_comm i 2,
    pow_mul]
  norm_num

theorem wI_cont (i : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => wI i ‖z‖ := by
  simp only [wI_norm]
  exact contDiff_const.mul (contDiff_bump0.comp (contDiff_const_smul _))

theorem wI_supp {i : ℕ} {s : ℝ} (h : wI i s ≠ 0) : 1 < 4 ^ i * s ^ 2 ∧ 4 ^ i * s ^ 2 < 2 :=
  prof_zero fun h0 => h (by unfold wI; rw [h0, mul_zero])

theorem wI_disj {i j : ℕ} (hij : i ≠ j) (s : ℝ) : wI i s * wI j s = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have hi := wI_supp h1
  have hj := wI_supp h2
  have key : ∀ {a b : ℕ}, a < b → 4 ^ a * s ^ 2 > 1 → 4 ^ b * s ^ 2 < 2 → False := by
    intro a b hab h3 h4
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h5 : (4 : ℝ) ≤ 4 ^ (c + 1) := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (c + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h6 : (4 : ℝ) ^ (a + c + 1) * s ^ 2 = 4 ^ (c + 1) * (4 ^ a * s ^ 2) := by ring
    rw [h6] at h4
    nlinarith
  rcases lt_or_gt_of_ne hij with h3 | h3
  · exact key h3 hi.1 hj.2
  · exact key h3 hj.1 hi.2

theorem integral_scale (i : ℕ) (g : ℂ → ℝ) :
    ∫ z : ℂ, g ((2 : ℝ) ^ i • z) = (4 ^ i : ℝ)⁻¹ * ∫ z, g z := by
  rw [Measure.integral_comp_smul, Complex.finrank_real_complex, abs_of_pos (by positivity),
    smul_eq_mul, ← pow_mul, mul_comm i 2, pow_mul]
  norm_num

theorem integral_wI (i : ℕ) : ∫ z : ℂ, wI i ‖z‖ = 1 := by
  simp only [wI_norm]
  rw [integral_const_mul, integral_scale i bump0]
  show bmass⁻¹ * 4 ^ i * ((4 ^ i : ℝ)⁻¹ * bmass) = 1
  have := bmass_pos
  field_simp

/-- the cost of one bump -/
def bcost : ℝ := ∫ z : ℂ, (‖z‖ * wI 0 ‖z‖) ^ 2

theorem cost_wI (i : ℕ) : ∫ z : ℂ, (‖z‖ * wI i ‖z‖) ^ 2 = bcost := by
  have e : ∀ z : ℂ, (‖z‖ * wI i ‖z‖) ^ 2 =
      4 ^ i * (fun z : ℂ => (‖z‖ * wI 0 ‖z‖) ^ 2) ((2 : ℝ) ^ i • z) := fun z => by
    simp only [wI_norm, pow_zero, one_smul, mul_one]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (4 : ℝ) ^ i = (2 ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; ring
  simp only [e]
  rw [integral_const_mul, integral_scale i fun z : ℂ => (‖z‖ * wI 0 ‖z‖) ^ 2]
  unfold bcost
  field_simp

/-- the averaged profile -/
def wN (n : ℕ) (s : ℝ) : ℝ := (4 ^ n : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n (n + 4 ^ n), wI i s

theorem wN_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => wN n ‖z‖ :=
  contDiff_const.mul (ContDiff.sum fun i _ => wI_cont i)

theorem wN_supp {n : ℕ} {s : ℝ} (h : wN n s ≠ 0) : 4 ^ n * s ^ 2 < 2 := by
  have h1 : ∑ i ∈ Finset.Ico n (n + 4 ^ n), wI i s ≠ 0 := fun h0 => h (by
    unfold wN; rw [h0, mul_zero])
  obtain ⟨i, hi, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine lt_of_le_of_lt ?_ (wI_supp h2).2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.1 hi).1)
    (sq_nonneg s)

theorem hcs_wI (i : ℕ) : HasCompactSupport fun z : ℂ => wI i ‖z‖ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun x hx => by
    by_contra h
    refine hx ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (wI_supp h).2
    have h2 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

theorem hcs_wN (n : ℕ) : HasCompactSupport fun z : ℂ => wN n ‖z‖ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun x hx => by
    by_contra h
    refine hx ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := wN_supp h
    have h2 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

/-- **The test near the origin.** -/
def nearTest (n : ℕ) : TestC := ⟨fun z => wN n ‖z‖, wN_smooth n, hcs_wN n, subset_univ _⟩

theorem nearTest_apply (n : ℕ) (z : ℂ) : nearTest n z = wN n ‖z‖ := rfl

theorem mass_nearTest (n : ℕ) : mass (nearTest n) = 1 := by
  show ∫ z : ℂ, wN n ‖z‖ = 1
  unfold wN
  rw [integral_const_mul, integral_finset_sum _ fun i _ =>
    (wI_cont i).continuous.integrable_of_hasCompactSupport (hcs_wI i)]
  simp only [integral_wI, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul,
    mul_one]
  push_cast
  field_simp

theorem nearTest_supp {n : ℕ} {z : ℂ} (h : nearTest n z ≠ 0) : 4 ^ n * ‖z‖ ^ 2 < 2 := wN_supp h

attribute [local irreducible] wI

theorem integral_sq_sum_disj {ι : Type*} (I : Finset ι) {a : ι → ℂ → ℝ}
    (hd : ∀ i j, i ≠ j → ∀ z, a i z * a j z = 0) (hi : ∀ i, Integrable fun z => a i z ^ 2) :
    ∫ z, (∑ i ∈ I, a i z) ^ 2 = ∑ i ∈ I, ∫ z, a i z ^ 2 := by
  classical
  rw [← integral_finset_sum I fun i _ => hi i]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (∑ i ∈ I, a i z) ^ 2 = ∑ i ∈ I, a i z ^ 2
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => hd i j hj.symm z) (fun h => absurd hi h), sq]

theorem integrable_cost (i : ℕ) : Integrable fun z : ℂ => (‖z‖ * wI i ‖z‖) ^ 2 := by
  have h1 : Continuous fun z : ℂ => (‖z‖ * wI i ‖z‖) ^ 2 :=
    (continuous_norm.mul (wI_cont i).continuous).pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hcs_wI i).isCompact fun z hz => ?_
  have h3 : wI i ‖z‖ = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z : ℂ => wI i ‖z‖) hz
  rw [h3, mul_zero, sq, mul_zero]

theorem cost_wN (n : ℕ) : ∫ z : ℂ, (‖z‖ * wN n ‖z‖) ^ 2 = (4 ^ n : ℝ)⁻¹ * bcost := by
  have e : ∀ z : ℂ, (‖z‖ * wN n ‖z‖) ^ 2 =
      (4 ^ n : ℝ)⁻¹ ^ 2 * (∑ i ∈ Finset.Ico n (n + 4 ^ n), ‖z‖ * wI i ‖z‖) ^ 2 := fun z => by
    unfold wN
    rw [← Finset.mul_sum]; ring
  simp only [e]
  rw [integral_const_mul, integral_sq_sum_disj _ (fun i j hij z => by
    rw [mul_mul_mul_comm, wI_disj hij, mul_zero]) integrable_cost]
  simp only [cost_wI, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
  push_cast
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [sq, mul_assoc, inv_mul_cancel_left₀ h4]

attribute [local irreducible] wN

/-- **The variance of the tests near the origin.** -/
theorem nearTest_bound {K : Set ℂ} (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K) {R : ℝ}
    (hR0 : 0 < R) (hR : ∃ z ∈ K, R ≤ ‖z‖) {n : ℕ} (hn : 2 ≤ 4 ^ n * R ^ 2) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hfK : ∀ z ∈ K, f z = 0) :
    (∫ z, f z * nearTest n z) ^ 2 ≤
      (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost) * dirichletEnergyOn univ f := by
  have hpi := Real.pi_pos
  have hw : Continuous fun z : ℂ => wN n ‖z‖ := (wN_smooth n).continuous
  have h1 := radial_bound hK h0 hR hw (fun z hz => by
    have := wN_supp hz
    have h2 : (4 : ℝ) ^ n * ‖z‖ ^ 2 < 4 ^ n * R ^ 2 := by linarith
    have h3 := lt_of_mul_lt_mul_left h2 (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le h3) hf hfc hfK
  have hd := (hf.continuous_fderiv one_ne_zero).norm
  have hc1 : Continuous fun z : ℂ => 2 * π * |‖z‖ * wN n ‖z‖| :=
    continuous_const.mul (continuous_norm.mul hw).abs
  have hz1 : ∀ z : ℂ, z ∉ tsupport (fun z : ℂ => wN n ‖z‖) → 2 * π * |‖z‖ * wN n ‖z‖| = 0 :=
    fun z hz => by
      have h3 : wN n ‖z‖ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z : ℂ => wN n ‖z‖) hz
      rw [h3, mul_zero, abs_zero, mul_zero]
  have hz2 : ∀ z : ℂ, z ∉ tsupport (fderiv ℝ f) → ‖fderiv ℝ f z‖ = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
  have i1 : Integrable fun z : ℂ => (2 * π * |‖z‖ * wN n ‖z‖|) ^ 2 :=
    (hc1.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hcs_wN n).isCompact fun z hz => by
        show (2 * π * |‖z‖ * wN n ‖z‖|) ^ 2 = 0
        rw [hz1 z hz, sq, mul_zero])
  have i2 : Integrable fun z : ℂ => ‖fderiv ℝ f z‖ ^ 2 :=
    (hd.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hfc.fderiv (𝕜 := ℝ)).isCompact fun z hz => by
        show ‖fderiv ℝ f z‖ ^ 2 = 0
        rw [hz2 z hz, sq, mul_zero])
  have i3 : Integrable fun z : ℂ => 2 * π * |‖z‖ * wN n ‖z‖| * ‖fderiv ℝ f z‖ :=
    (hc1.mul hd).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hcs_wN n).isCompact fun z hz => by
        show 2 * π * |‖z‖ * wN n ‖z‖| * ‖fderiv ℝ f z‖ = 0
        rw [hz1 z hz, zero_mul])
  have h2 := MarkovVer2.sq_integral_mul_le i1 i2 i3
  have e1 : ∫ z : ℂ, (2 * π * |‖z‖ * wN n ‖z‖|) ^ 2 = 4 * π ^ 2 * ((4 ^ n : ℝ)⁻¹ * bcost) := by
    rw [← cost_wN, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (2 * π * |‖z‖ * wN n ‖z‖|) ^ 2 = _
    rw [mul_pow, sq_abs]; ring
  have e2 : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * dirichletEnergyOn univ f := by
    unfold dirichletEnergyOn
    rw [Measure.restrict_univ]; field_simp
  rw [e1, e2] at h2
  have e3 : ∫ z, f z * nearTest n z = ∫ z, wN n ‖z‖ * f z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [e3, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (h2.trans (le_of_eq ?_))
  ring

end IGBlueprint.Lib.N22_1Fin
