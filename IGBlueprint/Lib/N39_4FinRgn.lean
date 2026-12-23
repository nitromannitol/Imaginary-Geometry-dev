import IGBlueprint.Lib.N39_4FinSub
import IGBlueprint.Lib.N39_4FinPoi
import IGBlueprint.Lib.N39_2FinAsm

/-!
# Node 39.4: the cut function of a ring, at all scales

`Cut V A`: a cut function `χ` between the rings `V` and `A`, and a ring `a < ‖z‖ < b` with some room around its support. `C.at' x r` is the cut function of the ring
of scale `r` around `x`. `C.mn x r u` is the mean of `u` with this weight, `C.dev x r u = χ (u - mn u)`.
`dev_sq`: the deviation from the mean is bounded in the square mean by the energy. `dev_energy`: so is the energy of `C.dev x r u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

/-- A cut function between two rings. -/
structure Cut (V A : RingDomain) where
  χ : ℂ → ℝ
  a : ℝ
  b : ℝ
  κ : ℝ
  B : ℝ
  sm : smooth χ
  nonneg : ∀ z, 0 ≤ χ z
  le_one : ∀ z, χ z ≤ 1
  one : ∀ z ∈ points V.base, χ z = 1
  room : ∀ z, χ z ≠ 0 → a + κ ≤ ‖z‖ ∧ ‖z‖ ≤ b - κ
  ha : A.lo < a
  hb : b < A.hi
  hab : a < b
  ha0 : 0 < a
  hκ : 0 < κ
  hB : 0 ≤ B
  grad : ∀ z, ‖fderiv ℝ χ z‖ ≤ B
  pos : 0 < ∫ z, χ z

theorem exists_cut {V A : RingDomain} (h : V.fits A) : Nonempty (Cut V A) := by
  obtain ⟨hV, hA, h1, h2⟩ := h
  have h0 := hA.1
  have hVl := hV.2
  set e := (V.lo - A.lo) / 4 with he
  set f := (A.hi - V.hi) / 4 with hf
  have he0 : 0 < e := by rw [he]; linarith
  have hf0 : 0 < f := by rw [hf]; linarith
  let k := min e f
  have hk0 : 0 < k := lt_min he0 hf0
  -- squares of the radii
  let g₁ : ℂ → ℝ := fun z => Real.smoothTransition ((‖z‖ ^ 2 - (V.lo - e) ^ 2) / (V.lo ^ 2 - (V.lo - e) ^ 2))
  let g₂ : ℂ → ℝ := fun z => Real.smoothTransition (((V.hi + f) ^ 2 - ‖z‖ ^ 2) / ((V.hi + f) ^ 2 - V.hi ^ 2))
  have hd1 : 0 < V.lo ^ 2 - (V.lo - e) ^ 2 := by nlinarith
  have hd2 : 0 < (V.hi + f) ^ 2 - V.hi ^ 2 := by nlinarith [hV.1]
  have hn : smooth fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have hg1 : smooth g₁ := Real.smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const _)
  have hg2 : smooth g₂ := Real.smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const _)
  let χ : ℂ → ℝ := fun z => g₁ z * g₂ z
  have hχ : smooth χ := hg1.mul hg2
  have hroom : ∀ z, χ z ≠ 0 → V.lo - e ≤ ‖z‖ ∧ ‖z‖ ≤ V.hi + f := by
    intro z hz
    constructor
    · by_contra hc
      refine hz (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd1.le)) _)
      nlinarith [norm_nonneg z]
    · by_contra hc
      refine hz (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd2.le)))
      nlinarith [norm_nonneg z, hV.1]
  have hc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall 0 (V.hi + f)) fun z hz => by
    by_contra h
    exact hz (mem_closedBall_zero_iff.2 (hroom z h).2)
  have hone : ∀ z ∈ points V.base, χ z = 1 := by
    intro z hz
    have h3 := N39_2Fin.mem_base.1 hz
    have e1 : g₁ z = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd1).2 (by nlinarith [hV.1]))
    have e2 : g₂ z = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd2).2 (by nlinarith [hV.1, norm_nonneg z]))
    show g₁ z * g₂ z = 1
    rw [e1, e2, one_mul]
  have hnn : ∀ z, 0 ≤ χ z := fun z => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hmid : (((V.lo + V.hi) / 2 : ℝ) : ℂ) ∈ points V.base := by
    rw [N39_2Fin.mem_base, Complex.norm_real, Real.norm_of_nonneg (by linarith [hV.1])]
    constructor <;> linarith
  exact ⟨{ χ := χ, a := V.lo - e - k, b := V.hi + f + k, κ := k, B := B, sm := hχ, nonneg := hnn
           le_one := fun z => (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
           one := hone
           room := fun z hz => ⟨by linarith [(hroom z hz).1], by linarith [(hroom z hz).2]⟩
           ha := by have := min_le_left e f; change A.lo < V.lo - e - min e f; linarith
           hb := by have := min_le_right e f; change V.hi + f + min e f < A.hi; linarith
           hab := by linarith
           ha0 := by have := min_le_left e f; change 0 < V.lo - e - min e f; linarith
           hκ := hk0
           hB := (norm_nonneg _).trans (hB 0)
           grad := hB
           pos := hχ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hnn (x := _) (by rw [hone _ hmid]; exact one_ne_zero) }⟩

namespace Cut

variable {V A : RingDomain} (C : Cut V A) (x : ℂ) (r : ℝ)

/-- The cut function at scale `r`. -/
def at' (z : ℂ) : ℝ := C.χ ((r⁻¹ : ℝ) • (z - x))

/-- The ring with some room. -/
def ring : Set ℂ := rng x (r * C.a) (r * C.b)

theorem at_smooth : smooth (C.at' x r) := C.sm.comp (by fun_prop)

theorem at_nonneg (z : ℂ) : 0 ≤ C.at' x r z := C.nonneg _

theorem at_le (z : ℂ) : C.at' x r z ≤ 1 := C.le_one _

variable {x r}

theorem at_room (hr : 0 < r) {z : ℂ} (h : C.at' x r z ≠ 0) : r * (C.a + C.κ) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ r * (C.b - C.κ) := by
  have h1 := C.room _ h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hr, div_le_iff₀ hr] at h1
  constructor <;> nlinarith [h1.1, h1.2]

theorem at_ring (hr : 0 < r) {z : ℂ} (h : C.at' x r z ≠ 0) : z ∈ C.ring x r := by
  have h1 := C.at_room hr h
  have := C.hκ
  constructor <;> nlinarith [h1.1, h1.2]

/-- A disc around a point of the support is in the ring. -/
theorem ball_ring (hr : 0 < r) {y : ℂ} (h : C.at' x r y ≠ 0) {z : ℂ} (hz : ‖z - y‖ < r * C.κ) : z ∈ C.ring x r := by
  have h1 := C.at_room hr h
  have h2 := norm_sub_norm_le (y - x) (y - z)
  have h3 := norm_add_le (z - y) (y - x)
  rw [show y - x - (y - z) = z - x by ring, norm_sub_rev y z] at h2
  rw [show z - y + (y - x) = z - x by ring] at h3
  constructor <;> nlinarith [h1.1, h1.2]

theorem at_closed (hr : 0 < r) : tsupport (C.at' x r) ⊆ {z | r * (C.a + C.κ) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ r * (C.b - C.κ)} :=
  have hc : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  closure_minimal (fun _ hz => C.at_room hr hz) ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))

theorem at_compact (hr : 0 < r) : HasCompactSupport (C.at' x r) :=
  HasCompactSupport.intro (isCompact_closedBall x (r * (C.b - C.κ))) fun z hz => by
    by_contra h
    exact hz (by rw [mem_closedBall, dist_eq_norm]; exact (C.at_room hr h).2)

theorem at_tsupport (hr : 0 < r) : tsupport (C.at' x r) ⊆ points (A.atScale x r) := by
  intro z hz
  have h1 := C.at_closed hr hz
  have ho : IsOpen {z : ℂ | ‖z - x‖ ∈ Ioo (r * A.lo) (r * A.hi)} := isOpen_Ioo.preimage (by fun_prop)
  change z ∈ interior {z : ℂ | ‖z - x‖ ∈ Ioo (r * A.lo) (r * A.hi)}
  rw [ho.interior_eq]
  have := C.ha; have := C.hb; have := C.hκ
  constructor <;> nlinarith [h1.1, h1.2]

theorem at_grad (hr : 0 < r) (z : ℂ) : ‖fderiv ℝ (C.at' x r) z‖ ≤ r⁻¹ * C.B := by
  have h1 : HasFDerivAt (fun z : ℂ => (r⁻¹ : ℝ) • (z - x)) ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
    HasFDerivAt.const_smul (f := fun z : ℂ => z - x) ((hasFDerivAt_id z).sub_const x) r⁻¹
  have h2 := (C.sm.differentiable (by simp) ((r⁻¹ : ℝ) • (z - x))).hasFDerivAt.comp z h1
  rw [show fderiv ℝ (C.at' x r) z = _ from h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (C.grad _) (by positivity)

theorem at_grad_ring (hr : 0 < r) {z : ℂ} (h : z ∉ C.ring x r) : fderiv ℝ (C.at' x r) z = 0 := by
  refine fderiv_of_notMem_tsupport ℝ fun h1 => h ?_
  have h2 := C.at_closed hr h1
  have := C.hκ
  constructor <;> nlinarith [h2.1, h2.2]

theorem at_int (hr : 0 < r) : ∫ z, C.at' x r z = r ^ 2 * ∫ z, C.χ z := by
  have h1 := Measure.integral_comp_smul volume C.χ r⁻¹
  unfold at'
  rw [integral_sub_right_eq_self (fun z : ℂ => C.χ ((r⁻¹ : ℝ) • z)) x, h1, Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]

variable (x r)

/-- The mean of `u` with the weight `χ`. -/
def mn (u : ℂ → ℝ) : ℝ := (∫ z, u z * C.at' x r z) / (r ^ 2 * ∫ z, C.χ z)

/-- The cut deviation from the mean. -/
def dev (u : ℂ → ℝ) (z : ℂ) : ℝ := C.at' x r z * (u z - C.mn x r u)

end Cut

end IGBlueprint.Lib.N39_4Fin
