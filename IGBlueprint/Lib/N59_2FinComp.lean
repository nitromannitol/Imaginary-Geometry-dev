import IGBlueprint.Lib.N59_2FinThin

/-!
# Node 59.2: `H³` bounds for transported flat tests

For `Ψ` holomorphic near a real point, real on the reals, the flat transport
`φ ↦ φ(S_t z) J_t z`, `S_t = sq t⁻¹ ∘ Ψ ∘ sq t`, `J_t = |Ψ'|² ∘ sq t`, is bounded on `H³`, uniformly
in `t ∈ (0, 1]` (`transport_bound`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin



/-- The flat conjugate of `Ψ`. -/
def thS (t : ℝ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ := sq t⁻¹ (Ψ (sq t z))
/-- The Jacobian of the flat conjugate. -/
def thJ (t : ℝ) (Ψ : ℂ → ℂ) (z : ℂ) : ℝ := ‖deriv Ψ (sq t z)‖ ^ 2

theorem thS_eq (t : ℝ) (Ψ : ℂ → ℂ) :
    thS t Ψ = (⇑Complex.ofRealCLM ∘ thU t Ψ) +
      ⇑(Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ thV t Ψ := by
  funext z
  simp [thS, sq, thU, thV, div_eq_inv_mul, mul_comm]

theorem thJ_eq {t : ℝ} (ht : t ≠ 0) (Ψ : ℂ → ℂ) (z : ℂ) :
    thJ t Ψ z = thU t (deriv Ψ) z * thU t (deriv Ψ) z +
      (t * thV t (deriv Ψ) z) * (t * thV t (deriv Ψ) z) := by
  rw [thJ, Complex.sq_norm, Complex.normSq_apply, thU, thV, mul_div_cancel₀ _ ht]

variable {Ψ : ℂ → ℂ} {p r : ℝ}

theorem RH.contDiffAt_S (h : RH Ψ p r) {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    ContDiffAt ℝ ∞ (thS t Ψ) z :=
  ContDiffAt.comp (g := sq t⁻¹) (f := fun z => Ψ (sq t z)) z (contDiff_sq _).contDiffAt
    (h.contDiffAt_comp hw)

theorem RH.contDiffAt_J (h : RH Ψ p r) {t : ℝ} (ht : t ≠ 0) {z : ℂ}
    (hw : sq t z ∈ ball (p : ℂ) r) : ContDiffAt ℝ ∞ (thJ t Ψ) z := by
  have hU := h.deriv.contDiffAt_U hw
  have hV := h.deriv.contDiffAt_V hw
  rw [show thJ t Ψ = _ from funext fun z => thJ_eq ht Ψ z]
  exact (hU.mul hU).add ((contDiffAt_const.mul hV).mul (contDiffAt_const.mul hV))

/-- The open set on which the flat conjugate is defined. -/
def flatDom (t p r : ℝ) : Set ℂ := sq t ⁻¹' ball (p : ℂ) r

theorem isOpen_flatDom (t p r : ℝ) : IsOpen (flatDom t p r) :=
  isOpen_ball.preimage (continuous_sq t)

/-- Uniform bounds for the products of two functions with uniformly bounded derivatives. -/
theorem mul_bound {O : Set ℂ} (hO : IsOpen O) {a b : ℂ → ℝ} (ha : ContDiffOn ℝ ∞ a O)
    (hb : ContDiffOn ℝ ∞ b O) {z : ℂ} (hz : z ∈ O) {A B : ℝ} {n : ℕ}
    (hA0 : 0 ≤ A) (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i a z‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i b z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun w => a w * b w) z‖ ≤ 2 ^ n * (A * B) := by
  have h := norm_iteratedFDerivWithin_mul_le ha hb hO.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hz] at h
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i hi') (hB _ (Nat.sub_le _ _))
          (norm_nonneg _) hA0) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-- One constant for all orders at most three. -/
theorem thin_bound3 {g : ℂ → ℂ} (hg : RH g p r) {r' : ℝ} (hr' : r' < r) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, |z.im| ≤ R →
      sq t z ∈ closedBall (p : ℂ) r' → ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (thU t g) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (thV t g) z‖ ≤ C := by
  choose C hC0 hC using fun j => thin_bound (p := p) (r := r) j g hg r' hr' R
  refine ⟨1 + ∑ j ∈ Finset.range 4, C j, le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => hC0 j), fun t h0 h1 z hz hw j hj => ?_⟩
  have h2 : C j ≤ 1 + ∑ j ∈ Finset.range 4, C j :=
    (Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.2 (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ⟨((hC j t h0 h1 z hz hw).1).trans h2, ((hC j t h0 h1 z hz hw).2).trans h2⟩

theorem thS_bound (h : RH Ψ p r) {r' : ℝ} (hr' : r' < r) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, |z.im| ≤ R →
      sq t z ∈ closedBall (p : ℂ) r' → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (thS t Ψ) z‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := thin_bound3 h hr' R
  refine ⟨C + C, by linarith, fun t h0 h1 z hz hw j hj => ?_⟩
  have hwb := closedBall_subset_ball hr' hw
  obtain ⟨hU, hV⟩ := hC t h0 h1 z hz hw j hj
  have sU := h.contDiffAt_U hwb
  have sV := h.contDiffAt_V hwb
  have hjt : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have key : ∀ (L : ℝ →L[ℝ] ℂ) (a : ℂ → ℝ), ‖L‖ ≤ 1 → ContDiffAt ℝ ∞ a z →
      ‖iteratedFDeriv ℝ j (L ∘ a) z‖ ≤ ‖iteratedFDeriv ℝ j a z‖ := by
    intro L a hL ha
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ ha hjt]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  rw [thS_eq, iteratedFDeriv_add_apply
    ((ContinuousLinearMap.contDiff _).contDiffAt.comp z (sU.of_le hjt))
    ((ContinuousLinearMap.contDiff _).contDiffAt.comp z (sV.of_le hjt))]
  refine (norm_add_le _ _).trans (add_le_add ((key _ _ ?_ sU).trans hU) ((key _ _ ?_ sV).trans hV))
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

theorem thJ_bound (h : RH Ψ p r) {r' : ℝ} (hr' : r' < r) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, |z.im| ≤ R →
      sq t z ∈ closedBall (p : ℂ) r' → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (thJ t Ψ) z‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := thin_bound3 h.deriv hr' R
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨8 * (C * C) + 8 * (C * C), by positivity, fun t h0 h1 z hz hw j hj => ?_⟩
  have hwb := closedBall_subset_ball hr' hw
  have hO := isOpen_flatDom t p r
  have hzO : z ∈ flatDom t p r := hwb
  have cU : ContDiffOn ℝ ∞ (thU t (deriv Ψ)) (flatDom t p r) := fun w hw =>
    (h.deriv.contDiffAt_U hw).contDiffWithinAt
  have cV : ContDiffOn ℝ ∞ (fun w => t * thV t (deriv Ψ) w) (flatDom t p r) := fun w hw =>
    (contDiffAt_const.mul (h.deriv.contDiffAt_V hw)).contDiffWithinAt
  have hjt : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ ∞ := fun i => by exact_mod_cast le_top
  have bV : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun w => t * thV t (deriv Ψ) w) z‖ ≤ C := by
    intro i hi
    have e : (fun w => t * thV t (deriv Ψ) w) = t • thV t (deriv Ψ) := by funext w; simp
    rw [e, iteratedFDeriv_const_smul_apply ((h.deriv.contDiffAt_V hwb).of_le (hjt i)), norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC t h0 h1 z hz hw i (by omega)).2
    rwa [Real.norm_eq_abs, abs_of_pos h0]
  have bU : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (thU t (deriv Ψ)) z‖ ≤ C := fun i hi =>
    (hC t h0 h1 z hz hw i (by omega)).1
  have h2 : (2 : ℝ) ^ j ≤ 8 := by
    calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 8 := by norm_num
  have hs : ∀ a b : ℂ → ℝ, ContDiffOn ℝ ∞ a (flatDom t p r) →
      ContDiffOn ℝ ∞ b (flatDom t p r) → ContDiffAt ℝ j (fun w => a w * b w) z := fun a b ha hb =>
    ((ha.mul hb).contDiffAt (hO.mem_nhds hzO)).of_le (hjt j)
  have e : thJ t Ψ = (fun w => thU t (deriv Ψ) w * thU t (deriv Ψ) w) +
      fun w => (t * thV t (deriv Ψ) w) * (t * thV t (deriv Ψ) w) :=
    funext fun w => thJ_eq h0.ne' Ψ w
  rw [e, iteratedFDeriv_add_apply (hs _ _ cU cU) (hs _ _ cV cV)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (mul_bound hO cU cU hzO hC0 bU bU).trans (by gcongr)
  · exact (mul_bound hO cV cV hzO hC0 bV bV).trans (by gcongr)

/-- The transported test. -/
def thT (t : ℝ) (Ψ : ℂ → ℂ) (φ : ℂ → ℝ) (z : ℂ) : ℝ := φ (thS t Ψ z) * thJ t Ψ z

theorem RH.contDiffAt_T (h : RH Ψ p r) {t : ℝ} (ht : t ≠ 0) {z : ℂ} {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hw : sq t z ∈ ball (p : ℂ) r) : ContDiffAt ℝ ∞ (thT t Ψ φ) z :=
  (ContDiffAt.comp (g := φ) z hφ.contDiffAt (h.contDiffAt_S hw)).mul (h.contDiffAt_J ht hw)

/-- Pointwise bound of the derivatives of the transported test. -/
theorem transport_pointwise (h : RH Ψ p r) {r' : ℝ} (hr' : r' < r) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → ∀ z : ℂ, |z.im| ≤ R →
      sq t z ∈ closedBall (p : ℂ) r' → D3 (thT t Ψ φ) z ≤ C * D3 φ (thS t Ψ z) := by
  obtain ⟨C, hC1, hC⟩ := thS_bound h hr' R
  obtain ⟨C', hC0', hC'⟩ := thJ_bound h hr' R
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨4 * (8 * (6 * C ^ 3 * C')), by positivity, fun t h0 h1 φ hφ z hz hw => ?_⟩
  have hwb := closedBall_subset_ball hr' hw
  have hO := isOpen_flatDom t p r
  have hzO : z ∈ flatDom t p r := hwb
  have hjt : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ ∞ := fun i => by exact_mod_cast le_top
  have cS : ContDiffOn ℝ ∞ (thS t Ψ) (flatDom t p r) := fun w hw =>
    (h.contDiffAt_S hw).contDiffWithinAt
  have cJ : ContDiffOn ℝ ∞ (thJ t Ψ) (flatDom t p r) := fun w hw =>
    (h.contDiffAt_J h0.ne' hw).contDiffWithinAt
  have cc : ContDiffOn ℝ ∞ (φ ∘ thS t Ψ) (flatDom t p r) := hφ.comp_contDiffOn cS
  set D := D3 φ (thS t Ψ z)
  have hD0 : 0 ≤ D := D3_nonneg _ _
  have hcomp : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (φ ∘ thS t Ψ) z‖ ≤ 6 * C ^ 3 * D := by
    intro i hi
    have h2 := norm_iteratedFDerivWithin_comp_le (n := i) (N := ∞) (hφ.contDiffOn (s := univ)) cS
      (hjt i) uniqueDiffOn_univ hO.uniqueDiffOn (mapsTo_univ _ _) hzO (C := D) (D := C)
      (fun j hj => by
        rw [iteratedFDerivWithin_univ]
        exact le_D3 φ _ (hj.trans hi))
      (fun j hj1 hj => by
        rw [iteratedFDerivWithin_of_isOpen j hO hzO]
        exact (hC t h0 h1 z hz hw j (hj.trans hi)).trans (le_self_pow₀ hC1 (by omega)))
    rw [iteratedFDerivWithin_of_isOpen i hO hzO] at h2
    refine h2.trans ?_
    have hf : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.factorial_le hi).trans (by decide)
    have hp : C ^ i ≤ C ^ 3 := pow_le_pow_right₀ hC1 hi
    calc _ ≤ 6 * D * C ^ 3 := by gcongr
      _ = _ := by ring
  have hterm : ∀ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i (thT t Ψ φ) z‖ ≤
      8 * (6 * C ^ 3 * D * C') := by
    intro i hi
    have hi3 : i ≤ 3 := by have := Finset.mem_range.1 hi; omega
    have h2 : (2 : ℝ) ^ i ≤ 8 := by
      calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi3
        _ = 8 := by norm_num
    refine (mul_bound (a := φ ∘ thS t Ψ) hO cc cJ hzO (by positivity)
      (fun j hj => hcomp j (hj.trans hi3))
      (fun j hj => hC' t h0 h1 z hz hw j (hj.trans hi3))).trans ?_
    gcongr
  calc D3 (thT t Ψ φ) z ≤ ∑ _i ∈ Finset.range 4, 8 * (6 * C ^ 3 * D * C') := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end IGBlueprint.Lib.N59_2Fin
