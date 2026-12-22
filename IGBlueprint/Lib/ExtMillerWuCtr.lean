import IGBlueprint.Lib.ExtMillerWuStart
import IGBlueprint.Lib.ExtMillerWuIndep

/-!
# Miller–Wu, intersection dimension: the position map at the restart time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The flow at a regular time contracts, with a lower bound. -/
theorem Reg.ctr {w : ℝ → ℝ} (hw : Continuous w) {δ x₀ x₁ t T a₁ : ℝ} (hδ : 0 < δ)
    (h : Reg w δ x₀ t) (ht : 0 ≤ t) (htT : t ≤ T) (ha : regFlow w δ x₁ t ≤ a₁) :
    Ctr (fun x => regFlow w δ x t) x₀ x₁ (Real.exp (-(2 / (δ * δ) * T))) δ a₁ := by
  have htm : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity)
    (ht.trans htT))), hδ, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, h t htm, ha⟩
  · rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have hrx := h.up hw hδ hx.1
    have h1 := hrx.le_dd hw hδ hlt htm
    rw [hrx.dd_eq hw hδ hxy htm, hrx.fl_eq htm, (hrx.up hw hδ hxy).fl_eq htm] at h1
    refine le_trans ?_ h1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_pos.2 hlt).le
    have h2 : Id w δ x x t ≤ ∫ _u in (0 : ℝ)..t, 2 / (δ * δ) := by
      refine intervalIntegral.integral_mono_on ht (ii_of_cont (cont_inv2 hw hδ x x) _ _)
        (ii_of_cont continuous_const _ _) fun u _ => ?_
      have := le_fl w δ x u
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos hδ hδ) (mul_le_mul this this hδ.le
        (hδ.le.trans this))
    refine h2.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left htT (by positivity)
  · rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have hrx := h.up hw hδ hx.1
    have h1 := hrx.dd_le hw hδ hlt htm
    rw [hrx.dd_eq hw hδ hxy htm, hrx.fl_eq htm, (hrx.up hw hδ hxy).fl_eq htm] at h1
    refine h1.trans (mul_le_of_le_one_right (sub_pos.2 hlt).le ?_)
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg ht fun u _ => ?_))
    have := fl_pos w hδ y u
    positivity

/-- The code of the image intervals. -/
def cod (M : ℝ) (S : Finset ℕ) (l r : ℕ → ℝ) (φ : ℝ → ℝ) (i : S) : ℤ × ℤ :=
  (⌊φ (l i) * M⌋, ⌈φ (r i) * M⌉)

/-- The left ends read from the code. -/
def cl (M : ℝ) (S : Finset ℕ) (θ : S → ℤ × ℤ) (i : ℕ) : ℝ :=
  if h : i ∈ S then ((θ ⟨i, h⟩).1 + 1) / M else 0

/-- The right ends read from the code. -/
def cr (M : ℝ) (S : Finset ℕ) (θ : S → ℤ × ℤ) (i : ℕ) : ℝ :=
  if h : i ∈ S then ((θ ⟨i, h⟩).2 - 1) / M else 0

theorem cl_cod {M : ℝ} {S : Finset ℕ} {l r : ℕ → ℝ} {φ : ℝ → ℝ} {i : ℕ} (hi : i ∈ S) :
    cl M S (cod M S l r φ) i = gu M (φ (l i)) := by simp [cl, hi, cod, gu]

theorem cr_cod {M : ℝ} {S : Finset ℕ} {l r : ℕ → ℝ} {φ : ℝ → ℝ} {i : ℕ} (hi : i ∈ S) :
    cr M S (cod M S l r φ) i = gd M (φ (r i)) := by simp [cr, hi, cod, gd]

theorem FamEv_congr {α c L ε : ℝ} {S : Finset ℕ} {l r l' r' w : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (hl : ∀ i ∈ S, l i = l' i) (hr : ∀ i ∈ S, r i = r' i) {X : Type*} (H : ℝ → ℝ → Set X) :
    FamEv α c L ε S l r w e H = FamEv α c L ε S l' r' w e H := by
  have hv : ∀ i ∈ S, vv α l r w i = vv α l' r' w i := fun i hi => by rw [vv, vv, hl i hi, hr i hi]
  have h1 : ∀ f, yS S (fun i => H (l i) (r i)) (vv α l r w) f =
      yS S (fun i => H (l' i) (r' i)) (vv α l' r' w) f := fun f =>
    Finset.sum_congr rfl fun i hi => by simp only [hv i hi, hl i hi, hr i hi]
  have h2 : ∀ f, eS S (fun i => H (l i) (r i)) (vv α l r w) e f =
      eS S (fun i => H (l' i) (r' i)) (vv α l' r' w) e f := fun f =>
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      simp only [hv i hi, hl i hi, hr i hi, hv j hj, hl j hj, hr j hj]
  have h3 : ∀ f, dS S (fun i => H (l i) (r i)) (vv α l r w) f =
      dS S (fun i => H (l' i) (r' i)) (vv α l' r' w) f := fun f =>
    Finset.sum_congr rfl fun i hi => by simp only [hv i hi, hl i hi, hr i hi]
  ext f
  simp only [FamEv, mem_ofPred_eq, h1, h2, h3]

theorem exists_grid {S : Finset ℕ} {l r : ℕ → ℝ} {c₁ : ℝ} (hc : 0 < c₁) (h : ∀ i ∈ S, l i < r i) :
    ∃ M : ℝ, 0 < M ∧ ∀ i ∈ S, 1 / M ≤ c₁ * (r i - l i) / 4 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i => r i - l i) hne
  have h0 := sub_pos.2 (h i₀ hi₀)
  refine ⟨(c₁ * (r i₀ - l i₀) / 4)⁻¹, by positivity, fun i hi => ?_⟩
  rw [one_div, inv_inv]
  have := mul_le_mul_of_nonneg_left (hmin i hi) hc.le
  linarith

/-- `HD` is monotone. -/
theorem HD_mono {κ ρ x y x' y' : ℝ} {f : CPath} (hc : Continuous (cDr κ ρ f)) (hx : x' ≤ x) (hy : y ≤ y')
    (h : f ∈ HD κ ρ x y) : f ∈ HD κ ρ x' y' := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h1.of_le hc hy s.coe_nonneg, fun h3 => h2 (h3.of_le hc hx s.coe_nonneg)⟩

end IGBlueprint.Lib.ExtMillerWu
