import IGBlueprint.Lib.N13_1FinShp

/-!
# Node 13.1: the products of the node as exponentials

`slit_exp`: the powers of the slit reversal are the exponential of `-resE`. `full_exp`: the full factor of a
shore whose partial sums vanish at both ends is the exponential of `lamE + upsE`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin

variable {k : ℝ} {c : Curve} {s : Side} {n : ℕ} {x : Fin n → ℝ} {σ : Fin (n + 1) → ℝ}

theorem slit_exp (hN : Nrm c s) (hx : ∀ i, x i ∈ s.ray) :
    slitPower k (List.ofFn fun i => (x i, jmp σ i)) c = Real.exp (-resE k c x σ) := by
  rw [slit_ofFn]
  unfold resE
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hN.sideD_pos (hx i))]
  congr 1
  unfold reversalExponent; ring

theorem le_sum (σ : Fin (n + 1) → ℝ) (i : Fin n) : ∑ l, (if l ≤ i then jmp σ l else 0) = σ i.succ - σ 0 := by
  rw [← tele]
  refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
  rw [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Summation by parts. -/
theorem abel : ∀ {n : ℕ} (H : Fin (n + 1) → ℝ) (L : Fin n → ℝ), H 0 = 0 → H (Fin.last n) = 0 →
    ∑ i, (H i.succ - H i.castSucc) * L i =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then H i.succ * (L i - L j) else 0
  | 0, _, _, _, _ => by simp
  | m + 1, H, L, h0, h1 => by
    have e1 : ∀ i : Fin m, ∑ j : Fin (m + 1), (if i.castSucc.val + 1 = j.val then
        H i.castSucc.succ * (L i.castSucc - L j) else 0) = H i.castSucc.succ * (L i.castSucc - L i.succ) := by
      intro i
      rw [Finset.sum_eq_single i.succ]
      · simp
      · intro j _ hj
        refine ite_eq_right fun h => hj (Fin.ext ?_)
        simpa using h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : ∑ j : Fin (m + 1), (if (Fin.last m).val + 1 = j.val then
        H (Fin.last m).succ * (L (Fin.last m) - L j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
      have := j.2
      simp at h
      omega
    rw [Fin.sum_univ_castSucc (f := fun i => ∑ j : Fin (m + 1), if i.val + 1 = j.val then
      H i.succ * (L i - L j) else 0), e2, add_zero, Finset.sum_congr rfl fun i _ => e1 i]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Fin.sum_univ_castSucc]
      have : H (Fin.last m).succ = 0 := by rw [Fin.succ_last]; exact h1
      rw [this, zero_mul, add_zero]
    · rw [Fin.sum_univ_succ]
      have : H (Fin.castSucc (0 : Fin (m + 1))) = 0 := by simpa using h0
      rw [this, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.succ_castSucc]

theorem full_exp (hN : Nrm c s) (hx : ∀ i, x i ∈ s.ray) (hm : StrictMono fun i => |x i|)
    (h0 : σ 0 = 0) (h1 : σ (Fin.last n) = 0) :
    fullF k (List.ofFn fun i => (x i, jmp σ i)) c = Real.exp (lamE k c x σ + upsE k c s x σ) := by
  have hH : hExponent k 0 = 0 := by simp [hExponent]
  rw [full_ofFn]
  have e1 : ∏ i, sideD c (x i) ^ hExponent k (jmp σ i) =
      Real.exp (∑ i, hExponent k (jmp σ i) * Real.log (sideD c (x i))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hN.sideD_pos (hx i)), mul_comm]
  have e2 : (∏ i, ∏ j, if i < j then (1 - sideRatio c (x i) (x j)) ^ (jmp σ i * jmp σ j / (2 * k)) else 1) =
      Real.exp (∑ i, ∑ j, if i < j then
        jmp σ i * jmp σ j / (2 * k) * Real.log (1 - sideRatio c (x i) (x j)) else 0) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Real.rpow_def_of_pos (hN.ratio (hx i) (hx j) (hm h)), mul_comm]
    · rw [Real.exp_zero]
  have e3 : (∏ i : Fin n, ∏ j : Fin n, if i.val + 1 = j.val then
      sideRatio c (x i) (x j) ^ hExponent k (∑ l, if l ≤ i then jmp σ l else 0) else 1) =
      Real.exp (upsE k c s x σ) := by
    unfold upsE
    rw [abel (fun j => hExponent k (σ j)) (fun i => Real.log |gS c s (x i)|) (by rw [h0, hH]) (by rw [h1, hH]),
      Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · have p1 := abs_pos.2 (ray_ne (hN.inv _ (hx i)).1)
      have p2 := abs_pos.2 (ray_ne (hN.inv _ (hx j)).1)
      rw [le_sum, h0, sub_zero, hN.rEq (hx i) (hx j), Real.rpow_def_of_pos (div_pos p1 p2),
        Real.log_div p1.ne' p2.ne', mul_comm]
    · rw [Real.exp_zero]
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add]
  rfl

end IGBlueprint.Lib.N13_1Fin
