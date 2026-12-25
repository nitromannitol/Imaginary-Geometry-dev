import IGBlueprint.S76QuantumData
import MoT.S04L5A

/-!
# 4.C1b, part D: the path of a bead in unit bands

`supE_moment`: the moments of the suprema of `e^{-λR}` over unit intervals decay exponentially. `exp_hat_le`: `e^{λ hat(t)}` is at most the sum over the
unit bands of these suprema.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

/-- The supremum of `e^{-λR}` over the unit interval `[n,n+1]`. -/
def supE (c lam : ℝ) (n : ℕ) (b : Fin 3 → HalfPath) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (n : ℝ≥0) (n + 1), ENNReal.ofReal (Real.exp (-lam * condPos 2 c b t))

/-- The band number `n` on the right (`e = true`) or on the left. -/
def unitBand (e : Bool) (n : ℕ) : ℝ := if e then n else -(n + 1)

/-- The half of the path on that side. -/
def half (e : Bool) (b : TwoSided) : Fin 3 → HalfPath := if e then b.2.2 else b.2.1

theorem measurable_supE (c lam : ℝ) (n : ℕ) : Measurable (supE c lam n) := S04L5A.measurable_sup_exp 2 c lam _

theorem half_law (e : Bool) : MeasurePreserving (half e) twoSided (Measure.pi fun _ => wiener) := by
  cases e
  · exact measurePreserving_fst.comp measurePreserving_snd
  · exact measurePreserving_snd.comp measurePreserving_snd

theorem supE_rpow (c lam : ℝ) (n : ℕ) (b : Fin 3 → HalfPath) {q : ℝ} (hq : 0 < q) : supE c lam n b ^ q = supE c (q * lam) n b := by
  have h := fun t : ℝ≥0 => (ENNReal.orderIsoRpow q hq).map_iSup fun _ : t ∈ Icc (n : ℝ≥0) (n + 1) => ENNReal.ofReal (Real.exp (-lam * condPos 2 c b t))
  have h' := (ENNReal.orderIsoRpow q hq).map_iSup fun t : ℝ≥0 => ⨆ _ : t ∈ Icc (n : ℝ≥0) (n + 1), ENNReal.ofReal (Real.exp (-lam * condPos 2 c b t))
  simp only [ENNReal.orderIsoRpow_apply] at h h'
  unfold supE
  rw [h']
  simp only [h]
  congr 1; funext t; congr 1; funext _
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

theorem le_supE (c lam : ℝ) (n : ℕ) (b : Fin 3 → HalfPath) {t : ℝ≥0} (h : t ∈ Icc (n : ℝ≥0) (n + 1)) :
    ENNReal.ofReal (Real.exp (-lam * condPos 2 c b t)) ≤ supE c lam n b :=
  le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ∈ Icc (n : ℝ≥0) (n + 1)) => ENNReal.ofReal (Real.exp (-lam * condPos 2 c b t))) t h

/-- Exponential decay of the moments of the suprema. -/
theorem supE_moment {c lam q : ℝ} (hc : 0 < c) (hl : 0 < lam) (hq : 0 < q) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ d : ℝ, 0 < d ∧ ∀ (e : Bool) (n : ℕ),
    ∫⁻ b, supE c lam n (half e b) ^ q ∂twoSided ≤ C * ENNReal.ofReal (Real.exp (-d * n)) := by
  obtain ⟨C, d, hd, h⟩ := S04L5A.decay_exp two_pos (mul_pos hq hl) hc
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, d, hd, fun e n => ?_⟩
  simp only [supE_rpow c lam n _ hq]
  rw [(half_law e).lintegral_comp (measurable_supE _ _ _)]
  refine (h n).trans ?_
  rcases le_total 0 C with hC | hC
  · rw [ENNReal.ofReal_mul hC]
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le)]; exact bot_le

/-- Every time lies in a band. -/
theorem exp_hat_le {c lam : ℝ} (b : TwoSided) (t : ℝ) :
    ENNReal.ofReal (Real.exp (lam * hat 2 c b t)) ≤
      ∑' n : ℕ, ∑ e : Bool, (Icc (unitBand e n) (unitBand e n + 1)).indicator (fun _ => supE c lam n (half e b)) t := by
  have key : ∃ (n : ℕ) (e : Bool), t ∈ Icc (unitBand e n) (unitBand e n + 1) ∧ ENNReal.ofReal (Real.exp (lam * hat 2 c b t)) ≤ supE c lam n (half e b) := by
    rcases le_or_gt 0 t with ht | ht
    · refine ⟨⌊t⌋₊, true, ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩, ?_⟩
      have h1 : t.toNNReal ∈ Icc (⌊t⌋₊ : ℝ≥0) (⌊t⌋₊ + 1) := by
        constructor <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht]
        · exact Nat.floor_le ht
        · push_cast; exact (Nat.lt_floor_add_one t).le
      refine le_trans (le_of_eq ?_) (le_supE c lam _ b.2.2 h1)
      rw [hat, ite_eq_left ht, mul_neg, neg_mul]
    · have ht' : 0 ≤ -t := by linarith
      refine ⟨⌊-t⌋₊, false, ?_, ?_⟩
      · have h1 := Nat.floor_le ht'
        have h2 := Nat.lt_floor_add_one (-t)
        simp only [unitBand, Bool.false_eq_true, ↓reduceIte]
        constructor <;> linarith
      · have h1 : (-t).toNNReal ∈ Icc (⌊-t⌋₊ : ℝ≥0) (⌊-t⌋₊ + 1) := by
          constructor <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht']
          · exact Nat.floor_le ht'
          · push_cast; exact (Nat.lt_floor_add_one _).le
        refine le_trans (le_of_eq ?_) (le_supE c lam _ b.2.1 h1)
        rw [hat, ite_eq_right (not_le.2 ht), mul_neg, neg_mul]
  obtain ⟨n, e, h1, h2⟩ := key
  refine h2.trans (le_trans ?_ (ENNReal.le_tsum n))
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e : Bool => (Icc (unitBand e n) (unitBand e n + 1)).indicator (fun _ => supE c lam n (half e b)) t)
    (fun _ _ => bot_le) (Finset.mem_univ e))
  rw [indicator_of_mem h1]

end MoT.S04C1
