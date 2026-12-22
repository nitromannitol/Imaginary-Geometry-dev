import IGBlueprint.Lib.N7_2FinShape

/-!
# Node 7.2: the exponent of the density in terms of side derivatives and ratios

For a shore with marks `x` and partial sums `σ`, the exponent `Φ` is the sum of `lamE` (side
derivatives and ratios, as in `Profile.factor`), `upsE` (the values of the inverse chart, weighted by
the increments of `hExponent k (σ j)`) and a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {n : ℕ}

/-- The logarithm of the factor of `Profile.density` for increments `jmp σ`. -/
def lamE (k : ℝ) (c : Curve) (x : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, hExponent k (jmp σ i) * Real.log (sideD c (x i)) +
    ∑ i, ∑ j, if i < j then
      jmp σ i * jmp σ j / (2 * k) * Real.log (1 - sideRatio c (x i) (x j)) else 0

/-- The terms with the inverse chart. -/
def upsE (k : ℝ) (c : Curve) (s : Side) (x : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, (hExponent k (σ i.succ) - hExponent k (σ i.castSucc)) * Real.log |gS c s (x i)|

/-- The constant. -/
def cstE (k : ℝ) (x : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : ℝ :=
  -∑ i, hExponent k (jmp σ i) * Real.log |x i|

/-- The full exponent of one shore. -/
def phiE {ι : Type} [Fintype ι] (k : ℝ) (ρ y d : ι → ℝ) : ℝ :=
  ∑ i, hExponent k (ρ i) * Real.log (d i) +
    ∑ i, ∑ j, ρ i * ρ j / (4 * k) * Real.log (y i - y j)

theorem blkE_eq {ι : Type} [Fintype ι] (k : ℝ) (ρ ρ' y d : ι → ℝ) :
    blkE k ρ ρ' y d = phiE k ρ' y d - phiE k ρ y d := by
  simp only [blkE, phiE, sub_mul, sub_div, Finset.sum_sub_distrib]
  ring

theorem phiE_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (k : ℝ) (ρ y d : ι → ℝ) :
    phiE k ρ y d = phiE k (ρ ∘ e) (y ∘ e) (d ∘ e) := by
  simp only [phiE, Function.comp_apply]
  rw [← e.sum_comp]
  congr 1
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (e.sum_comp _).symm

/-- A symmetric sum without diagonal. -/
theorem sym_sum {f : Fin n → Fin n → ℝ} (hs : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, if i < j then 2 * f i j else 0 := by
  have h : ∀ i j, f i j = (if i < j then f i j else 0) + if j < i then f j i else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt, hs i j]
  have h1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j else 0) +
      ∑ i, ∑ j, if j < i then f j i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h i j
  have h2 : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, if i < j then f i j else 0 :=
    Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem hExp_add {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    hExponent k (a + b) - hExponent k a = hExponent k b + 2 * a * b / (4 * k) := by
  unfold hExponent; field_simp; ring

/-- **The exponent of one shore.** -/
theorem phiE_eq {k : ℝ} (hk : k ≠ 0) {c : Curve} {s : Side} (h : Nrm c s) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ s.ray) (hm : StrictMono fun i => |x i|) (σ : Fin (n + 1) → ℝ)
    (y d : Fin (n + 1) → ℝ) (hy0 : y 0 = 0) (hy : ∀ i, y i.succ = gS c s (x i))
    (hd : ∀ i, d i.succ = deriv (gS c s) (x i)) :
    phiE k (Shp.wgt σ) y d = hExponent k (σ 0) * Real.log (d 0) +
      (lamE k c x σ + upsE k c s x σ + cstE k x σ) := by
  have w0 : Shp.wgt σ 0 = σ 0 := by simp [Shp.wgt]
  have w1 : ∀ i : Fin n, Shp.wgt σ i.succ = jmp σ i := fun i => by simp [Shp.wgt]
  set Y : Fin n → ℝ := fun i => Real.log |gS c s (x i)| with hY
  set A : Fin n → ℝ := fun i => Real.log (sideD c (x i)) with hA
  set X : Fin n → ℝ := fun i => Real.log |x i| with hX
  set R : Fin n → Fin n → ℝ := fun i j => Real.log (1 - sideRatio c (x i) (x j)) with hR
  have e1 : ∀ i, Real.log (d i.succ) = A i + Y i - X i := fun i => by
    rw [hd]; exact h.log_der (hx i)
  have e2 : ∀ i, Real.log (y i.succ - y 0) = Y i := fun i => by
    rw [hy, hy0, sub_zero]; exact (Real.log_abs _).symm
  have e3 : ∀ i, Real.log (y 0 - y i.succ) = Y i := fun i => by
    rw [hy, hy0, zero_sub, Real.log_neg_eq_log]; exact (Real.log_abs _).symm
  have e4 : ∀ i j, i < j → Real.log (y i.succ - y j.succ) = Y j + R i j := fun i j hij => by
    rw [hy, hy]; exact h.log_gap (hx i) (hx j) (hm hij)
  have e5 : ∑ i : Fin n, ∑ j : Fin n, jmp σ i * jmp σ j / (4 * k) *
      Real.log (y i.succ - y j.succ) =
      ∑ j, jmp σ j / (2 * k) * Y j * (σ j.castSucc - σ 0) +
      ∑ i, ∑ j, if i < j then jmp σ i * jmp σ j / (2 * k) * R i j else 0 := by
    rw [sym_sum (fun i j => by
      rw [← Real.log_neg_eq_log (y j.succ - y i.succ), neg_sub]; ring) (fun i => by simp)]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then 2 * (jmp σ i * jmp σ j / (4 * k) *
        Real.log (y i.succ - y j.succ)) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then jmp σ i * jmp σ j / (2 * k) * Y j else 0) +
        ∑ i, ∑ j, if i < j then jmp σ i * jmp σ j / (2 * k) * R i j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [e4 i j hij]; field_simp; ring
      · ring
    rw [h1, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tele_lt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · ring
  have e6 : phiE k (Shp.wgt σ) y d = hExponent k (σ 0) * Real.log (d 0) +
      (∑ i, hExponent k (jmp σ i) * (A i + Y i - X i) +
       (∑ i, 2 * (σ 0 * jmp σ i / (4 * k) * Y i) +
        ∑ i : Fin n, ∑ j : Fin n, jmp σ i * jmp σ j / (4 * k) *
          Real.log (y i.succ - y j.succ))) := by
    unfold phiE
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [w0, w1, e1, e3, sub_self, Real.log_zero, mul_zero, zero_add]
    have : ∀ i : Fin n, ∑ j, jmp σ i * Shp.wgt σ j / (4 * k) * Real.log (y i.succ - y j) =
        σ 0 * jmp σ i / (4 * k) * Y i + ∑ j : Fin n, jmp σ i * jmp σ j / (4 * k) *
          Real.log (y i.succ - y j.succ) := fun i => by
      rw [Fin.sum_univ_succ]; simp only [w0, w1, e2]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    simp only [two_mul, Finset.sum_add_distrib]
    ring
  have e7 : ∀ i : Fin n, hExponent k (σ i.succ) - hExponent k (σ i.castSucc) =
      hExponent k (jmp σ i) + 2 * σ i.castSucc * jmp σ i / (4 * k) := fun i => by
    rw [← hExp_add hk]; simp [jmp]
  rw [e6, e5]
  unfold lamE upsE cstE
  simp only [e7]
  have e8 : ∑ i, hExponent k (jmp σ i) * (A i + Y i - X i) +
      (∑ i, 2 * (σ 0 * jmp σ i / (4 * k) * Y i) +
        ∑ j, jmp σ j / (2 * k) * Y j * (σ j.castSucc - σ 0)) =
      ∑ i, hExponent k (jmp σ i) * A i +
      ∑ i, (hExponent k (jmp σ i) + 2 * σ i.castSucc * jmp σ i / (4 * k)) * Y i +
      -∑ i, hExponent k (jmp σ i) * X i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  linarith [e8]

end IGBlueprint.Lib.N7_2Fin
