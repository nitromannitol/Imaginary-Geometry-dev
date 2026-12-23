import IGBlueprint.Lib.ExtBeffaraIndep

/-!
# Occupation sums and energy sums

`occ` is the normalised occupation sum of the weights over a grid of `N` times in `[1, 2]`, and `ene`
the normalised double sum of the pair weights.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- Cauchy–Schwarz for finite sums in `ℝ≥0∞`. -/
theorem ennreal_sum_sq_le {ι : Type*} (s : Finset ι) (x A B : ι → ℝ≥0∞) (hA : ∀ i ∈ s, A i ≠ ∞)
    (hB : ∀ i ∈ s, B i ≠ ∞) (h : ∀ i ∈ s, x i ^ 2 ≤ A i * B i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, A i) * ∑ i ∈ s, B i := by
  have hx : ∀ i ∈ s, x i ≠ ∞ := fun i hi hx => by
    have := h i hi
    rw [hx] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.top_pow, top_le_iff] at this
    exact ENNReal.mul_ne_top (hA i hi) (hB i hi) this
  have e : ∀ f : ι → ℝ≥0∞, (∀ i ∈ s, f i ≠ ∞) → ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    intro f hf
    rw [ENNReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i hi => (ENNReal.coe_toNNReal (hf i hi)).symm
  rw [e x hx, e A hA, e B hB]
  norm_cast
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => zero_le) (fun _ _ => zero_le)
    fun i hi => ?_
  have := h i hi
  rw [← ENNReal.coe_toNNReal (hx i hi), ← ENNReal.coe_toNNReal (hA i hi),
    ← ENNReal.coe_toNNReal (hB i hi)] at this
  exact_mod_cast this

/-- The grid. -/
def grid (N i : ℕ) : ℝ := 1 + (i : ℝ) / N

theorem grid_mem {N i : ℕ} (hi : i < N) : grid N i ∈ Icc (1 : ℝ) 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h1 : (i : ℝ) / N ≤ 1 := by rw [div_le_one hN]; exact_mod_cast hi.le
  have h2 : 0 ≤ (i : ℝ) / N := by positivity
  unfold grid
  constructor <;> linarith

/-- The occupation sum (not normalised). -/
def occ (Λ δ a : ℝ) (W : ℝ → ℝ) (y : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, dens Λ δ a W y (grid N i)

/-- One term of the energy sum. -/
def pairT (Λ δ a : ℝ) (W : ℝ → ℝ) (y : ℝ) (N i j : ℕ) : ℝ≥0∞ :=
  if i ≤ j then pairW Λ δ a W y (grid N i) (((j - i : ℕ) : ℝ) / N) else 0

/-- The energy sum (not normalised). -/
def ene (Λ δ a : ℝ) (W : ℝ → ℝ) (y : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, pairT Λ δ a W y N i j

theorem dens_ne_top (Λ δ a : ℝ) (W : ℝ → ℝ) (y t : ℝ) : dens Λ δ a W y t ≠ ∞ := by
  unfold dens; split_ifs <;> simp

theorem pairT_ne_top (Λ δ a : ℝ) (W : ℝ → ℝ) (y : ℝ) (N i j : ℕ) : pairT Λ δ a W y N i j ≠ ∞ := by
  unfold pairT pairW
  split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (dens_ne_top _ _ _ _ _ _) ENNReal.ofReal_ne_top)
      (dens_ne_top _ _ _ _ _ _)
  · simp

/-- **Energy bound for the occupation sum.** If the grid is split into classes and the tips in the
class `m` are within distance `K m`, the occupation sum is controlled by the energy sum. -/
theorem occ_sq_le {Λ δ a : ℝ} (ha : 0 ≤ a) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {y : ℝ} (hy : 0 < y) {N : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι) (cls : ℕ → ι)
    (hcls : ∀ i < N, cls i ∈ S) (K : ι → ℝ)
    (h1 : ∀ i < N, ∀ j < N, cls i = cls j → Good Λ δ W y (grid N i) → Good Λ δ W y (grid N j) →
      ‖fwdMapInv W (grid N i) (y * Complex.I) - fwdMapInv W (grid N j) (y * Complex.I)‖ ≤ K (cls i))
    (h2 : ∀ i < N, Good Λ δ W y (grid N i) →
      y * ‖deriv (fwdMapInv W (grid N i)) (y * Complex.I)‖ ≤ K (cls i)) :
    occ Λ δ a W y N ^ 2 ≤
      2 * (∑ m ∈ S, ENNReal.ofReal ((pairC * K m) ^ a)) * ene Λ δ a W y N := by
  classical
  set g : ℕ → ℝ≥0∞ := fun i => dens Λ δ a W y (grid N i) with hg
  set T := pairT Λ δ a W y N with hT
  set R := Finset.range N with hR
  set I : ι → Finset ℕ := fun m => R.filter fun i => cls i = m with hI
  have hterm : ∀ i < N, ∀ j < N, cls i = cls j → i ≤ j →
      g j * g i ≤ ENNReal.ofReal ((pairC * K (cls i)) ^ a) * T i j := by
    intro i hi j hj hij hle
    by_cases hGi : Good Λ δ W y (grid N i)
    swap
    · rw [hg]; simp only; rw [dens.eq_def Λ δ a W y (grid N i), if_neg hGi, mul_zero]; exact zero_le
    by_cases hGj : Good Λ δ W y (grid N j)
    swap
    · rw [hg]; simp only; rw [dens.eq_def Λ δ a W y (grid N j), if_neg hGj, zero_mul]; exact zero_le
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
    have e : grid N j = grid N i + ((j - i : ℕ) : ℝ) / N := by
      unfold grid; rw [Nat.cast_sub hle]; field_simp; ring
    have hb := dens_mul_dens_le (Λ := Λ) (δ := δ) ha hW hW0 (K := K (cls i))
      (s := ((j - i : ℕ) : ℝ) / N) hy (by linarith [(grid_mem hi).1]) (by positivity)
      (by rw [← e]; exact h1 i hi j hj hij hGi hGj) (h2 i hi hGi)
    rw [← e] at hb
    rw [hT, pairT, if_pos hle]
    exact hb
  have hclass : ∀ m ∈ S, (∑ i ∈ I m, g i) ^ 2 ≤ (2 * ENNReal.ofReal ((pairC * K m) ^ a)) *
      ∑ i ∈ I m, ∑ j ∈ I m, T i j := by
    intro m _
    have hmem : ∀ i ∈ I m, i < N ∧ cls i = m := fun i hi => by simpa [hI, hR] using hi
    have h3 : ∀ i ∈ I m, ∀ j ∈ I m, g i * g j ≤
        ENNReal.ofReal ((pairC * K m) ^ a) * T i j + ENNReal.ofReal ((pairC * K m) ^ a) * T j i := by
      intro i hi j hj
      obtain ⟨hi1, hi2⟩ := hmem i hi
      obtain ⟨hj1, hj2⟩ := hmem j hj
      rcases le_total i j with h | h
      · have := hterm i hi1 j hj1 (hi2.trans hj2.symm) h
        rw [hi2, mul_comm] at this
        exact this.trans le_self_add
      · have := hterm j hj1 i hi1 (hj2.trans hi2.symm) h
        rw [hj2] at this
        exact this.trans le_add_self
    rw [sq, Finset.sum_mul_sum]
    calc _ ≤ ∑ i ∈ I m, ∑ j ∈ I m, (ENNReal.ofReal ((pairC * K m) ^ a) * T i j +
          ENNReal.ofReal ((pairC * K m) ^ a) * T j i) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h3 i hi j hj
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i j => ENNReal.ofReal ((pairC * K m) ^ a) * T j i)]
          simp only [← Finset.mul_sum]
          ring
  have hsum : occ Λ δ a W y N = ∑ m ∈ S, ∑ i ∈ I m, g i := by
    unfold occ
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi => hcls i (Finset.mem_range.1 hi)) g).symm
  rw [hsum]
  refine (ennreal_sum_sq_le S _ _ _ (fun m _ => ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (fun m _ => ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ =>
      pairT_ne_top _ _ _ _ _ _ _ _) hclass).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  unfold ene
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range N) (t := S) (g := cls)
    (fun i hi => hcls i (Finset.mem_range.1 hi))]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The one-class case. -/
theorem occ_sq_le_const {Λ δ a : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hδ : δ < 1) {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (N : ℕ) :
    occ Λ δ a W y N ^ 2 ≤
      ENNReal.ofReal (2 * (pairC * (2 * (Λ * 3 ^ (1 - δ)) + 3)) ^ a) * ene Λ δ a W y N := by
  have hD : 0 ≤ Λ * (3 : ℝ) ^ (1 - δ) := by positivity
  have h := occ_sq_le (Λ := Λ) (δ := δ) ha hW hW0 hy (N := N) {()} (fun _ => ()) (by simp)
    (fun _ => 2 * (Λ * 3 ^ (1 - δ)) + 3) (fun i hi j hj _ hGi hGj => by
      have h1 := (hGi.bounds hΛ hδ hW hW0 hy hy1 (grid_mem hi)).1
      have h2 := (hGj.bounds hΛ hδ hW hW0 hy hy1 (grid_mem hj)).1
      exact (norm_sub_le _ _).trans (by linarith)) (fun i hi hGi => by
      have h1 := (hGi.bounds hΛ hδ hW hW0 hy hy1 (grid_mem hi)).2
      linarith)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_singleton, ENNReal.ofReal_mul (by norm_num)]
  simp

/-- The discrete singular sum. -/
theorem sum_rpow_neg_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-q) ≤ (N : ℝ) ^ (1 - q) / (1 - q) := by
  have hp : 0 < 1 - q := by linarith
  induction N with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
    have hn' : (n : ℝ) = x * (1 + -(1 / x)) := by
      rw [hx]; push_cast; field_simp; ring
    have hx1 : 1 ≤ x := by rw [hx]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hB := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / x))
      (by rw [neg_le_neg_iff, div_le_one hn]; exact hx1) hp.le (by linarith : 1 - q ≤ 1)
    have h1 : (n : ℝ) ^ (1 - q) ≤ x ^ (1 - q) - (1 - q) * x ^ (-q) := by
      rw [hn', Real.mul_rpow hn.le (by
        rw [← sub_eq_add_neg, sub_nonneg, div_le_one hn]; exact hx1)]
      calc _ ≤ x ^ (1 - q) * (1 + (1 - q) * -(1 / x)) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = _ := by
            rw [show (1 - q) = -q + 1 by ring, Real.rpow_add_one hn.ne']
            field_simp
            ring
    have h2 : (n : ℝ) ^ (1 - q) / (1 - q) + x ^ (-q) ≤ x ^ (1 - q) / (1 - q) := by
      rw [div_add' _ _ _ hp.ne']
      gcongr
      linarith
    linarith

/-- **A second-moment criterion.** -/
theorem second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z E : Ω → ℝ≥0∞} (hZ : Measurable Z) (hE : Measurable E) {M C c : ℝ} (hM : 0 < M) (hC : 0 < C)
    (hc : 0 < c) (h1 : ∀ ω, Z ω ^ 2 ≤ ENNReal.ofReal M * E ω)
    (h2 : ENNReal.ofReal c ≤ ∫⁻ ω, Z ω ∂P) (h3 : ∫⁻ ω, E ω ∂P ≤ ENNReal.ofReal C) :
    ENNReal.ofReal (c ^ 2 / (16 * M * C)) ≤
      P {ω | ENNReal.ofReal (c / 2) ≤ Z ω ∧ E ω ≤ ENNReal.ofReal (M * (4 * C / c) ^ 2)} := by
  set G : ℝ := 4 * C / c with hG
  have hG0 : 0 < G := by positivity
  set A := {ω | ENNReal.ofReal (c / 2) ≤ Z ω ∧ E ω ≤ ENNReal.ofReal (M * G ^ 2)} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const hZ).inter (measurableSet_le hE measurable_const)
  have hpt : ∀ ω, Z ω ≤ ENNReal.ofReal (c / 2) + A.indicator (fun _ => ENNReal.ofReal (M * G)) ω +
      ENNReal.ofReal (1 / G) * E ω := by
    intro ω
    rcases le_or_gt (E ω) (ENNReal.ofReal (M * G ^ 2)) with hEω | hEω
    · rcases le_or_gt (ENNReal.ofReal (c / 2)) (Z ω) with hZω | hZω
      · rw [indicator_of_mem (show ω ∈ A from ⟨hZω, hEω⟩)]
        have : Z ω ≤ ENNReal.ofReal (M * G) := by
          rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity)]
          refine (h1 ω).trans ((mul_le_mul_right hEω _).trans ?_)
          rw [← ENNReal.ofReal_mul hM.le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        exact this.trans (le_add_self.trans le_self_add)
      · exact hZω.le.trans (le_self_add.trans le_self_add)
    · have : Z ω ≤ ENNReal.ofReal (1 / G) * E ω := by
        rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, sq (E ω), ← mul_assoc]
        refine (h1 ω).trans ?_
        gcongr
        refine le_trans (le_of_eq ?_) (mul_le_mul_right hEω.le _)
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      exact this.trans le_add_self
  have hint := h2.trans (lintegral_mono hpt)
  have hm1 : Measurable fun ω => ENNReal.ofReal (c / 2) +
      A.indicator (fun _ => ENNReal.ofReal (M * G)) ω :=
    (measurable_const.indicator hAm).const_add _
  rw [lintegral_add_left hm1, lintegral_add_left measurable_const, lintegral_indicator_const hAm, lintegral_const,
    measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hint
  have h4 : ENNReal.ofReal (1 / G) * ∫⁻ ω, E ω ∂P ≤ ENNReal.ofReal (c / 4) := by
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hG]; field_simp))
  have hPA : P A = ENNReal.ofReal (P.real A) := (ofReal_measureReal (measure_ne_top _ _)).symm
  have h5 := hint.trans (add_le_add_right h4 _)
  rw [hPA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  rw [hPA]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have h6 : c / 4 ≤ M * G * P.real A := by linarith
  have h7 : M * G * P.real A * (4 * c) = P.real A * (16 * M * C) := by rw [hG]; field_simp; ring
  nlinarith

end IGBlueprint.Lib.ExtBeffara
