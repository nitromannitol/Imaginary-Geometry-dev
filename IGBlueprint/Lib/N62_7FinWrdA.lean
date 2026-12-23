import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N62_7FinAsm

/-!
# Node 62.7: the cumulatives of the words on the two banks

`wordStep : WordStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

variable {a : Arrival}

/-- The data seen from the chosen corner, on the near bank and on the far bank. -/
theorem viewed_value (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} (hj : j ≤ a.turns) :
    (∀ x ∈ Ioo (nearEnd a) 0, ((a.viewedData a.chosen).withHeight (a.tilt j)).value x = -lam a.k - j * period a.k) ∧
    ∀ x ∈ Ioo (-a.width) (nearEnd a),
      ((a.viewedData a.chosen).withHeight (a.tilt j)).value x = lam a.k - (j+1) * period a.k := by
  have hm : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  have hin : ∀ z, a.corners.1 < z → z < a.corners.2 →
      a.slitData.value z = arriveHeight a.k a.index (if z < a.seam then .left else .right) := fun z hz hz' =>
    ite_eq_right (not_or.2 ⟨not_lt.2 hz.le, not_lt.2 hz'.le⟩)
  have hv : ∀ x, ((a.viewedData a.chosen).withHeight (a.tilt j)).value x =
      a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * x) + ((a.turns - j : ℕ) : ℝ) * period a.k := fun _ => rfl
  have el : ∀ n, arriveHeight a.k n .left = lam a.k - period a.k + n * period a.k := fun _ => rfl
  have er : ∀ n, arriveHeight a.k n .right = -lam a.k + n * period a.k := fun _ => rfl
  simp only [hv, Nat.cast_sub hj]
  by_cases hi : a.index ≤ 0
  · have hc : a.chosen = .right := ite_eq_left hi
    have ht : (a.turns : ℝ) = -(a.index : ℝ) := by
      have h1 : a.turns = (-a.index).toNat := ite_eq_left hi
      have h2 : (a.turns : ℤ) = -a.index := by rw [h1]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    have hn : nearEnd a = a.seam - a.corners.2 := by
      unfold nearEnd; rw [hc, port_right]; simp [Side.sign]
    rw [hc, hn, ht, port_right]
    unfold Arrival.width
    simp only [Side.sign, one_mul]
    constructor
    · intro x hx
      rw [hin _ (by linarith [hx.1]) (by linarith [hx.2]), ite_eq_right (not_lt.2 (by linarith [hx.1])), er]; ring
    · intro x hx
      rw [hin _ (by linarith [hx.1]) (by linarith [hx.2]), ite_eq_left (by linarith [hx.2]), el]; ring
  · have hc : a.chosen = .left := ite_eq_right hi
    have ht : (a.turns : ℝ) = (a.index : ℝ) - 1 := by
      have h1 : a.turns = (a.index-1).toNat := ite_eq_right hi
      have h2 : (a.turns : ℤ) = a.index - 1 := by rw [h1]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    have hn : nearEnd a = a.corners.1 - a.seam := by
      unfold nearEnd; rw [hc, port_left]; simp [Side.sign]
    rw [hc, hn, ht, port_left]
    unfold Arrival.width
    simp only [Side.sign]
    constructor
    · intro x hx
      rw [hin _ (by linarith [hx.2]) (by linarith [hx.1]), ite_eq_left (by linarith [hx.1]), el]; ring
    · intro x hx
      rw [hin _ (by linarith [hx.2]) (by linarith [hx.1]), ite_eq_right (not_lt.2 (by linarith [hx.2])), er]; ring

/-- The cumulative at a point where the data are constant. -/
theorem cum_of (hk : flowing a.k) {j : ℕ} (hv : (a.data j).valid) {c : ℝ} {v : ℝ} (h0 : 0 ≤ v) {U : Set ℝ} (hU : IsOpen U)
    (hvU : -v ∈ U) (h : ∀ x ∈ U, (a.data j).value x = c) : -lam a.k * (1 + (a.word j).cum .left v) = c := by
  have h1 := N5_2Fin.cum_left_lim (k := a.k) hk.1 hv 0 0 h0
  rw [zero_mul, add_zero, add_zero] at h1
  refine h1.trans (N5_2Fin.limL_eq ?_)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hvU)] with x hx using h x hx

/-- **The cumulatives of the words on the two banks.** -/
theorem wordStep : WordStep := by
  intro a hk hb S j hj
  have hv := data_valid S hb j
  obtain ⟨hN, hF⟩ := viewed_value S hj
  obtain ⟨n1, n2⟩ := nearEnd_mem S
  have hl := lam_pos hk
  have near : ∀ q : ℝ, -lam a.k * (1 + q) = -lam a.k - j * period a.k → q = j * period a.k / lam a.k := fun q h => by
    rw [eq_div_iff hl.ne']; linarith
  have far : ∀ q : ℝ, -lam a.k * (1 + q) = lam a.k - (j+1) * period a.k → q = -2 + (j+1) * period a.k / lam a.k := fun q h => by
    have : q + 2 = (j+1) * period a.k / lam a.k := by rw [eq_div_iff hl.ne']; linarith
    linarith
  by_cases ht : j < a.turns
  · have hd : a.data j = Arrival.intermediate a.k a.width ((a.viewedData a.chosen).withHeight (a.tilt j)) := ite_eq_left ht
    have hw := width_pos S
    have hval : ∀ x < (0:ℝ), (a.data j).value x =
        ((a.viewedData a.chosen).withHeight (a.tilt j)).value (a.width * x / (a.width - x)) := fun x hx => by
      rw [hd]
      show Steps.value _ (value (targetMap (-a.width) (realPt x))).re - (if a.width < x then _ else _) = _
      rw [target_real (by linarith), ite_eq_right (not_lt.2 (by linarith)), sub_zero]
    unfold nearLen
    simp only [ite_eq_left ht]
    set L := a.width * (-nearEnd a) / (nearEnd a + a.width)
    have hN0 : 0 < nearEnd a + a.width := by linarith
    constructor
    · intro v hvv
      refine near _ (cum_of hk hv hvv.1.le (isOpen_Ioo (a := -L) (b := 0)) ⟨by linarith [hvv.2], by linarith [hvv.1]⟩ ?_)
      intro x hx
      rw [hval x hx.2]
      refine hN _ ⟨?_, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hx.2) (by linarith [hx.2])⟩
      have h1 : -x < L := by linarith [hx.1]
      rw [lt_div_iff₀ hN0] at h1
      rw [lt_div_iff₀ (by linarith [hx.2])]
      nlinarith
    · intro x hx
      have hx0 : x < 0 := hx.2.trans n2
      have hx1 : 0 < x + a.width := by linarith [hx.1]
      have hneg : a.width * x / (x + a.width) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hx0) hx1
      rw [abs_of_neg hneg]
      refine far _ (cum_of hk hv (by linarith) (isOpen_Iio (a := -L)) ?_ ?_)
      · rw [neg_neg, mem_Iio]
        show a.width * x / (x + a.width) < -L
        rw [← neg_div, div_lt_div_iff₀ hx1 hN0]
        have := hx.2
        nlinarith [mul_pos hw hw]
      · intro y hy
        have hy' : y < -L := hy
        have hL : 0 < L := div_pos (mul_pos hw (by linarith)) hN0
        have hy0 : y < 0 := by linarith
        rw [hval y hy0]
        have hy1 : 0 < a.width - y := by linarith
        refine hF _ ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hy1]; nlinarith
        · have h1 : L < -y := by linarith
          rw [div_lt_iff₀ hN0] at h1
          rw [div_lt_iff₀ hy1]
          nlinarith
  · have hd : a.data j = (a.viewedData a.chosen).withHeight (a.tilt j) := ite_eq_right ht
    unfold nearLen
    simp only [ite_eq_right ht]
    constructor
    · intro v hvv
      refine near _ (cum_of hk hv hvv.1.le (isOpen_Ioo (a := nearEnd a) (b := 0)) ⟨by linarith [hvv.2], by linarith [hvv.1]⟩ ?_)
      intro x hx; rw [hd]; exact hN x hx
    · intro x hx
      have hx0 : x < 0 := hx.2.trans n2
      rw [abs_of_neg hx0]
      refine far _ (cum_of hk hv (by linarith) (isOpen_Ioo (a := -a.width) (b := nearEnd a)) (by rw [neg_neg]; exact hx) ?_)
      intro y hy; rw [hd]; exact hF y hy

end IGBlueprint.Lib.N62_7Fin
