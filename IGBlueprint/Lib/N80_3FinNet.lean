import IGBlueprint.Lib.N80_3FinRibPts
import IGBlueprint.Lib.N80_3FinDet

/-!
# Node 80.3: separated gaps from finitely many pairs of ribbons

`exists_slopes`: a cut with bounded driver and a gap away from both ends has a pair of ribbons with slopes in a finite grid.
`separated_lower`: hence a uniform lower bound for such cuts, from `EdgeStep` and `RibbonStep1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- The middle of the receiver on its lift, and its length. -/
def mid (M : OuterObservation) (j : Bool) : ℝ := ((M.receiverEnds j).1 + (M.receiverEnds j).2) / 2 + fullTurn * M.offsets j
def len (M : OuterObservation) (j : Bool) : ℝ := (M.receiverEnds j).2 - (M.receiverEnds j).1

theorem in_receiver {M : OuterObservation} {j : Bool} {x : ℝ} (h : |x - mid M j| < len M j / 2) :
    x - fullTurn * M.offsets j ∈ M.receivers j := by
  have h1 := abs_lt.1 h
  unfold mid len at h1
  constructor <;> linarith [h1.1, h1.2]

theorem mid_sep {p : PairParameters} {M : OuterObservation} (hm : M.matched p) {l : ℝ} (hl : 0 < l) (h : ∀ j, l ≤ len M j) :
    mid M true - mid M false ∈ Icc (l / 2) (fullTurn - l / 2) := by
  have h0 : ∀ (j : Bool) (t : ℝ), |t| = l / 4 → mid M j + t - fullTurn * M.offsets j ∈ M.receivers j := fun j t ht =>
    in_receiver (by rw [add_sub_cancel_left, ht]; linarith [h j])
  have a1 : |l / 4| = l / 4 := abs_of_pos (by linarith)
  have a2 : |-(l / 4)| = l / 4 := by rw [abs_neg, a1]
  have h1 := (hm.1 _ (h0 false _ a1) _ (h0 true _ a2)).1
  have h2 := (hm.1 _ (h0 false _ a2) _ (h0 true _ a1)).2
  constructor <;> linarith

/-- The properties of the outer edge given by `EdgeStep`. -/
def EdgeProps (L : ℝ) (I : AnnularCut) : Prop :=
  I.edgeAngle 0 = 0 ∧ (∀ y, I.edgeAngle (y + fullTurn) = I.edgeAngle y + fullTurn) ∧
  ∀ y y' : ℝ, y ≤ y' → (y' - y) / L ≤ I.edgeAngle y' - I.edgeAngle y ∧ I.edgeAngle y' - I.edgeAngle y ≤ L * (y' - y)

variable {L : ℝ} {I : AnnularCut}

theorem EdgeProps.lip (h : EdgeProps L I) (hL : 1 ≤ L) (y y' : ℝ) : |I.edgeAngle y' - I.edgeAngle y| ≤ L * |y' - y| := by
  have h0 : ∀ y y', y ≤ y' → |I.edgeAngle y' - I.edgeAngle y| ≤ L * |y' - y| := fun y y' hy => by
    have h1 := h.2.2 y y' hy
    have h2 : 0 ≤ (y' - y) / L := div_nonneg (by linarith) (by linarith)
    rw [abs_of_nonneg (h2.trans h1.1), abs_of_nonneg (by linarith : 0 ≤ y' - y)]
    exact h1.2
  rcases le_total y y' with hy | hy
  · exact h0 y y' hy
  · rw [abs_sub_comm, abs_sub_comm y']; exact h0 y' y hy

theorem EdgeProps.surj (h : EdgeProps L I) (hL : 1 ≤ L) : Function.Surjective I.edgeAngle := by
  have hL0 : 0 < L := by linarith
  have hc : Continuous I.edgeAngle := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0.le]
    exact h.lip hL y x
  refine hc.surjective (tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hL0))
    (tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_div_const hL0))
  · filter_upwards [eventually_ge_atTop 0] with y hy
    have := (h.2.2 0 y hy).1
    rwa [h.1, sub_zero, sub_zero] at this
  · filter_upwards [eventually_le_atBot 0] with y hy
    have := (h.2.2 y 0 hy).1
    rw [h.1, zero_sub, zero_sub, neg_div] at this
    exact neg_le_neg_iff.1 this

/-- A lower bound for the distance of two heights from their disk angles. -/
theorem EdgeProps.low (h : EdgeProps L I) (hL : 1 ≤ L) {y y' d : ℝ} (hd : 0 < d) (he : d ≤ I.edgeAngle y' - I.edgeAngle y) :
    d / L ≤ y' - y := by
  have hL0 : 0 < L := by linarith
  rcases le_total y y' with hy | hy
  · rw [div_le_iff₀ hL0, mul_comm]
    exact he.trans (h.2.2 y y' hy).2
  · have h1 := (h.2.2 y' y hy).1
    have h2 : 0 ≤ (y - y') / L := div_nonneg (by linarith) hL0.le
    linarith

/-- **The grid of slopes.** -/
theorem exists_slopes {p : PairParameters} {M : OuterObservation} (hM : M.good) (hm : M.matched p) (hL : 1 ≤ L) {b K δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) : ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ I : AnnularCut, EdgeProps L I → I.outer = M → 1 ≤ I.modulus → I.modulus ≤ b →
      |I.driver| ≤ K → I.force - I.driver ∈ Icc δ (fullTurn - δ) →
        ∃ k : Bool → ℤ, (∀ j, |k j| ≤ N) ∧ RibbonFits I (fun j => η * k j) η := by
  have hL0 : 0 < L := by linarith
  have hlen : ∀ j, 0 < len M j := fun j => sub_pos.2 (hM.2.2.2.2.2.2.2.1 j)
  obtain ⟨l, hl, hll⟩ : ∃ l > 0, ∀ j, l ≤ len M j :=
    ⟨min (len M false) (len M true), lt_min (hlen _) (hlen _), fun j => by cases j; exacts [min_le_left _ _, min_le_right _ _]⟩
  set η := min (l / (12 * L * b)) (δ / (5 * b)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have h1 : 12 * L * b * η ≤ l := by
    have := min_le_left (l / (12 * L * b)) (δ / (5 * b))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    linarith
  have h2 : 5 * b * η ≤ δ := by
    have := min_le_right (l / (12 * L * b)) (δ / (5 * b))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    linarith
  set B := (L * (|mid M false| + |mid M true|) + K + fullTurn) / η
  obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
  refine ⟨η, hη0, N, fun I hE hI h1s hsb hW hg => ?_⟩
  set s := I.modulus
  have hs0 : 0 < s := by linarith
  have hsη : 0 < s * η := by positivity
  have hsb' : s * η ≤ b * η := mul_le_mul_of_nonneg_right hsb hη0.le
  choose y hy using fun j => hE.surj hL (mid M j)
  set st : Bool → ℝ := fun j => if j then I.force else I.driver
  have hst : ∀ j, |st j| ≤ K + fullTurn := fun j => by
    have h3 := abs_le.1 hW
    have h4 := turn_pos
    cases j
    · show |I.driver| ≤ _; linarith
    · show |I.force| ≤ _
      rw [abs_le]; constructor <;> linarith [hg.1, hg.2, h3.1, h3.2]
  have hyb : ∀ j, |y j| ≤ L * |mid M j| := fun j => by
    have h3 : ∀ z, |z| ≤ L * |I.edgeAngle z| := fun z => by
      rcases le_total 0 z with hz | hz
      · have := (hE.2.2 0 z hz).1
        rw [hE.1, sub_zero, sub_zero, div_le_iff₀ hL0] at this
        rw [abs_of_nonneg hz]
        nlinarith [le_abs_self (I.edgeAngle z)]
      · have := (hE.2.2 z 0 hz).1
        rw [hE.1, zero_sub, zero_sub, div_le_iff₀ hL0] at this
        rw [abs_of_nonpos hz]
        nlinarith [neg_abs_le (I.edgeAngle z)]
    simpa [hy j] using h3 (y j)
  set k : Bool → ℤ := fun j => round ((y j - st j) / (s * η))
  have hk : ∀ j, |landing I (fun j => η * k j) j - y j| ≤ s * η / 2 := fun j => by
    have h3 := abs_sub_round ((y j - st j) / (s * η))
    have e : landing I (fun j => η * k j) j - y j = -(((y j - st j) / (s * η) - (k j : ℝ)) * (s * η)) := by
      show st j + η * k j * s - y j = _
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hsη]
    nlinarith
  refine ⟨k, fun j => ?_, fun j z hz => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h3 := abs_sub_round ((y j - st j) / (s * η))
    have h4 : |(y j - st j) / (s * η)| ≤ B := by
      rw [abs_div, abs_of_pos hsη]
      have h5 : |y j - st j| ≤ L * (|mid M false| + |mid M true|) + K + fullTurn := by
        have h6 : |mid M j| ≤ |mid M false| + |mid M true| := by
          cases j; exacts [le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)]
        have h7 := mul_le_mul_of_nonneg_left h6 hL0.le
        linarith [abs_sub (y j) (st j), hyb j, hst j]
      exact div_le_div₀ ((abs_nonneg _).trans h5) h5 hη0 (by nlinarith)
    have h5 : |((k j : ℤ) : ℝ)| ≤ N := by
      have e : ((k j : ℤ) : ℝ) = (y j - st j) / (s * η) - ((y j - st j) / (s * η) - k j) := by ring
      rw [e]
      linarith [abs_sub ((y j - st j) / (s * η)) ((y j - st j) / (s * η) - k j)]
    exact_mod_cast h5
  · rw [hI]
    refine in_receiver ?_
    have h3 : |z - y j| ≤ 3 * (b * η) := by
      have e : z - y j = (z - landing I (fun j => η * k j) j) + (landing I (fun j => η * k j) j - y j) := by ring
      rw [e]
      have hz' : |z - landing I (fun j => η * k j) j| ≤ 2 * η * s := hz
      linarith [abs_add_le (z - landing I (fun j => η * k j) j) (landing I (fun j => η * k j) j - y j), hk j]
    have h4 := hE.lip hL (y j) z
    rw [hy j] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hL0.le
    linarith [hll j]
  · show 5 * η * s ≤ _
    linarith [hg.1]
  · show _ ≤ fullTurn - 5 * η * s
    linarith [hg.2]
  · have h3 := mid_sep hm hl hll
    have h4 : l / 2 / L ≤ y true - y false := hE.low hL (by linarith) (by rw [hy, hy]; exact h3.1)
    have h5 : l / 2 / L ≤ y false + fullTurn - y true := hE.low hL (by linarith) (by rw [hE.2.1, hy, hy]; linarith [h3.2])
    have h6 : 6 * (b * η) ≤ l / 2 / L := by rw [le_div_iff₀ hL0]; linarith
    have h7 := abs_le.1 (hk true)
    have h8 := abs_le.1 (hk false)
    show _ ∈ Icc (5 * η * s) (fullTurn - 5 * η * s)
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

/-- **Separated gaps**: a uniform lower bound. -/
theorem separated_lower (hE : EdgeStep) (hR : RibbonStep1) {p : PairParameters} (hp : p.good) {M : OuterObservation} (hM : M.good)
    (hm : M.matched p) {a b K δ : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b → |I.driver| ≤ K →
      I.force - I.driver ∈ Icc δ (fullTurn - δ) → Sure p I ε := by
  obtain ⟨L, hL, hE⟩ := hE
  obtain ⟨η, hη, N, hN⟩ := exists_slopes (K := K) hM hm hL (b := b) (by linarith) hδ
  choose ε hε h using fun k : Bool → ℤ => hR p hp M hM hm a b K η (fun j => η * k j) (by linarith) hab hη
  have hfin : {k : Bool → ℤ | ∀ j, |k j| ≤ N}.Finite := by
    refine (Set.Finite.pi' (ι := Bool) (t := fun _ => Icc (-(N : ℤ)) N) fun _ => finite_Icc _ _).subset fun k hk j => ?_
    exact ⟨(abs_le.1 (hk j)).1, (abs_le.1 (hk j)).2⟩
  refine ⟨hfin.toFinset.inf ε, (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun k _ => hε k, fun I h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨k, hk, hf⟩ := hN I (hE I h1 (ha.trans h4.1)) h3 (ha.trans h4.1) h4.2 h5 h6
  obtain ⟨G, g1, g2, g3⟩ := h k I h1 h2 h3 h4 h5 hf
  exact ⟨G, g1, (Finset.inf_le (hfin.mem_toFinset.2 hk)).trans g2, g3⟩

end IGBlueprint.Lib.N80_3Fin
