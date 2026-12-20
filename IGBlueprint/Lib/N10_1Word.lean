import IGBlueprint.Lib.N10_1Cut
import IGBlueprint.Lib.N15_3Ins

/-!
# Node 10.1: from the word to the marked word

The observable of node 10.1 reads the images of right marks at `0`, `x` and `2x` and of a left mark
at `0`. Passive marks (weight `0`) do not change the chord (`N15_3.chordal_insR`,
`N15_3.chordal_insL`) nor the cumulatives (`N15_3.cum_insR`, `N15_3.cum_insL`), so the stage tail
may be proved for words carrying these four marks.

* `exists_cut`: the insertion position of a value in a monotone sequence;
* `step_R`, `step_L`: one passive mark more, keeping the old positions;
* `cum_right_eq`, `cum_left_eq`: the cumulatives as filtered sums on an ordered word;
* `capPower_of_marked_tail`: `CapPower` from the stage tail on marked ordered words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

open IGBlueprint

/-- The insertion position of `z` in a monotone sequence. -/
theorem exists_cut {m : ℕ} (f : Fin m → ℝ) (hf : Monotone f) (z : ℝ) :
    ∃ n ≤ m, (∀ i : Fin m, (i : ℕ) < n → f i ≤ z) ∧ (∀ i : Fin m, n ≤ (i : ℕ) → z ≤ f i) := by
  classical
  set S := Finset.univ.filter (fun i : Fin m => f i < z) with hS
  have h1 : ∀ i : Fin m, f i < z → (i : ℕ) < S.card := by
    intro i hi
    have hsub : Finset.Iic i ⊆ S := fun j hj => by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hf (Finset.mem_Iic.1 hj)) hi⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  have h2 : ∀ i : Fin m, z ≤ f i → S.card ≤ (i : ℕ) := by
    intro i hi
    have hsub : S ⊆ Finset.Iio i := fun j hj => by
      rw [hS, Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hc
      exact absurd (hf (not_lt.1 hc)) (not_le.2 (lt_of_lt_of_le hj.2 hi))
    have := Finset.card_le_card hsub
    rwa [Fin.card_Iio] at this
  refine ⟨S.card, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Finset.card_fin m
  · by_contra hc
    exact absurd (h2 i (not_le.1 hc).le) (not_le.2 hi)
  · by_contra hc
    exact absurd (h1 i (not_le.1 hc)) (not_lt.2 hi)

/-- **A passive right mark at `z ≥ 0`.** -/
theorem step_R {k : ℝ} (hk : 0 < k) (w : Word) (hw : w.ordered) {z : ℝ} (hz : 0 ≤ z) :
    ∃ w' : Word, w'.ordered ∧ chordal k w' = chordal k w ∧ (∀ s r, w'.cum s r = w.cum s r) ∧
      (∃ i, w'.xR i = z) ∧ (∀ y, (∃ i, w.xR i = y) → ∃ i, w'.xR i = y) ∧
      (∀ y, (∃ j, w.xL j = y) → ∃ j, w'.xL j = y) := by
  obtain ⟨n, hn, hlo, hhi⟩ := exists_cut w.xR hw.2.2.1 z
  refine ⟨N15_3.insR w n z, N15_3.ordered_insR hw hn hz hlo hhi,
    N15_3.chordal_insR hk hw hn hz hlo hhi, fun s r => N15_3.cum_insR w hn z s r,
    ⟨⟨n, by rw [← N15_3.len_insR hn z]; omega⟩, ?_⟩, ?_, ?_⟩
  · show ((N15_3.insR w n z).right.get _).1 = z
    rw [N15_3.get_insR_self hn]
  · rintro y ⟨i, rfl⟩
    refine ⟨N15_3.skip n (N15_3.len_insR hn z) i, ?_⟩
    show ((N15_3.insR w n z).right.get _).1 = (w.right.get i).1
    rw [N15_3.get_skip hn]
  · rintro y ⟨j, rfl⟩
    exact ⟨j, rfl⟩

/-- **A passive left mark at `z ≤ 0`.** -/
theorem step_L {k : ℝ} (hk : 0 < k) (w : Word) (hw : w.ordered) {z : ℝ} (hz : z ≤ 0) :
    ∃ w' : Word, w'.ordered ∧ chordal k w' = chordal k w ∧ (∀ s r, w'.cum s r = w.cum s r) ∧
      (∃ j, w'.xL j = z) ∧ (∀ y, (∃ i, w.xR i = y) → ∃ i, w'.xR i = y) ∧
      (∀ y, (∃ j, w.xL j = y) → ∃ j, w'.xL j = y) := by
  obtain ⟨n, hn, hlo, hhi⟩ := exists_cut (fun j => -w.xL j)
    (fun a b hab => neg_le_neg (hw.1 hab)) (-z)
  have hlo' : ∀ i : Fin w.left.length, (i : ℕ) < n → z ≤ w.xL i := fun i hi =>
    neg_le_neg_iff.1 (hlo i hi)
  have hhi' : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i ≤ z := fun i hi =>
    neg_le_neg_iff.1 (hhi i hi)
  refine ⟨N15_3.insL w n z, N15_3.ordered_insL hw hn hz hlo' hhi',
    N15_3.chordal_insL hk hw hn hz hlo' hhi', fun s r => N15_3.cum_insL w hn z s r,
    ⟨⟨n, by rw [← N15_3.len_insL hn z]; omega⟩, ?_⟩, ?_, ?_⟩
  · show ((N15_3.insL w n z).left.get _).1 = z
    rw [N15_3.get_insL_self hn]
  · rintro y ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro y ⟨j, rfl⟩
    refine ⟨N15_3.skip n (N15_3.len_insL hn z) j, ?_⟩
    show ((N15_3.insL w n z).left.get _).1 = (w.left.get j).1
    rw [N15_3.get_skipL hn]

/-- The right cumulative of an ordered word as a filtered sum. -/
theorem cum_right_eq (w : Word) (hw : w.ordered) (z : ℝ) :
    w.cum .right z = ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ z), w.ρR i := by
  have h : w.cum .right z = ∑ i : Fin w.right.length, if |w.xR i| ≤ z then w.ρR i else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hw.2.2.2 i)]

/-- The left cumulative of an ordered word as a filtered sum. -/
theorem cum_left_eq (w : Word) (hw : w.ordered) (z : ℝ) :
    w.cum .left z = ∑ j ∈ Finset.univ.filter (fun j => -w.xL j ≤ z), w.ρL j := by
  have h : w.cum .left z = ∑ j : Fin w.left.length, if |w.xL j| ≤ z then w.ρL j else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by rw [abs_of_nonpos (hw.2.1 j)]

/-- `real_approaches_le` for an ordered word, with the Koebe step `koebeCut`. -/
theorem real_approaches_le_ord {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {x u b : ℝ} (hx : 0 < x) (hu : 2 < u) (hb : 0 ≤ b)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      e.law {ω | QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (1 / (4 * u) * x)) (X ω)} ≤
        ENNReal.ofReal b) :
    (chordal K w).real (N9_2.approaches x (1 / (4 * u))) ≤ b := by
  refine real_chordal_le_of_runs hK hw (measurableSet_approaches _ _) hb fun e X hR => ?_
  refine le_trans (measure_mono_ae ?_) (h e X hR)
  have hh0 : (0 : ℝ) < 1 / (4 * u) := by
    have : (0 : ℝ) < u := by linarith
    positivity
  have hh1 : 1 / (4 * u) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  filter_upwards [N9_2Flow.ae_driver hR] with ω hd hω
  exact koebeCut (X ω) hd.1 hd.2.1 hd.2.2 hx hh0 hh1 hω

/-- **`CapPower` from the stage tail on marked ordered words**: right marks at `0`, `x`, `2x` and
a left mark at `0`. -/
theorem capPower_of_marked_tail {k B r m a C' : ℝ} (hk : ordinary k) (ha : 0 < a) (hC' : 0 < C')
    (h : ∀ w : Word, w.ordered → (∃ i, w.xR i = 0) → (∃ j, w.xL j = 0) →
      (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x → (∃ i, w.xR i = x) →
      (∃ i, w.xR i = 2 * x) →
      (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum .right z) → (∀ z, 2 * x ≤ z → m ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
        e.law {ω | QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (1 / (4 * u) * x))
          (X ω)} ≤ ENNReal.ofReal (C' * u ^ (-a))) :
    N9_2.CapPower k B r m a (C' * 4 ^ a) := by
  refine capPower_of_tail ha hC' fun w hw hL x hx hr hm u hu => ?_
  have hk0 := hk.1
  obtain ⟨w1, o1, c1, s1, m1, pR1, -⟩ := step_R hk0 w hw.1 (le_refl (0 : ℝ))
  obtain ⟨w2, o2, c2, s2, m2, pR2, -⟩ := step_R hk0 w1 o1 hx.le
  obtain ⟨w3, o3, c3, s3, m3, pR3, -⟩ := step_R hk0 w2 o2 (by linarith : (0 : ℝ) ≤ 2 * x)
  obtain ⟨w4, o4, c4, s4, m4, pR4, -⟩ := step_L hk0 w3 o3 (le_refl (0 : ℝ))
  have hcum : ∀ s r, w4.cum s r = w.cum s r := fun s r => by rw [s4, s3, s2, s1]
  have hch : chordal k w4 = chordal k w := by rw [c4, c3, c2, c1]
  rw [← hch]
  exact real_approaches_le_ord hk0 o4 hx hu
    (mul_nonneg hC'.le (Real.rpow_nonneg (by linarith) _))
    (h w4 o4 (pR4 0 (pR3 0 (pR2 0 m1))) m4 (fun z hz => by rw [hcum]; exact hL z hz) x hx
      (pR4 x (pR3 x m2)) (pR4 _ m3) (fun z hz => by rw [hcum]; exact hr z hz)
      (fun z hz => by rw [hcum]; exact hm z hz) u hu)

end IGBlueprint.Lib.N10_1
