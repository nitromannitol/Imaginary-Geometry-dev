import IGBlueprint.Lib.N5_1End
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N15_3Ins

/-!
# Node 5.1: protected real intervals

IG.tex 1919-1964. Let `J ⊆ s.ray` be open and connected with `w.cum s |x| = r` on `J`, and
`r ≥ κ/2 - 2`. Then the chord misses `J`.

* A passive mark at `0` on the side of `J` does not change the chord (`N15_3.chordal_insR`,
  `chordal_insL`), nor the cumulatives. After it is inserted, every point of `J` has a mark of its
  side strictly nearer to `0`.
* A point of `J` that is a mark is not visited up to the lifetime: node 4.4 in its covered case
  (`N4_4.ae_ne_of_runs_covered`), which needs only `crit κ < r` and no condition on earlier sums.
* Any other point `y ∈ J` lies strictly between the last mark `x_j < y` and a rational `a` below
  the next mark; the right marks up to `x_j` weigh `w.cum s |y| = r ≥ κ/2 - 2`. So Lemma GB7a of
  Leo's library (`Sec5.GB7aAbove4.gb7aEvol_right_any`, `gb7aEvol_left_any`) excludes a visit of
  `(x_j, a)` up to and including the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_1Full

open IGBlueprint InteractingSLE

theorem mem_sites_left {w : Word} {y : ℝ} :
    y ∈ w.sites .left ↔ ∃ i : Fin w.left.length, w.xL i = y := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (y, b) ∈ w.left from hb)
    exact ⟨i, by show (w.left.get i).1 = y; rw [hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨w.ρL i, show (w.xL i, w.ρL i) ∈ w.left from List.mem_iff_get.2 ⟨i, rfl⟩⟩

/-- **The chord from the runs.** -/
theorem n5_1_of_runs {k : ℝ} {w : Word} {J : Set ℝ} (hk : ordinary k) (hw : w.ordered)
    (hJ : IsOpen J)
    (hruns : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ J, (X ω).η t ≠ (y : ℂ)) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  obtain ⟨e, X, hR, -, -⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw)
  rw [N6_3.chordal_eq_raw hk.1 hw hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    (N5_1.measurableSet_disjoint hJ)).2 ?_
  filter_upwards [hruns e X hR, N9_2Flow.ae_driver hR] with ω hω hd
  show Disjoint (Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace J
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hd.1)]
  refine Set.disjoint_left.2 fun x hx hxJ => ?_
  obtain ⟨t, ht, hη⟩ := N5_1.hit_time hd.1 hx
  exact hω t ht x hxJ hη

/-- **The right side on a run**, with a right mark at `0`. -/
theorem runs_right {k : ℝ} {w : Word} {J : Set ℝ} {r : ℝ} (hk : ordinary k) (hw : w.ordered)
    (hJ : OpenReading w .right J r) (hr : avoid k ≤ r) (h0 : (0 : ℝ) ∈ w.sites .right)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ J, (X ω).η t ≠ (y : ℂ) := by
  have hav : avoid k = k / 2 - 2 := rfl
  have hcr : crit k = k / 2 - 4 := rfl
  have hpos : ∀ {y : ℝ}, y ∈ J → 0 < y := fun hy => by
    simpa [Side.ray, Side.sign] using hJ.2.2.1 hy
  have A1 : ∀ᵐ ω ∂e.law, ∀ j : Fin w.right.length, w.xR j ∈ J →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xR j : ℂ) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : w.xR j ∈ J
    · have hp := hpos hj
      filter_upwards [N4_4.ae_ne_of_runs_covered hk hw (N2_7Life.mem_sites_right.2 ⟨j, rfl⟩)
        (hJ.2.2.1 hj) ⟨0, h0, by rw [abs_zero, abs_of_pos hp]; exact hp⟩
        (by rw [hJ.2.2.2 _ hj, hcr]; linarith) hR] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hj
  have A2 : ∀ᵐ ω ∂e.law, ∀ (j : Fin w.right.length) (a : ℚ),
      (∀ i, w.xR j < w.xR i → (a : ℝ) ≤ w.xR i) →
      k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR j), w.ρR i →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ Ioo (w.xR j) (a : ℝ), (X ω).η t ≠ (y : ℂ) := by
    obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
    have := hP
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro a
    by_cases hA : ∀ i, w.xR j < w.xR i → (a : ℝ) ≤ w.xR i
    · by_cases hB : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR j), w.ρR i
      · filter_upwards [Sec5.GB7aAbove4.gb7aEvol_right_any (η := fun ω => (X ω).η) hk.1 hw hE
          (by filter_upwards [hae] with ω hω using hω.2.1) hA hB] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun ω _ hB' => absurd hB' hB
    · exact Eventually.of_forall fun ω hA' => absurd hA' hA
  filter_upwards [A1, A2] with ω h1 h2
  intro t ht y hy he
  by_cases hs : ∃ j, w.xR j = y
  · obtain ⟨j, rfl⟩ := hs
    exact h1 j hy t ht he
  push Not at hs
  have hy0 := hpos hy
  obtain ⟨j0, hj0⟩ := N2_7Life.mem_sites_right.1 h0
  set S := Finset.univ.filter (fun i => w.xR i < y) with hSdef
  have hSne : S.Nonempty := ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj0]; exact hy0⟩⟩
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image w.xR hSne
  have hjy : w.xR j < y := (Finset.mem_filter.1 hjS).2
  have habove : ∀ i, w.xR j < w.xR i → y < w.xR i := fun i hi => by
    by_contra hle
    push Not at hle
    have h := hjmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hle (hs i)⟩)
    linarith
  set T := insert (y + 1) ((Finset.univ.filter fun i => w.xR j < w.xR i).image w.xR) with hT
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  have hym : y < T.min' hTne := by
    refine (Finset.lt_min'_iff T hTne).2 fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact habove i (Finset.mem_filter.1 hi).2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hym
  have hnext : ∀ i, w.xR j < w.xR i → (a : ℝ) ≤ w.xR i := fun i hi =>
    ha2.le.trans (Finset.min'_le T _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))))
  have hfilt : Finset.univ.filter (fun i => w.xR i ≤ w.xR j) =
      Finset.univ.filter (fun i => w.xR i ≤ y) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      linarith
    · intro h
      by_contra hc
      push Not at hc
      linarith [habove i hc]
  have hS : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR j), w.ρR i := by
    rw [hfilt, ← N5_1End.cum_right_eq w hw y, ← abs_of_pos hy0, hJ.2.2.2 y hy]
    linarith
  exact h2 j a hnext hS t ht y ⟨hjy, ha1⟩ he

/-- **The left side on a run**, with a left mark at `0`. -/
theorem runs_left {k : ℝ} {w : Word} {J : Set ℝ} {r : ℝ} (hk : ordinary k) (hw : w.ordered)
    (hJ : OpenReading w .left J r) (hr : avoid k ≤ r) (h0 : (0 : ℝ) ∈ w.sites .left)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ J, (X ω).η t ≠ (y : ℂ) := by
  have hav : avoid k = k / 2 - 2 := rfl
  have hcr : crit k = k / 2 - 4 := rfl
  have hneg : ∀ {y : ℝ}, y ∈ J → y < 0 := fun hy => by
    have h := hJ.2.2.1 hy
    simp only [Side.ray, Side.sign, mem_setOf_eq] at h
    linarith
  have A1 : ∀ᵐ ω ∂e.law, ∀ j : Fin w.left.length, w.xL j ∈ J →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xL j : ℂ) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : w.xL j ∈ J
    · have hp := hneg hj
      filter_upwards [N4_4.ae_ne_of_runs_covered hk hw (mem_sites_left.2 ⟨j, rfl⟩)
        (hJ.2.2.1 hj) ⟨0, h0, by rw [abs_zero, abs_of_neg hp]; linarith⟩
        (by rw [hJ.2.2.2 _ hj, hcr]; linarith) hR] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hj
  have A2 : ∀ᵐ ω ∂e.law, ∀ (j : Fin w.left.length) (a : ℚ),
      (∀ i, w.xL i < w.xL j → w.xL i ≤ (a : ℝ)) →
      k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xL j ≤ w.xL i), w.ρL i →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ Ioo (a : ℝ) (w.xL j), (X ω).η t ≠ (y : ℂ) := by
    obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
    have := hP
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro a
    by_cases hA : ∀ i, w.xL i < w.xL j → w.xL i ≤ (a : ℝ)
    · by_cases hB : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xL j ≤ w.xL i), w.ρL i
      · filter_upwards [Sec5.GB7aAbove4.gb7aEvol_left_any (η := fun ω => (X ω).η) hk.1 hw hE
          (by filter_upwards [hae] with ω hω using hω.2.1) hA hB] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun ω _ hB' => absurd hB' hB
    · exact Eventually.of_forall fun ω hA' => absurd hA' hA
  filter_upwards [A1, A2] with ω h1 h2
  intro t ht y hy he
  by_cases hs : ∃ j, w.xL j = y
  · obtain ⟨j, rfl⟩ := hs
    exact h1 j hy t ht he
  push Not at hs
  have hy0 := hneg hy
  obtain ⟨j0, hj0⟩ := mem_sites_left.1 h0
  set S := Finset.univ.filter (fun i => y < w.xL i) with hSdef
  have hSne : S.Nonempty := ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj0]; exact hy0⟩⟩
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image w.xL hSne
  have hjy : y < w.xL j := (Finset.mem_filter.1 hjS).2
  have hbelow : ∀ i, w.xL i < w.xL j → w.xL i < y := fun i hi => by
    by_contra hle
    push Not at hle
    have h := hjmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hle (hs i).symm⟩)
    linarith
  set T := insert (y - 1) ((Finset.univ.filter fun i => w.xL i < w.xL j).image w.xL) with hT
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  have hym : T.max' hTne < y := by
    refine (Finset.max'_lt_iff T hTne).2 fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact hbelow i (Finset.mem_filter.1 hi).2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hym
  have hnext : ∀ i, w.xL i < w.xL j → w.xL i ≤ (a : ℝ) := fun i hi =>
    (Finset.le_max' T _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))).trans ha1.le
  have hfilt : Finset.univ.filter (fun i => w.xL j ≤ w.xL i) =
      Finset.univ.filter (fun i => (-w.xL) i ≤ -y) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_le_neg_iff]
    constructor
    · intro h
      linarith
    · intro h
      by_contra hc
      push Not at hc
      linarith [hbelow i hc]
  have hS : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xL j ≤ w.xL i), w.ρL i := by
    rw [hfilt, ← N5_1End.cum_left_eq w hw hy0, hJ.2.2.2 y hy]
    linarith
  exact h2 j a hnext hS t ht y ⟨ha2, hjy⟩ he

/-- **Node 5.1.** -/
theorem n5_1_full (k : ℝ) (w : Word) (s : Side) (J : Set ℝ) (r : ℝ)
    (hk : ordinary k) (hw : w.ready) (hJ : OpenReading w s J r) (hr : avoid k ≤ r) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  cases s with
  | right =>
    have hn : 0 ≤ w.right.length := Nat.zero_le _
    have hlo : ∀ i : Fin w.right.length, (i : ℕ) < 0 → w.xR i ≤ 0 := fun i hi =>
      absurd hi (Nat.not_lt_zero _)
    have hhi : ∀ i : Fin w.right.length, 0 ≤ (i : ℕ) → (0 : ℝ) ≤ w.xR i := fun i _ =>
      hw.1.2.2.2 i
    rw [← N15_3.chordal_insR hk.1 hw.1 hn le_rfl hlo hhi]
    have hw' := N15_3.ordered_insR hw.1 hn le_rfl hlo hhi
    have hJ' : OpenReading (N15_3.insR w 0 0) .right J r :=
      ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun x hx => by rw [N15_3.cum_insR w hn]; exact hJ.2.2.2 x hx⟩
    have h0 : (0 : ℝ) ∈ (N15_3.insR w 0 0).sites .right :=
      ⟨0, show ((0 : ℝ), (0 : ℝ)) ∈ w.right.insertIdx 0 (0, 0) by simp⟩
    exact n5_1_of_runs hk hw' hJ.1 fun e X hR => runs_right hk hw' hJ' hr h0 hR
  | left =>
    have hn : 0 ≤ w.left.length := Nat.zero_le _
    have hlo : ∀ i : Fin w.left.length, (i : ℕ) < 0 → (0 : ℝ) ≤ w.xL i := fun i hi =>
      absurd hi (Nat.not_lt_zero _)
    have hhi : ∀ i : Fin w.left.length, 0 ≤ (i : ℕ) → w.xL i ≤ 0 := fun i _ => hw.1.2.1 i
    rw [← N15_3.chordal_insL hk.1 hw.1 hn le_rfl hlo hhi]
    have hw' := N15_3.ordered_insL hw.1 hn le_rfl hlo hhi
    have hJ' : OpenReading (N15_3.insL w 0 0) .left J r :=
      ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun x hx => by rw [N15_3.cum_insL w hn]; exact hJ.2.2.2 x hx⟩
    have h0 : (0 : ℝ) ∈ (N15_3.insL w 0 0).sites .left :=
      ⟨0, show ((0 : ℝ), (0 : ℝ)) ∈ w.left.insertIdx 0 (0, 0) by simp⟩
    exact n5_1_of_runs hk hw' hJ.1 fun e X hR => runs_left hk hw' hJ' hr h0 hR

end IGBlueprint.Lib.N5_1Full
