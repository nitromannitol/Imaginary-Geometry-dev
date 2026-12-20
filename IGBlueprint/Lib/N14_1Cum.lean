import IGBlueprint.Lib.N7_1Norm

/-!
# Node 14.1: the chordal law depends only on the cumulatives

* `word_congr_jumps`: the flow-line word of step data depends on the marks only through the
  genuine jump set.
* `jumpSet_eq`: two words with the same heights have the same genuine jump set.
* `heights_eq_of_cum`: ordered words with the same cumulatives have the same heights.
* **`chordal_eq_of_cum`**: ordered words with the same cumulatives on both sides, at every
  `r ≥ 0`, have the same chordal law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The flow-line word as a function of the genuine jump set. -/
def wordOf (b : ℝ → ℝ) (J : Finset ℝ) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i : Fin ((J.filter (· < x)).card + 1) =>
    ((Fin.cons (0 : ℝ) fun j : Fin (J.filter (· < x)).card =>
        (J.filter (· < x)).orderEmbOfFin rfl (Fin.rev j) - x : Fin _ → ℝ) i,
     (Fin.cons
        (-(PiecewiseConstantBoundaryData.leftLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1)
        fun j : Fin (J.filter (· < x)).card =>
          let y := (J.filter (· < x)).orderEmbOfFin rfl (Fin.rev j)
          (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
            sleLambda k : Fin _ → ℝ) i),
   List.ofFn fun i : Fin ((J.filter (x < ·)).card + 1) =>
    ((Fin.cons (0 : ℝ) fun j : Fin (J.filter (x < ·)).card =>
        (J.filter (x < ·)).orderEmbOfFin rfl j - x : Fin _ → ℝ) i,
     (Fin.cons
        ((PiecewiseConstantBoundaryData.rightLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1)
        fun j : Fin (J.filter (x < ·)).card =>
          let y := (J.filter (x < ·)).orderEmbOfFin rfl j
          (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
            sleLambda k : Fin _ → ℝ) i)⟩

theorem word_eq_wordOf (b : ℝ → ℝ) (M : Finset ℝ) (k x θ : ℝ) :
    Steps.word ⟨b, M⟩ k x θ = wordOf b (PiecewiseConstantBoundaryData.jumpSet b M) k x θ := rfl

theorem word_congr_jumps {b : ℝ → ℝ} {M M' : Finset ℝ}
    (h : PiecewiseConstantBoundaryData.jumpSet b M = PiecewiseConstantBoundaryData.jumpSet b M')
    (k x θ : ℝ) : Steps.word ⟨b, M⟩ k x θ = Steps.word ⟨b, M'⟩ k x θ := by
  rw [word_eq_wordOf, word_eq_wordOf, h]

/-- Genuine jumps of the heights lie in the marks. -/
theorem mem_marksF_of_jump {k : ℝ} (hk : 0 < k) (w : Word) {y : ℝ}
    (hy : PiecewiseConstantBoundaryData.leftLim (w.heights k) y ≠
      PiecewiseConstantBoundaryData.rightLim (w.heights k) y) : y ∈ N7_1H.marksF w := by
  by_contra hm
  apply hy
  rcases lt_trichotomy y 0 with h | h | h
  · have hj := N7_1N.jump_neg hk w h
    have hS : N7_1N.S w.xL w.ρL y = 0 := by
      unfold N7_1N.S
      refine Finset.sum_eq_zero fun j hj => ?_
      exact absurd ((Finset.mem_filter.1 hj).2 ▸ N7_1N.mem_marksF_L w j) hm
    rw [hS, mul_zero, sub_eq_zero] at hj
    exact hj.symm
  · exact absurd (h ▸ Finset.mem_insert_self 0 _) hm
  · have hj := N7_1N.jump_pos hk w h
    have hS : N7_1N.S w.xR w.ρR y = 0 := by
      unfold N7_1N.S
      refine Finset.sum_eq_zero fun j hj => ?_
      exact absurd ((Finset.mem_filter.1 hj).2 ▸ N7_1N.mem_marksF_R w j) hm
    rw [hS, mul_zero, sub_eq_zero] at hj
    exact hj.symm

theorem jumpSet_eq {k : ℝ} (hk : 0 < k) {w v : Word} (he : w.heights k = v.heights k) :
    PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) =
      PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF v) := by
  ext y
  unfold PiecewiseConstantBoundaryData.jumpSet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    rw [he] at h
    exact mem_marksF_of_jump hk v h
  · rintro ⟨-, h⟩
    exact ⟨mem_marksF_of_jump hk w h, h⟩

theorem cum_list' (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

theorem left_nonpos {w : Word} (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.left) : m.1 ≤ 0 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
  exact hw.2.1 i

theorem right_nonneg {w : Word} (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.right) : 0 ≤ m.1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
  exact hw.2.2.2 i

/-- Just below `r > 0`, the left cumulative is the strict sum. -/
theorem eventually_cum_left {w : Word} (hw : w.ordered) {x : ℝ} (hx : x < 0) :
    ∀ᶠ r in 𝓝[<] (-x), w.cum .left r = (w.left.map fun m => if x < m.1 then m.2 else 0).sum := by
  have hfin : (w.left.toFinset : Set (ℝ × ℝ)).Finite := Finset.finite_toSet _
  have hall : ∀ᶠ r in 𝓝[<] (-x), ∀ m ∈ (w.left.toFinset : Set (ℝ × ℝ)),
      (|m.1| ≤ r ↔ x < m.1) := by
    refine (Filter.eventually_all_finite hfin).2 fun m hm => ?_
    have hm' : m ∈ w.left := List.mem_toFinset.1 hm
    have h0 := left_nonpos hw hm'
    rw [abs_of_nonpos h0]
    by_cases hxm : x < m.1
    · filter_upwards [Ioo_mem_nhdsLT (show -m.1 < -x by linarith)] with r hr
      exact ⟨fun _ => hxm, fun _ => hr.1.le⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : r < -x := hr
      exact ⟨fun h => absurd (by linarith : x < m.1) hxm, fun h => absurd h hxm⟩
  filter_upwards [hall] with r hr
  rw [cum_list']
  show (w.left.map _).sum = _
  congr 1
  refine List.map_congr_left fun m hm => ?_
  exact if_congr (hr m (List.mem_toFinset.2 hm)) rfl rfl

/-- **Ordered words with the same cumulatives have the same heights.** -/
theorem heights_eq_of_cum {k : ℝ} {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) : w.heights k = v.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  by_cases hx : x < 0
  · rw [if_pos hx, if_pos hx]
    obtain ⟨r, h1, h2, hr⟩ := ((eventually_cum_left hw hx).and ((eventually_cum_left hv hx).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < -x by linarith)))).exists
    rw [← h1, ← h2, hc .left r hr.1.le]
  · rw [if_neg hx, if_neg hx]
    have hx' : 0 ≤ x := not_lt.1 hx
    have e : ∀ u : Word, u.ordered →
        (u.right.map fun m => if m.1 ≤ x then m.2 else 0).sum = u.cum .right x := by
      intro u hu
      rw [cum_list']
      show _ = (u.right.map _).sum
      congr 1
      refine List.map_congr_left fun m hm => ?_
      exact if_congr (by rw [abs_of_nonneg (right_nonneg hu hm)]) rfl rfl
    rw [e w hw, e v hv, hc .right x hx']

/-- **The chordal law depends only on the cumulatives.** -/
theorem chordal_eq_of_cum {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) : chordal k w = chordal k v := by
  have he := heights_eq_of_cum (k := k) hw hv hc
  have hf : N7_1N.fw k w = N7_1N.fw k v := by
    show Steps.word ⟨w.heights k, N7_1H.marksF w⟩ k 0 0 =
      Steps.word ⟨v.heights k, N7_1H.marksF v⟩ k 0 0
    rw [word_congr_jumps (jumpSet_eq hk he), he]
  rw [← (N7_1N.norm_word hk hw).2.2, ← (N7_1N.norm_word hk hv).2.2, hf]

end IGBlueprint.Lib.N14_1
