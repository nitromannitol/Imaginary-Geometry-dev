import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe

/-!
# Node 2.9, the words, the box and the comparison of 6.1

The passive word `wP = (1, 0)` and the word `wT ε = (1, -3), (1 + ε, 3)` agree outside the
half-ball of radius `r` about `1`, their marks there are within `(ε / r) r` of the centre, and
both are ready. So the box `B̄(1, r)` is a comparison for them with `δ = ε / r ≤ 1/4`, and by 6.1
their chordal laws stopped at the box are equivalent, so positive events pass from one to the other.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N2_9

open IGBlueprint

/-- The passive word. -/
def wP : Word := ⟨[], [(1, 0)]⟩

/-- The word of 2.9. -/
def wT (ε : ℝ) : Word := ⟨[], [(1, -3), (1 + ε, 3)]⟩

/-- The single box `B̄(1, r)`. -/
def box (r : ℝ) : Boxes := ⟨1, fun _ => 1, fun _ => r⟩

theorem not_threshold {w : Word} (hl : w.left = []) (hr : ∀ i, w.xR i ≠ 0) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := by
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := i.2
    simp [hl] at this
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact absurd (Finset.mem_filter.1 hi).2 (hr i)
  rintro (h | h)
  · rw [h1] at h
    norm_num at h
  · rw [h2] at h
    norm_num at h

theorem ready_wP : wP.ready := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, not_threshold rfl fun i => ?_⟩
  · have := i.2; simp [wP] at this
  · have := i.2; simp [wP] at this
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, wP]
  · fin_cases i; simp [Word.xR, wP]

theorem ready_wT {ε : ℝ} (he : 0 < ε) : (wT ε).ready := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩,
    not_threshold rfl fun i => ?_⟩
  · have := i.2; simp [wT] at this
  · have := i.2; simp [wT] at this
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xR, wT] <;> linarith
  · fin_cases i <;> simp [Word.xR, wT] <;> linarith
  · fin_cases i <;> simp [Word.xR, wT] <;> linarith

theorem cum_wP (s : Side) (x : ℝ) : wP.cum s x = 0 := by
  cases s <;> simp [Word.cum, Word.atSide, Side.select, wP] <;>
    exact Finset.sum_eq_zero fun i _ => i.elim0

theorem cum_wT_left (ε x : ℝ) : (wT ε).cum .left x = 0 := by
  simp [Word.cum, Word.atSide, Side.select, wT]
  exact Finset.sum_eq_zero fun i _ => i.elim0

theorem cum_wT_right (ε x : ℝ) : (wT ε).cum .right x =
    (if |(1 : ℝ)| ≤ x then -3 else 0) + (if |1 + ε| ≤ x then 3 else 0) := by
  simp [Word.cum, Word.atSide, Side.select, wT]
  refine (Fin.sum_univ_two _).trans ?_
  simp

theorem cum_wT_right_eq_zero {ε x : ℝ} (he : 0 < ε) (hx : x < 1 ∨ 1 + ε ≤ x) :
    (wT ε).cum .right x = 0 := by
  rw [cum_wT_right, abs_one, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
  rcases hx with hx | hx
  · rw [if_neg (by linarith), if_neg (by linarith)]
    norm_num
  · rw [if_pos (by linarith), if_pos hx]
    norm_num

theorem realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half := by
  have h : (x : ℂ) ∈ closure H := by
    rw [Metric.mem_closure_iff]
    intro e he
    refine ⟨x + ((e / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (x + ((e / 2 : ℝ) : ℂ) * Complex.I).im
      simp
      linarith
    · rw [dist_eq_norm, show (x : ℂ) - (x + ((e / 2 : ℝ) : ℂ) * Complex.I) =
          -(((e / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

/-- **The comparison of 6.1** for the box `B̄(1, r)` and `δ = ε / r`. -/
theorem comparison_box {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 (r / 4)) :
    (box r).comparison wP (wT ε) (ε / r) := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨he0, he1⟩ := hε
  refine ⟨⟨fun i => ⟨hr0, by simpa [box] using hr1⟩, fun i j hij => absurd (Fin.ext (by
      have h1 := i.2
      have h2 := j.2
      simp only [box] at h1 h2
      omega)) hij⟩,
    div_nonneg he0.le hr0.le, by rw [div_le_iff₀ hr0]; linarith, ready_wP, ready_wT he0,
    ?_, ?_, ?_, ?_⟩
  · intro x hx i h
    simp only [box] at h ⊢
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union,
      mem_range] at hx
    rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · norm_num at h
      linarith
    · have := j.2
      simp [wP] at this
    · fin_cases j
      simp [Word.xR, wP]
      positivity
  · intro x hx i h
    simp only [box] at h ⊢
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union,
      mem_range] at hx
    rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · norm_num at h
      linarith
    · have := j.2
      simp [wT] at this
    · fin_cases j
      · simp [Word.xR, wT]
        positivity
      · simp [Word.xR, wT, abs_of_pos he0, div_mul_cancel₀ _ hr0.ne']
  · intro s
    cases s
    · rw [cum_wP, cum_wT_left]
    · rw [cum_wP, cum_wT_right_eq_zero he0 (Or.inl (by norm_num))]
  · intro s x hx hxU
    cases s
    · rw [cum_wP, cum_wT_left]
    · have hx0 : 0 < x := by
        have : 0 < Side.right.sign * x := hx
        simpa [Side.sign] using this
      have hfar : r < |x - 1| := by
        by_contra hle
        refine hxU ⟨realPt_mem_closure_half x, OnePoint.coe_ne_infty _, ⟨0, by simp [box]⟩, ?_⟩
        show ‖((x : ℂ)) - ((1 : ℝ) : ℂ)‖ ≤ r
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact not_lt.1 hle
      rw [cum_wP, abs_of_pos hx0, cum_wT_right_eq_zero he0]
      rcases lt_abs.1 hfar with h | h
      · right; linarith
      · left; linarith

/-- Positive events pass between equivalent laws. -/
theorem positive_of_equivalent {X : Type} [MeasurableSpace X] {μ ν : Measure X} {A : Set X}
    (h : Equivalent μ ν) (hA : Positive μ A) : Positive ν A := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  exact ⟨B, hB, hBA, pos_iff_ne_zero.2 fun h0 => hpos.ne' (h.1 h0)⟩

/-- **6.1 for 2.9**: the stopped chordal laws of the passive word and of the word of 2.9 are
equivalent, so positive stopped events pass from the passive word to the word of 2.9. -/
theorem stopped_positive {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 (r / 4))
    {A : Set Curve} (hA : Positive ((box r).stopped 6 wP) A) :
    Positive ((box r).stopped 6 (wT ε)) A := by
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  exact positive_of_equivalent
    ((IGBlueprint.Lib.N6_1.n6_1_of_distortion 6 (by norm_num) hK).1 _ _ _ _
      (comparison_box hr hε)) hA

end IGBlueprint.Lib.N2_9
