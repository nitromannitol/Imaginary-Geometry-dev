import IGBlueprint.Lib.N29_2Opening
import IGBlueprint.Lib.BankTest

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- The fixed anchoring interval for a cap whose anchoring annulus has no marks. -/
def unmarkedAnchorInterval (R x : ℝ) : Set ℝ :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
    ∀ y ∈ Icc (x - d) (x + d), |y| ∈ Ioo (3 * R / 2) (2 * R)
  Ioo (x - δ) (x + δ)

theorem interval_eq_unmarkedAnchorInterval {o : Opening}
    (h : Disjoint {y : ℝ | |y| ∈ Ioo (3 * o.R / 2) (2 * o.R)} o.word.marks) :
    o.interval = unmarkedAnchorInterval o.R o.x := by
  have hp : (fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d),
        |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) =
      (fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d),
        |y| ∈ Ioo (3 * o.R / 2) (2 * o.R)) := by
    funext d
    apply propext
    constructor
    · rintro ⟨hd, hh⟩
      exact ⟨hd, fun y hy => (hh y hy).1⟩
    · rintro ⟨hd, hh⟩
      exact ⟨hd, fun y hy => ⟨hh y hy, fun hy' => Set.disjoint_left.1 h (hh y hy) hy'⟩⟩
  unfold Opening.interval unmarkedAnchorInterval
  rw [hp]

/-- The cap test can be chosen from a finite family independent of the word. The unique possible
nonzero mark lies outside at least one of two disjoint anchoring annuli. -/
theorem exists_opening_avoiding_annulus_mark {w v ρ : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal) :
    ∃ z ∈ ({Complex.I, -1 + Complex.I} : Set ℂ), ∃ R ∈ ({(1 : ℝ) / 16, 1 / 32} : Set ℝ),
      ∃ x ∈ ({-(7 * R / 4), 7 * R / 4} : Set ℝ),
        let o := PlaneTurn.before w v ρ z R x
        o.valid ∧ o.unforced ∧ o.interval = unmarkedAnchorInterval R x ∧
          |o.location (0 : Fin 1)| ∉ Ioo (3 * R / 2) (2 * R) := by
  obtain ⟨z, hz, x₀, -, hv, hu⟩ := exists_small_unforced_opening hw
  let o₀ := PlaneTurn.before w v ρ z (1 / 16) x₀
  let m := o₀.location (0 : Fin 1)
  have hzR : 8 * (1 / 16 : ℝ) < z.im := hv.2.2.1
  have hR : ∃ R ∈ ({(1 : ℝ) / 16, 1 / 32} : Set ℝ),
      0 < R ∧ 8 * R < z.im ∧ |m| ∉ Ioo (3 * R / 2) (2 * R) := by
    by_cases hm : |m| ∈ Ioo (3 * (1 / 16 : ℝ) / 2) (2 * (1 / 16))
    · refine ⟨1 / 32, by simp, by norm_num, by linarith, fun hm' => ?_⟩
      linarith [hm.1, hm'.2]
    · exact ⟨1 / 16, by simp, by norm_num, hzR, hm⟩
  obtain ⟨R, hRmem, hRpos, hRz, hm⟩ := hR
  let x := if x₀ < 0 then -(7 * R / 4) else 7 * R / 4
  let o := PlaneTurn.before w v ρ z R x
  have hxM : x ∈ ({-(7 * R / 4), 7 * R / 4} : Set ℝ) := by
    by_cases hx : x₀ < 0 <;> simp [x, hx]
  have hx : |x| ∈ Ioo (3 * R / 2) (2 * R) := by
    have h : 0 ≤ 7 * R / 4 := by positivity
    have hA : |x| = 7 * R / 4 := by by_cases hx₀ : x₀ < 0 <;> simp [x, hx₀, abs_of_nonneg h]
    rw [hA]
    exact ⟨by linarith, by linarith⟩
  have hmarks : Disjoint {y : ℝ | |y| ∈ Ioo (3 * R / 2) (2 * R)} o.word.marks := by
    refine Set.disjoint_left.2 fun y hy hym => ?_
    change |y| ∈ Ioo (3 * R / 2) (2 * R) at hy
    have hy' : y ∈ ({0, m} : Set ℝ) := marks_subset_single w v ρ z R x hym
    rcases mem_insert_iff.1 hy' with rfl | he
    · rw [abs_zero] at hy
      linarith [hy.1]
    · rw [mem_singleton_iff.1 he] at hy
      exact hm hy
  refine ⟨z, hz, R, hRmem, x, hxM, ⟨hw, hRpos, hRz, hv.2.2.2.1, hx, ?_⟩, ?_,
    interval_eq_unmarkedAnchorInterval hmarks, hm⟩
  · exact fun hxm => Set.disjoint_left.1 hmarks hx hxm
  · intro i
    have hi := hu i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hx₀ : x₀ < 0 := hi.1 h
      change (if x₀ < 0 then -(7 * R / 4) else 7 * R / 4) < 0
      rw [if_pos hx₀]
      linarith
    · have hx₀ : 0 < x₀ := hi.2 h
      change 0 < (if x₀ < 0 then -(7 * R / 4) else 7 * R / 4)
      rw [if_neg hx₀.not_gt]
      linarith

theorem exists_opening_with_fixed_interval {w v ρ : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal) :
    ∃ z ∈ ({Complex.I, -1 + Complex.I} : Set ℂ), ∃ R ∈ ({(1 : ℝ) / 16, 1 / 32} : Set ℝ),
      ∃ x ∈ ({-(7 * R / 4), 7 * R / 4} : Set ℝ),
        let o := PlaneTurn.before w v ρ z R x
        o.valid ∧ o.unforced ∧ o.interval = unmarkedAnchorInterval R x := by
  obtain ⟨z, hz, R, hR, x, hx, hv, hu, he, -⟩ := exists_opening_avoiding_annulus_mark hw
  exact ⟨z, hz, R, hR, x, hx, hv, hu, he⟩

/-- The unforced anchor reads the bare chordal height on its side. -/
theorem heights_at_unforced {o : Opening} (ho : o.unforced) (q : ℝ) :
    o.word.heights q o.x = if o.x < 0 then -lam q else lam q := by
  by_cases hx : o.x < 0
  · have hnil : o.word.left = [] := by
      unfold Opening.word
      have hp : ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter fun i =>
          decide (o.pivot < o.a.gap i)) = [] := by
        refine List.filter_eq_nil_iff.2 fun i _ h => ?_
        exact (not_lt_of_gt hx) ((ho i).2 (of_decide_eq_true h))
      simp [hp]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos hx, if_pos hx]
    have : IsEmpty (Fin o.word.left.length) := by rw [hnil]; change IsEmpty (Fin 0); infer_instance
    simp [lam, InteractingSLE.sleLambda]
  · have hx' : ¬o.x < 0 := hx
    have hnil : o.word.right = [] := by
      unfold Opening.word
      have hp : ((List.ofFn (fun i : o.a.Idx => i)).filter fun i =>
          decide (o.a.gap i < o.pivot)) = [] := by
        refine List.filter_eq_nil_iff.2 fun i _ h => ?_
        exact hx' ((ho i).1 (of_decide_eq_true h))
      simp [hp]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_neg hx, if_neg hx]
    have : IsEmpty (Fin o.word.right.length) := by rw [hnil]; change IsEmpty (Fin 0); infer_instance
    simp [lam, InteractingSLE.sleLambda]

end IGBlueprint.Lib.N29_2
