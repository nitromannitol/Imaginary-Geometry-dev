import IGBlueprint.Lib.N62_6FinRch
import IGBlueprint.Lib.N47_2FinWalFix

/-!
# Node 62.6: the words of the lines from the points of a record

`two_word_pos`: the word of the two-step data at a point on the right. `meas_word`: it is measurable in the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {k φ : ℝ}

theorem ofFn_one {S : Finset ℝ} {a : ℝ} (h : S = {a}) (f : ℝ → ℝ × ℝ) : List.ofFn (fun i : Fin S.card => f (S.orderEmbOfFin rfl (Fin.rev i))) = [f a] := by
  subst h
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  have h3 := Finset.orderEmbOfFin_mem ({a} : Finset ℝ) rfl (Fin.rev ⟨n, by simpa using h1⟩)
  have hn : n = 0 := by simpa using h2
  subst hn
  rw [List.getElem_ofFn]
  exact congrArg f (Finset.mem_singleton.1 h3)

theorem ofFn_none {S : Finset ℝ} (h : S = ∅) (f : Fin S.card → ℝ × ℝ) : List.ofFn f = [] := by
  subst h; rfl

/-- **The word at a point on the right.** -/
theorem two_word_pos (l r : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : (two l r).word k ξ φ =
    ⟨(0, -(r + φ * chi k) / lam k - 1) :: (if l = r then [] else [(-ξ, (r - l) / lam k)]), [(0, (r + φ * chi k) / lam k - 1)]⟩ := by
  have hL : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.leftLim (two l r).value y = if y ≤ 0 then l else r := two_limL l r
  have hR : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.rightLim (two l r).value y = if y < 0 then l else r := two_limR l r
  have hJ : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (two l r).value (two l r).changes = if l = r then ∅ else {0} := by
    ext y
    unfold InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
    rw [Finset.mem_filter, hL, hR]
    show y ∈ ({0} : Finset ℝ) ∧ _ ↔ _
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, h1⟩
      rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)] at h1
      rw [ite_eq_right h1]; exact Finset.mem_singleton_self _
    · intro h1
      split_ifs at h1 with h2
      · simp at h1
      · obtain rfl := Finset.mem_singleton.1 h1
        exact ⟨rfl, by rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]; exact h2⟩
  unfold Steps.word
  congr 1
  · unfold InteractingSLE.flowLineXL InteractingSLE.flowLineRhoL
    refine (List.ofFn_succ (n := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (two l r).value (two l r).changes).filter (· < ξ)).card)).trans ?_
    refine congrArg₂ _ ?_ ?_
    · show ((0:ℝ), -(InteractingSLE.PiecewiseConstantBoundaryData.leftLim (two l r).value ξ + φ * chi k) / lam k - 1) = _
      rw [hL, ite_eq_right (not_le.2 hξ)]
    · by_cases h1 : l = r
      · rw [ite_eq_left h1]
        refine ofFn_none ?_ _
        rw [hJ, ite_eq_left h1]; rfl
      · rw [ite_eq_right h1]
        have h2 : (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (two l r).value (two l r).changes).filter (· < ξ) = {0} := by
          rw [hJ, ite_eq_right h1]
          exact Finset.filter_eq_self.2 fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hξ
        refine (ofFn_one h2 fun y => (y - ξ, (InteractingSLE.PiecewiseConstantBoundaryData.rightLim (two l r).value y -
          InteractingSLE.PiecewiseConstantBoundaryData.leftLim (two l r).value y) / lam k)).trans ?_
        rw [hL, hR, ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, zero_sub]
  · unfold InteractingSLE.flowLineXR InteractingSLE.flowLineRhoR
    refine (List.ofFn_succ (n := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (two l r).value (two l r).changes).filter (ξ < ·)).card)).trans ?_
    refine congrArg₂ _ ?_ (ofFn_none ?_ _)
    · show ((0:ℝ), (InteractingSLE.PiecewiseConstantBoundaryData.rightLim (two l r).value ξ + φ * chi k) / lam k - 1) = _
      rw [hR, ite_eq_right (not_lt.2 hξ.le)]
    · rw [hJ]
      refine Finset.filter_eq_empty_iff.2 fun y hy => ?_
      split_ifs at hy with h1
      · simp at hy
      · rw [Finset.mem_singleton.1 hy]; exact not_lt.2 hξ.le

/-- **The word is measurable in the point.** -/
theorem meas_word (l r : ℝ) {X : Type} [MeasurableSpace X] {ξ : X → ℝ} (hξ : Measurable ξ) (h0 : ∀ x, 0 < ξ x) : Measurable fun x => (two l r).word k (ξ x) φ := by
  simp only [two_word_pos l r (h0 _)]
  refine measurable_comap_iff.2 (Measurable.prodMk (N42_1Fin.measurable_cons measurable_const ?_) measurable_const)
  split_ifs with h
  · exact measurable_const
  · exact N42_1Fin.measurable_cons (hξ.neg.prodMk measurable_const) measurable_const

end IGBlueprint.Lib.N62_6Fin
