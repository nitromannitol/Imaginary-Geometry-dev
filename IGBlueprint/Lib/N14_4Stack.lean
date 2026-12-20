import IGBlueprint.Lib.N14_1Pair

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- Every member of the common-field stack is the path of its own word with the prescribed
shift of the original field. -/
theorem pathOf_stack {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {n : ℕ} (i : Fin n) :
    let P := (w.more 0 (2 * (n - 1 : ℕ))).field k
    PathOf k (w.stack i) P (fun h => shift h (-2 * i.val * lam k))
      (fun h => stackGraph k w h i) := by
  intro P
  have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hword : w.stack i = w.more (0 + 2 * i.val) (2 * (n - 1 : ℕ) - 2 * i.val) := by
    simp [Word.stack, Nat.cast_sub hi, mul_sub]
  have hfield := N14_1.field_more_transfer k w 0 (2 * (n - 1 : ℕ)) (2 * i.val)
  unfold stackGraph
  refine N14_1.pathOf_graphPath hk (N14_1.ordered_more' hw _ _)
    ⟨(N14_1.measurable_shift_c _).aemeasurable, ?_⟩
  change P.map (fun h => shift h (-2 * i.val * lam k)) = (w.stack i).field k
  rw [hword, hfield]
  simp [P, neg_mul]

/-- The law of each site of the mapped stack is its chordal law in the input chart. -/
theorem hasLawOn_stack_site {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {n : ℕ} (i : Fin n) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    let P := (w.more 0 (2 * (n - 1 : ℕ))).field k
    HasLawOn P (fun h => (stackGraph k w h i).map f) (chordIn f k (w.stack i)) := by
  intro P
  have hpath := pathOf_stack hk hw i
  have hword : (w.stack i).ordered := N14_1.ordered_more' hw _ _
  let A := fun h : HField => (stackGraph k w h i, shift h (-2 * i.val * lam k))
  have hA : HasLawOn P A (paired k (w.stack i)) := hpath
  have hm : AEMeasurable (fun h => stackGraph k w h i) P :=
    measurable_fst.comp_aemeasurable hA.1
  have hl : P.map (fun h => stackGraph k w h i) = chordal k (w.stack i) := by
    change P.map (Prod.fst ∘ A) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hA.1, hA.2,
      N15_6.paired_fst hk hword]
  have hmap : AEMeasurable (fun c : Curve => c.map f) (P.map (fun h => stackGraph k w h i)) := by
    rw [hl]
    exact N14_1.aemeasurable_map_chordal hk hword hf
  refine ⟨hmap.comp_aemeasurable hm, ?_⟩
  change P.map ((fun c : Curve => c.map f) ∘ (fun h => stackGraph k w h i)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmap hm, hl]
  rfl

/-- All sites jointly define a sample in the strip chart. -/
theorem aemeasurable_stack_in {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (n : ℕ) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    AEMeasurable (fun (h : HField) (i : Fin n) => (stackGraph k w h i).map f)
      ((w.more 0 (2 * (n - 1 : ℕ))).field k) :=
  AEMeasurable.of_eval fun i => (hasLawOn_stack_site hk hw i hf).1

end IGBlueprint.Lib.N14_4
