import IGBlueprint.Lib.N5_3FinCore
import IGBlueprint.Lib.N19_4Add

/-! The pair law of the two curves at `κ = 4`, from the theorem on two level lines. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {k e b : ℝ} {w₁ w₂ w : Word}

/-- Wang–Wu's Proposition 2.4.5 in its exact form
(`IGBlueprint.External.WangWuLevel.two_level_lines`). -/
def LevelStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a b u₁ u₂ : ℝ) (_ : u₁ < u₂) (_ : -lam 4 - b < u₁) (_ : u₂ < lam 4 + a)
    (h : Ω → HField) (X₁ X₂ : Ω → Curve)
    (_ : PathOf 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₁) X₁)
    (_ : PathOf 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₂) X₂),
    Conditional P X₂ X₁ (HolderLaw 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1))
      .right ((u₂ - u₁) / lam 4 - 2)) ∧
    Conditional P X₁ X₂ (HolderLaw 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1))
      .left ((u₂ - u₁) / lam 4 - 2))

theorem cum_adjacent (l r : ℝ) (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    (Word.adjacent l r).cum s t = s.select l r := by
  rw [cum_list]
  cases s <;> simp [Word.adjacent, Word.atSide, Side.select, ht]

theorem ray_cases {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, by show 0 < -1 * x; linarith⟩
  · exact ⟨.right, by show 0 < 1 * x; linarith⟩

theorem off_adjacent {l r l' r' : ℝ} (hl : lam k * (l' - l) = -e) (hr : lam k * (r' - r) = e) :
    Off k e (Word.adjacent l r) (Word.adjacent l' r') := by
  intro x hx
  have h1 : x ∉ (Word.adjacent l r).marks := fun a => hx (Or.inl a)
  have h2 : x ∉ (Word.adjacent l' r').marks := fun a => hx (Or.inr a)
  obtain ⟨s, hs⟩ := ray_cases fun h : x = 0 => h1 (h ▸ mem_insert _ _)
  rw [heights_ray (N19_4Add.ordered_adjacent_word _ _) k hs h1,
    heights_ray (N19_4Add.ordered_adjacent_word _ _) k hs h2,
    cum_adjacent _ _ _ (abs_nonneg _), cum_adjacent _ _ _ (abs_nonneg _)]
  cases s
  · show -1 * lam k * (1 + l') = -1 * lam k * (1 + l) + e
    linarith
  · show 1 * lam k * (1 + r') = 1 * lam k * (1 + r) + e
    linarith

/-- The rectangle formula with respect to the law of the conditioning variable. -/
theorem given_rectangle {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, K x B ∂P.map F = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
  obtain ⟨hF, -, hK, -, h5⟩ := h
  rw [h5 A B hA hB, Measure.restrict_map_of_aemeasurable hF hA, lintegral_map' ?_ hF.restrict]
  have h1 : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hK
  rw [← Measure.restrict_map_of_aemeasurable hF hA]
  exact h1.restrict

/-- **The joint law at `κ = 4`.** -/
theorem exists_pair_four (H : LevelStatement) {d : ℝ} (hd : 0 < d) {wL wR : Word} (hL : wL.legal)
    (hR : wR.legal) (hw : DiffBy 4 d wL wR) (rL : Raywise wL) (rR : Raywise wR) :
    ∃ J, PairLaw 4 wL wR .right (d / lam 4 - 2) J := by
  have h4 : (0:ℝ) < 4 := by norm_num
  have hl : 0 < lam 4 := N5_3.lam_pos h4
  obtain ⟨c1, c2⟩ := N5_3.cum_of_diffBy h4 hL.1 hR.1 hw le_rfl
  set l := wL.cum .left 0 with hldef
  set r := wL.cum .right 0 with hrdef
  have l1 := hL.2 .left 0 le_rfl
  have l2 := hR.2 .right 0 le_rfl
  rw [c1] at l2
  rw [← hldef] at l1
  have q1 : (lam 4 * (1 + l) - 0) / lam 4 - 1 = l := by field_simp; ring
  have q2 : (lam 4 * (1 + r) + 0) / lam 4 - 1 = r := by field_simp; ring
  have q3 : (lam 4 * (1 + l) - -d) / lam 4 - 1 = l + d / lam 4 := by field_simp; ring
  have q4 : (lam 4 * (1 + r) + -d) / lam 4 - 1 = r - d / lam 4 := by field_simp; ring
  have q5 : (0 - -d) / lam 4 - 2 = d / lam 4 - 2 := by ring
  have o1 := N19_4Add.ordered_adjacent_word l r
  have o2 := N19_4Add.ordered_adjacent_word (l + d / lam 4) (r - d / lam 4)
  have cL : ∀ s t, 0 ≤ t → (Word.adjacent l r).cum s t = wL.cum s t := fun s t ht => by
    rw [cum_adjacent _ _ _ ht, rL s t ht]
    cases s <;> rfl
  have cR : ∀ s t, 0 ≤ t → (Word.adjacent (l + d / lam 4) (r - d / lam 4)).cum s t = wR.cum s t :=
    fun s t ht => by
      rw [cum_adjacent _ _ _ ht, rR s t ht]
      cases s
      exacts [c2.symm, c1.symm]
  have hoff : Off 4 (-d) (Word.adjacent l r) (Word.adjacent (l + d / lam 4) (r - d / lam 4)) :=
    off_adjacent (by field_simp; ring) (by field_simp; ring)
  have hPp : IsProbabilityMeasure (paired 4 (Word.adjacent l r)) := by
    have := N2_3KK.isProbabilityMeasure_coupled h4 o1
    exact (Measure.isProbabilityMeasure_map_iff (N4_5K.aem_pair h4 o1)).2 this
  have hP : IsProbabilityMeasure ((Word.adjacent l r).field 4) := by
    rw [← N37_3.paired_snd h4 o1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hPp
  let X₂ : HField → Curve := fun u => graphPath 4 (Word.adjacent l r) (shift u 0)
  let X₁ : HField → Curve := fun u =>
    graphPath 4 (Word.adjacent (l + d / lam 4) (r - d / lam 4)) (shift u (-d))
  have e0 : (fun u : HField => shift u 0) = id := funext fun u => N25_2Pin.shift_zero u
  have p2 : PathOf 4 (Word.adjacent l r) ((Word.adjacent l r).field 4) (fun u => shift u 0) X₂ :=
    path_of_graph h4 o1 ⟨(measurable_shift 0).aemeasurable, by rw [e0, Measure.map_id]⟩
  have p1 : PathOf 4 (Word.adjacent (l + d / lam 4) (r - d / lam 4)) ((Word.adjacent l r).field 4)
      (fun u => shift u (-d)) X₁ :=
    path_of_graph h4 o2 ⟨(measurable_shift (-d)).aemeasurable, field_shift hoff⟩
  have hWW := H ((Word.adjacent l r).field 4) (lam 4 * (1 + l)) (lam 4 * (1 + r)) (-d) 0
    (by linarith) (by
      have := mul_lt_mul_of_pos_left l2 hl
      have e1 : lam 4 * (r - d / lam 4) = lam 4 * r - d := by field_simp
      rw [e1] at this
      linarith) (by nlinarith) id X₁ X₂ (by rw [q3, q4]; exact p1) (by rw [q1, q2]; exact p2)
  rw [q1, q2, q3, q4, q5] at hWW
  obtain ⟨⟨K₁, g1, a1⟩, ⟨K₂, g2, a2⟩⟩ := hWW
  have m2 : ((Word.adjacent l r).field 4).map X₂ = chordal 4 wL := by
    rw [← N14_1.chordal_eq_of_cum h4 o1 hL.1 cL, ← N15_6.paired_fst h4 o1, ← p2.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p2.1]
    rfl
  have m1 : ((Word.adjacent l r).field 4).map X₁ = chordal 4 wR := by
    rw [← N14_1.chordal_eq_of_cum h4 o2 hR.1 cR, ← N15_6.paired_fst h4 o2, ← p1.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p1.1]
    rfl
  have hrect : ∀ A B : Set Curve, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, K₁ x B ∂((Word.adjacent l r).field 4).map X₂ =
        ∫⁻ y in B, K₂ y A ∂((Word.adjacent l r).field 4).map X₁ := fun A B hA hB => by
    rw [given_rectangle g1 hA hB, given_rectangle g2 hB hA]
    congr 1
    ext u
    exact and_comm
  have b1 : IsProbabilityMeasure (((Word.adjacent l r).field 4).map X₂) := by
    rw [m2]; exact StageLaw.isProbabilityMeasure_chordal h4 hL.1
  have b2 : IsProbabilityMeasure (((Word.adjacent l r).field 4).map X₁) := by
    rw [m1]; exact StageLaw.isProbabilityMeasure_chordal h4 hR.1
  obtain ⟨J, κ, η, hκ, hη, j1, j2, j3, j4⟩ := exists_joint g1.2.2.2.1 g2.2.2.2.1 hrect
  rw [m2] at a1 j1 j3
  rw [m1] at a2 j2 j4
  refine ⟨J, ⟨κ, hκ, j1, ?_⟩, ⟨η, hη, j2, ?_⟩⟩
  · filter_upwards [a1, j3] with x x1 x2
    rw [x2]
    exact (holder_congr cR).1 x1
  · filter_upwards [a2, j4] with x x1 x2
    rw [x2]
    exact (holder_congr cL).1 x1

end IGBlueprint.Lib.N5_3Fin
