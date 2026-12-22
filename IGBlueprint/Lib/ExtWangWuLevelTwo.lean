import IGBlueprint.Lib.ExtWangWuLevelDis
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Boundary

/-! # Two level lines (Wang–Wu, Proposition 4.24)

For two heights `u₁ < u₂` of one field, the conditional law of each level line given the other is
the holder law of its side with the constant weight of the gap. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open InteractingSLE.WangWu (wwLambda wwLambda_pos)

theorem lam_four : lam 4 = wwLambda := by
  show Real.pi / √4 = Real.pi / 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem twoSeed_field (l r : ℝ) :
    TwoSeed ((Word.adjacent l r).field 4) (fun g : HField => g) l r := by
  have h := N7_1F.gff_word 4 (Word.adjacent l r)
  have e1 : (InteractingSLE.LP.twoSeedXL : Fin 1 → ℝ) = ((Word.adjacent l r).xL : Fin 1 → ℝ) :=
    (N6_3.xL_adjacent l r).symm
  have e2 : (InteractingSLE.LP.twoSeedXR : Fin 1 → ℝ) = ((Word.adjacent l r).xR : Fin 1 → ℝ) :=
    (N6_3.xR_adjacent l r).symm
  have e3 : (fun _ : Fin 1 => l) = ((Word.adjacent l r).ρL : Fin 1 → ℝ) :=
    (N6_3.ρL_adjacent l r).symm
  have e4 : (fun _ : Fin 1 => r) = ((Word.adjacent l r).ρR : Fin 1 → ℝ) :=
    (N6_3.ρR_adjacent l r).symm
  unfold TwoSeed
  rw [e1, e2, e3, e4]
  exact h

/-- The right pockets of the left line. -/
theorem pocketLaw_right {l l' r r' g δ : ℝ} (hw : (Word.adjacent l r).legal)
    (h1 : δ = lam 4 * (r' - r)) (h2 : δ = -(lam 4 * (2 + g))) :
    PocketLaw (Word.adjacent l r) (Word.adjacent l' r') (Word.adjacent g r') .right g δ := by
  intro c μ hμ hP p hp hs
  have hel : p.eligible (Word.adjacent l r) c := ⟨hp, Or.inr (Or.inl hw)⟩
  have hG := hP.1 p hel
  have hG' := N14_1.gff_boundary_shift hG δ
  refine ⟨hel, ⟨N3_2.ordered_adj _ _, fun x hx => ?_, fun x hx => ?_⟩, hG.1, ?_⟩
  · rw [hs]; exact N3_2.cum_adjacent_side _ _ _ hx
  · show (Word.adjacent g r').cum p.side |x| = (Word.adjacent l' r').cum p.side |p.atReal x|
    rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg _), N3_2.cum_adjacent_side _ _ _ (abs_nonneg _),
      hs]
    rfl
  · refine N14_1.map_eq_word_field_of_boundary hG' 4 _ ?_ fun x hx => ?_
    · rw [N6_3Nest.adj_marks]
      exact singleton_subset_iff.2 (mem_insert _ _)
    · have h0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
      show _ = p.pocketHeights _ 4 x + δ
      rw [N6_3Nest.adj_heights]
      unfold Pocket.pocketHeights
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hn : ¬ x ∈ p.side.ray := by
          rw [hs]; show ¬ 0 < 1 * x; linarith
        rw [if_pos hlt, if_neg hn, hs, h2]
        show -lam 4 * (1 + g) = 1 * lam 4 + _
        ring
      · have hy : x ∈ p.side.ray := by rw [hs]; show 0 < 1 * x; linarith
        have ha := N14_1.pocket_atReal_mem_ray hp hy
        rw [hs] at ha
        have ha' : ¬ p.atReal x < 0 := by
          have : 0 < 1 * p.atReal x := ha
          linarith
        rw [if_neg (not_lt.2 hgt.le), if_pos hy, N6_3Nest.adj_heights, if_neg ha', h1]
        show lam 4 * (1 + r') = lam 4 * (1 + r) + _
        ring

/-- The left pockets of the right line. -/
theorem pocketLaw_left {l l' r r' g δ : ℝ} (hw : (Word.adjacent l r).legal)
    (h1 : δ = lam 4 * (l - l')) (h2 : δ = lam 4 * (2 + g)) :
    PocketLaw (Word.adjacent l r) (Word.adjacent l' r') (Word.adjacent l' g) .left g δ := by
  intro c μ hμ hP p hp hs
  have hel : p.eligible (Word.adjacent l r) c := ⟨hp, Or.inr (Or.inl hw)⟩
  have hG := hP.1 p hel
  have hG' := N14_1.gff_boundary_shift hG δ
  refine ⟨hel, ⟨N3_2.ordered_adj _ _, fun x hx => ?_, fun x hx => ?_⟩, hG.1, ?_⟩
  · rw [hs]; exact N3_2.cum_adjacent_side _ _ _ hx
  · show (Word.adjacent l' g).cum p.side |x| = (Word.adjacent l' r').cum p.side |p.atReal x|
    rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg _), N3_2.cum_adjacent_side _ _ _ (abs_nonneg _),
      hs]
    rfl
  · refine N14_1.map_eq_word_field_of_boundary hG' 4 _ ?_ fun x hx => ?_
    · rw [N6_3Nest.adj_marks]
      exact singleton_subset_iff.2 (mem_insert _ _)
    · have h0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
      show _ = p.pocketHeights _ 4 x + δ
      rw [N6_3Nest.adj_heights]
      unfold Pocket.pocketHeights
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hy : x ∈ p.side.ray := by rw [hs]; show 0 < -1 * x; linarith
        have ha := N14_1.pocket_atReal_mem_ray hp hy
        rw [hs] at ha
        have ha' : p.atReal x < 0 := by
          have : 0 < -1 * p.atReal x := ha
          linarith
        rw [if_pos hlt, if_pos hy, N6_3Nest.adj_heights, if_pos ha', h1]
        show -lam 4 * (1 + l') = -lam 4 * (1 + l) + _
        ring
      · have hn : ¬ x ∈ p.side.ray := by rw [hs]; show ¬ 0 < -1 * x; linarith
        rw [if_neg (not_lt.2 hgt.le), if_neg hn, hs, h2]
        show lam 4 * (1 + g) = -1 * lam 4 + _
        ring

/-- A conditional statement only depends on the joint law. -/
theorem conditional_of_law {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {P' : Measure Ω'} {F : Ω → X}
    {G : Ω → Y} {F' : Ω' → X} {G' : Ω' → Y} {R : X → Measure Y → Prop}
    (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (h : P.map (fun ω => (F ω, G ω)) = P'.map (fun ω => (F' ω, G' ω)))
    (hC : Conditional P' F' G' R) : Conditional P F G R := by
  obtain ⟨K, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := hC
  have hfst : P.map F = P'.map F' := by
    have e1 : P.map F = (P.map (fun ω => (F ω, G ω))).map Prod.fst :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG)).symm
    have e2 : P'.map F' = (P'.map (fun ω => (F' ω, G' ω))).map Prod.fst :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h1.prodMk h2)).symm
    rw [e1, e2, h]
  refine ⟨K, ⟨hF, hG, hfst ▸ h3, hfst ▸ h4, fun A B hA hB => ?_⟩, hfst ▸ h6⟩
  have e1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = P' {ω | F' ω ∈ A ∧ G' ω ∈ B} := by
    have a1 := Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)
    have a2 := Measure.map_apply_of_aemeasurable (h1.prodMk h2) (hA.prod hB)
    rw [h] at a1
    exact a1.symm.trans a2
  have e2 : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {F₀ : Ω₀ → X},
      AEMeasurable F₀ P₀ → AEMeasurable K (P₀.map F₀) →
      ∫⁻ ω in F₀ ⁻¹' A, K (F₀ ω) B ∂P₀ = ∫⁻ x in A, K x B ∂P₀.map F₀ := by
    intro Ω₀ _ P₀ F₀ hF₀ hK
    have hKB : AEMeasurable (fun x => K x B) (P₀.map F₀) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK
    rw [← lintegral_indicator hA, lintegral_map' (hKB.indicator hA) hF₀,
      ← lintegral_indicator₀ (hF₀.nullMeasurableSet_preimage hA)]
    rfl
  rw [e1, h5 A B hA hB, e2 h1 h3, e2 hF (hfst ▸ h3), hfst]

theorem shift_shift (g : HField) (x y : ℝ) : shift (shift g x) y = shift g (x + y) := by
  ext φ
  have h1 : shift (shift g x) y φ = shift g x φ + y * mass φ := N25_2Pin.shift_apply _ y φ
  have h2 : shift g x φ = g φ + x * mass φ := N25_2Pin.shift_apply _ x φ
  have h3 : shift g (x + y) φ = g φ + (x + y) * mass φ := N25_2Pin.shift_apply _ (x + y) φ
  rw [h1, h2, h3]; ring

/-- The joint law of two lines of one field is a function of the two words and heights. -/
theorem joint_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {w₁ w₂ : Word}
    (hw₁ : w₁.ordered) {u₁ u₂ : ℝ} {h : Ω → HField} {X₁ X₂ : Ω → Curve}
    (hX₁ : PathOf 4 w₁ P (fun ω => shift (h ω) u₁) X₁)
    (hX₂ : PathOf 4 w₂ P (fun ω => shift (h ω) u₂) X₂) :
    P.map (fun ω => (X₂ ω, X₁ ω)) =
      (paired 4 w₂).map fun p => (p.1, graphPath 4 w₁ (shift p.2 (u₁ - u₂))) := by
  have hG := N15_6.fieldGraph_graphPath (by norm_num : (0 : ℝ) < 4) hw₁
  have hm : Measurable fun p : Curve × HField => (p.1, graphPath 4 w₁ (shift p.2 (u₁ - u₂))) :=
    measurable_fst.prodMk (hG.1.comp ((N25_2.measurable_add_fld _).comp measurable_snd))
  have h1 := hG.2
  rw [← hX₁.2] at h1
  rw [← hX₂.2, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX₂.1]
  refine Measure.map_congr ?_
  filter_upwards [ae_of_ae_map hX₁.1 h1] with ω h2
  show (X₂ ω, X₁ ω) = (X₂ ω, graphPath 4 w₁ (shift (shift (h ω) u₂) (u₁ - u₂)))
  rw [shift_shift, add_sub_cancel, h2]

/-- **Two level lines.** -/
theorem two_level_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a b u₁ u₂ : ℝ) (h12 : u₁ < u₂) (hlo : -lam 4 - b < u₁) (hhi : u₂ < lam 4 + a)
    (h : Ω → HField) (X₁ X₂ : Ω → Curve)
    (hX₁ : PathOf 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₁) X₁)
    (hX₂ : PathOf 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₂) X₂) :
    Conditional P X₂ X₁ (HolderLaw 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1))
      .right ((u₂ - u₁) / lam 4 - 2)) ∧
    Conditional P X₁ X₂ (HolderLaw 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1))
      .left ((u₂ - u₁) / lam 4 - 2)) := by
  have hl : 0 < wwLambda := wwLambda_pos
  have e4 := lam_four
  rw [e4] at hlo hhi hX₁ hX₂ ⊢
  set vl := a + wwLambda with hvl
  set vr := -b - wwLambda with hvr
  have w1 : Word.adjacent ((vl - u₁) / wwLambda - 2) ((u₁ - vr) / wwLambda - 2) =
      Word.adjacent ((a - u₁) / wwLambda - 1) ((b + u₁) / wwLambda - 1) := by
    congr 1
    · rw [hvl]; field_simp; ring
    · rw [hvr]; field_simp; ring
  have w2 : Word.adjacent ((vl - u₂) / wwLambda - 2) ((u₂ - vr) / wwLambda - 2) =
      Word.adjacent ((a - u₂) / wwLambda - 1) ((b + u₂) / wwLambda - 1) := by
    congr 1
    · rw [hvl]; field_simp; ring
    · rw [hvr]; field_simp; ring
  have h01 : vr < u₁ := by rw [hvr]; linarith
  have h23 : u₂ < vl := by rw [hvl]; linarith
  have hL : 0 ≤ |vl| / wwLambda - vl / wwLambda := by
    rw [← sub_div]; exact div_nonneg (sub_nonneg.2 (le_abs_self _)) hl.le
  have hR : 0 ≤ |vr| / wwLambda + vr / wwLambda := by
    rw [← add_div]; exact div_nonneg (by linarith [neg_abs_le vr]) hl.le
  have := N7_1F.isProb_word 4 (Word.adjacent (|vl| / wwLambda) (|vr| / wwLambda))
  obtain ⟨f, YL, YR, GH, GF, pL, pR, hGH, hGF, hae⟩ :=
    exists_four (twoSeed_field (|vl| / wwLambda) (|vr| / wwLambda)) h01 h12 h23 hL hR
  have pos : ∀ {x y : ℝ}, x < y → -2 < (y - x) / wwLambda - 2 := fun h => by
    linarith [div_pos (sub_pos.2 h) hl]
  have hlegL := legal_adjacent (pos h23) (pos (h01.trans h12))
  have hlegR := legal_adjacent (pos (h12.trans h23)) (pos h01)
  rw [← w1] at hX₁ ⊢
  rw [← w2] at hX₂ ⊢
  constructor
  · refine conditional_of_law (measurable_fst.comp_aemeasurable hX₂.1)
      (measurable_fst.comp_aemeasurable hX₁.1)
      ((joint_law hlegR.1 hX₁ hX₂).trans (joint_law hlegR.1 pR pL).symm) ?_
    refine conditional_reads (δ := u₁ - u₂) hlegL pL (measurable_fst.comp_aemeasurable pR.1)
      (N3_2.ordered_adj _ _) (pocketLaw_right hlegL ?_ ?_) hGH ?_
    · rw [e4]; field_simp; ring
    · rw [e4]; field_simp; ring
    · filter_upwards [hae] with ω hω
      refine ⟨hω.1.1, fun p hp hs => ?_⟩
      rw [shift_shift, add_sub_cancel]
      exact hω.1.2 p hp hs
  · refine conditional_of_law (measurable_fst.comp_aemeasurable hX₁.1)
      (measurable_fst.comp_aemeasurable hX₂.1)
      ((joint_law hlegL.1 hX₂ hX₁).trans (joint_law hlegL.1 pL pR).symm) ?_
    refine conditional_reads (δ := u₂ - u₁) hlegR pR (measurable_fst.comp_aemeasurable pL.1)
      (N3_2.ordered_adj _ _) (pocketLaw_left hlegR ?_ ?_) hGF ?_
    · rw [e4]; field_simp; ring
    · rw [e4]; field_simp; ring
    · filter_upwards [hae] with ω hω
      refine ⟨hω.2.1, fun p hp hs => ?_⟩
      rw [shift_shift, add_sub_cancel]
      exact hω.2.2 p hp hs

end IGBlueprint.Lib.ExtWangWuLevel
