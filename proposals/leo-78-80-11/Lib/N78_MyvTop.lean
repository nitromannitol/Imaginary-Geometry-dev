import IGBlueprint.Lib.N78_MyvInt

/-!
# Node 78.1, `WorldStepJ`: the fields with `Joined`, integrated for one held path

**`fibre_leJ`**: `N78_Msm.fibre_le` with `Joined` for `Merged`; the proof is the same, from `MergeStepJ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mof IGBlueprint.Lib.N78_Msm
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N64_3Fin (Good ae_good)
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)

attribute [-instance] curveTopology

/-- `E3.fieldMerged` with `Joined`. -/
def fieldJ (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (q : Curve) : ℝ≥0∞ :=
  let a := heldLift q
  let w := movingWord p j
  let lm := gapLens a sm
  let lh := gapLens a sh
  let um := gapSeed a sm
  let uh := gapSeed a sh
  let μ : Measure (HField × HField) :=
    if lm.dom = lh.dom then (w.field p.q).map (fun h => (h, h)) else (w.field p.q).prod (w.field p.q)
  μ {h | let Xm := graphPath p.q w h.1
         let Xh := graphPath p.q w h.2
         Jd Xm (seedCurve p.q w um 0 h.1) ∧ (onRight Xm um ↔ n = true) ∧ (onRight Xh uh ↔ n = false) ∧
         (Xm, ((seedCurve p.q w um 0 h.1).through Xm.trace).map (atInfinity lm.project),
           ((seedCurve p.q w uh (turn p j (flag j (!n))) h.2).through Xh.trace).map (atInfinity lh.project), Xh) ∈ B}

/-- **One held path.** -/
theorem fibre_leJ (hM : MergeStepJ) {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) : ∫⁻ Y, expMerged p j n sm sh B (mk j (q, Y)) ∂M ≤ fieldJ p j n sm sh B q := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  have c₁ : ContinuousOn (gapLens (heldLift q) sm).chart (closure half) := g₁.1.1.2.2.1
  have c₂ : ContinuousOn (gapLens (heldLift q) sh).chart (closure half) := g₂.1.1.2.2.1
  have e : fieldJ p j n sm sh B q =
      (if (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom then ((movingWord p j).field p.q).map (fun h => (h, h))
        else ((movingWord p j).field p.q).prod ((movingWord p j).field p.q))
      (Mrg2J p.q (movingWord p j) (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) n (gapLens (heldLift q) sm)
        (gapLens (heldLift q) sh) B) := by
    unfold fieldJ
    dsimp only
    refine congrArg _ (Set.ext fun h => ?_)
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    cases n <;> simp
  obtain ⟨m, el⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at el
  -- the bound for the law of the two traversals
  obtain ⟨G, hGm, hGe, hGb⟩ : ∃ G : Curve × Curve → ℝ≥0∞, AEMeasurable G (twoLaw (chordal p.q (movingWord p j)) q sm sh) ∧
      ∫⁻ x, G x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh = fieldJ p j n sm sh B q ∧
      ∀ᵐ x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh, Bnd p j n (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh)
        (gapLens (heldLift q) sm) (gapLens (heldLift q) sh) B x (G x) := by
    rw [e]
    unfold twoLaw
    by_cases hd : (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom
    · rw [ite_eq_left hd, ite_eq_left hd]
      obtain ⟨G, k1, k2, k3⟩ := joined_same (j := j) (n := n) (θ₂ := turn p j (flag j (!n))) hM hp z₁ z₂ c₁ c₂ hB
      have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
      have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
      exact ⟨fun x => G x.1, he.aemeasurable_map_iff.2 k1, (he.lintegral_map _).trans k2, he.ae_map_iff.2 k3⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
      exact joined_two (j := j) (n := n) (θ₂ := turn p j (flag j (!n))) hM hp z₁ z₂ c₁ c₂ hB
  have htr : ∀ᵐ x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh, Trv p j n x.1 ∧ Trv p j (!n) x.2 := by
    have a1 := ae_trv hp j n
    have a2 := ae_trv hp j (!n)
    obtain ⟨-, -, -, hχ, -⟩ := exists_ker hp j
    unfold twoLaw
    split_ifs
    · have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
      have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
      exact he.ae_map_iff.2 (a1.and a2)
    · exact (Measure.quasiMeasurePreserving_fst.ae a1).and (Measure.quasiMeasurePreserving_snd.ae a2)
  rw [← hGe]
  rw [← el] at hGm hGb htr ⊢
  rw [lintegral_map' hGm m]
  refine lintegral_mono_ae ?_
  filter_upwards [h.2.2.2, ae_of_ae_map m htr, ae_of_ae_map m hGb] with Y hY t hb
  obtain ⟨e1, e2⟩ := pr_mk j (q, Y)
  dsimp only at e1 e2
  have hc : N77_2Fin.Core (heldLift q).pos (relativeLift (heldLift q) Y).pos := N77_2Fin.core_of_ordered hY.1
  obtain ⟨χ₁, T₁⟩ := Msc.exists_tra hc g₁.1
  obtain ⟨χ₂, T₂⟩ := Msc.exists_tra hc g₂.1
  have el : lensPair j sm sh (mk j (q, Y)) = N78_Mlp.obs sm sh q Y := by
    unfold lensPair N78_Mlp.obs
    dsimp only
    rw [e1, e2]
  exact exp_le (x := mk j (q, Y)) (j := j) (n := n) (sm := sm) (sh := sh) hp hB
    (by rw [e1, e2]; exact Msc.side_chart hc g₁.1 T₁ z₁ y₁ n) (by rw [e1, e2]; exact Msc.side_chart hc g₂.1 T₂ z₂ y₂ (!n))
    (by rw [e1]; exact c₁) (by rw [e1]; exact c₂) (by rw [el]; exact t.1) (by rw [el]; exact t.2) (by rw [el, e1]; exact hb)

end IGBlueprint.Lib.N78_Myv
