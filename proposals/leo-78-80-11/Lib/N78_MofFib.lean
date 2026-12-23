import IGBlueprint.Lib.N78_MofExp
import IGBlueprint.Lib.N78_MofInt

/-!
# Node 78.1, `OneField`: one held path

`field_eq`: `fieldLines` is the integral of `Psi` over one chord or two independent ones. `fibre_law`: the law of `expLines` for one held path
under a law of the moving path with `pairComponents`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)

attribute [-instance] curveTopology

/-- The integrand for the held path `q`. -/
def PsiQ (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (q : Curve) : Curve × Curve → ℝ≥0∞ :=
  Psi p.q (movingWord p j) 0 (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) n (gapLens (heldLift q) sm)
    (gapLens (heldLift q) sh) B

theorem gap_spec {a : Passage} {s : ℂ} (h : ∃ l, gapLensProp a s l) :
    gapLensProp a s (gapLens a s) ∧ gapSeed a s ∈ H ∧ (gapLens a s).liftMap (gapSeed a s) = s := by
  have h1 : gapLensProp a s (gapLens a s) := Classical.epsilon_spec h
  exact ⟨h1, Classical.epsilon_spec (p := fun u => u ∈ H ∧ (gapLens a s).liftMap u = s) h1.2.2.2⟩

/-- **The field side for one held path.** -/
theorem field_eq {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) :
    AEMeasurable (PsiQ p j n sm sh B q) (twoLaw (chordal p.q (movingWord p j)) q sm sh) ∧
      ∫⁻ x, PsiQ p j n sm sh B q x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh = fieldLines p j n sm sh B q := by
  obtain ⟨g₁, z₁, -⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, -⟩ := gap_spec h₂
  have c₁ : ContinuousOn (gapLens (heldLift q) sm).chart (closure half) := g₁.1.1.2.2.1
  have c₂ : ContinuousOn (gapLens (heldLift q) sh).chart (closure half) := g₂.1.1.2.2.1
  have e : fieldLines p j n sm sh B q =
      (if (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom then ((movingWord p j).field p.q).map (fun h => (h, h))
        else ((movingWord p j).field p.q).prod ((movingWord p j).field p.q))
      (Fld2 p.q (movingWord p j) 0 (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) n (gapLens (heldLift q) sm)
        (gapLens (heldLift q) sh) B) := by
    unfold fieldLines
    dsimp only
    refine congrArg _ (Set.ext fun h => ?_)
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    cases n <;> simp
  rw [e]
  unfold twoLaw
  by_cases hd : (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨m1, m2⟩ := same_int (j := j) (n := n) (θ₁ := 0) (θ₂ := turn p j (flag j (!n))) hp z₁ z₂ c₁ c₂ hB
    have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
    have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
    exact ⟨he.aemeasurable_map_iff.2 m1, (he.lintegral_map _).trans m2.symm⟩
  · rw [ite_eq_right hd, ite_eq_right hd]
    obtain ⟨m1, m2⟩ := two_int (j := j) (n := n) (θ₁ := 0) (θ₂ := turn p j (flag j (!n))) hp z₁ z₂ c₁ c₂ hB
    exact ⟨m1, m2.symm⟩

/-- The pair with the held path `q` in place `j`. -/
def mk (j : Bool) (z : Curve × Curve) : DirectedPair := if j then (z.2, z.1) else z

theorem pr_mk (j : Bool) (z : Curve × Curve) : pr (mk j z) j = z.1 ∧ pr (mk j z) (!j) = z.2 := by cases j <;> exact ⟨rfl, rfl⟩

/-- The parameters seen from the held path `j`. -/
def par (p : PairParameters) (j : Bool) : PairParameters := if j then p.swap else p

theorem par_word (p : PairParameters) (j : Bool) : (par p j).q = p.q ∧ (par p j).word = movingWord p j := by cases j <;> exact ⟨rfl, rfl⟩

/-- **The law of the experiment for one held path.** -/
theorem fibre_law {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) :
    AEMeasurable (fun Y => expLines p j n sm sh B (mk j (q, Y))) M ∧
      M.map (fun Y => expLines p j n sm sh B (mk j (q, Y))) = (twoLaw (chordal p.q (movingWord p j)) q sm sh).map (PsiQ p j n sm sh B q) := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  obtain ⟨m, e⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at e
  obtain ⟨mP, -⟩ := field_eq hp j n hB h₁ h₂
  have hae := h.2.2.2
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
  rw [← e] at mP htr ⊢
  have key : (fun Y => expLines p j n sm sh B (mk j (q, Y))) =ᵐ[M] fun Y => PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y) := by
    filter_upwards [hae, ae_of_ae_map m htr] with Y hY t
    obtain ⟨e1, e2⟩ := pr_mk j (q, Y)
    dsimp only at e1 e2
    have hc : N77_2Fin.Core (heldLift q).pos (relativeLift (heldLift q) Y).pos := N77_2Fin.core_of_ordered hY.1
    obtain ⟨χ₁, T₁⟩ := Msc.exists_tra hc g₁.1
    obtain ⟨χ₂, T₂⟩ := Msc.exists_tra hc g₂.1
    have el : lensPair j sm sh (mk j (q, Y)) = N78_Mlp.obs sm sh q Y := by
      unfold lensPair N78_Mlp.obs
      dsimp only
      rw [e1, e2]
    have := exp_eval (x := mk j (q, Y)) (j := j) (n := n) (sm := sm) (sh := sh) hp hB
      (by rw [e1, e2]; exact Msc.side_chart hc g₁.1 T₁ z₁ y₁ n) (by rw [e1, e2]; exact Msc.side_chart hc g₂.1 T₂ z₂ y₂ (!n))
      (by rw [e1]; exact g₁.1.1.2.2.1) (by rw [e1]; exact g₂.1.1.2.2.1) (by rw [el]; exact t.1) (by rw [el]; exact t.2)
    rw [this, el, e1]
    rfl
  have m2 : AEMeasurable (fun Y => PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y)) M := mP.comp_aemeasurable m
  refine ⟨m2.congr key.symm, ?_⟩
  rw [Measure.map_congr key, AEMeasurable.map_map_of_aemeasurable mP m]
  rfl

end IGBlueprint.Lib.N78_Mof
