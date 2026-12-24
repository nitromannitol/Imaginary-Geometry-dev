import IGBlueprint.Lib.N78_MyvMea
import IGBlueprint.Lib.N78_MsmTop
import IGBlueprint.Lib.N78_MxvLaw

/-!
# Node 78.1, `WorldStepM`: the merged experiment for one held path

`fibre_merged`: for one held path `expMerged` is a function of the two traversals. `indep_read`: so it is independent of the record outside the lens. `mean_kernel`: the mean of the
experiment over the moving path, given the held path, has the same integrals with the record.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)
open IGBlueprint.Lib.N78_Mof
open IGBlueprint.Lib.N78_Msm (Lde imR land_eval lands_null seed_one)
open IGBlueprint.Lib.N78_Mxv

attribute [-instance] IGBlueprint.curveTopology

/-- The integrand of the merged experiment over the traversals. -/
def PsiM (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set Four) (q : Curve) (x : Curve × Curve) : ℝ≥0∞ :=
  if Cnd n x.1 (gapSeed (heldLift q) sm) ∧ Cnd (!n) x.2 (gapSeed (heldLift q) sh) then
    ((sideRayLaw p (flag j n) (!j) (pocketSeed x.1 (gapSeed (heldLift q) sm))).prod
      (pocketRayLaw p.q (movingWord p j) (turn p j (flag j (!n))) x.2 (gapSeed (heldLift q) sh)))
      (Lde (pocketSeed x.1 (gapSeed (heldLift q) sm)) (!n) (imR x.1 (gapSeed (heldLift q) sm)) (gapLens (heldLift q) sm) (gapLens (heldLift q) sh) B x.1 x.2)
  else 0

/-- **The merged experiment for one pair**, from the traversals. -/
theorem merged_eval {p : PairParameters} (hp : p.good) {j n : Bool} {sm sh : ℂ} {B : Set Four} (hB : MeasurableSet B)
    {x : DirectedPair} (h₁ : Sde n sm (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (h₂ : Sde (!n) sh (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (hl₁ : ContinuousOn (gapLens (heldLift (pr x j)) sm).chart (closure half)) (hl₂ : ContinuousOn (gapLens (heldLift (pr x j)) sh).chart (closure half))
    (t₁ : Trv p j n (lensPair j sm sh x).1) (t₂ : Trv p j (!n) (lensPair j sm sh x).2) :
    expMerged p j n sm sh B x = PsiM p j n sm sh B (pr x j) (lensPair j sm sh x) := by
  unfold expMerged PsiM
  dsimp only
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  have ex : lensPair j sm sh x = ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine) := rfl
  rw [ex] at t₁ t₂ ⊢
  obtain ⟨i₁, r₁⟩ := h₁
  obtain ⟨i₂, r₂⟩ := h₂
  by_cases hC : (∃ l, sideLensProp (sidePair a b n).1 (sidePair a b n).2 sm l) ∧ (∃ l, sideLensProp (sidePair a b (!n)).1 (sidePair a b (!n)).2 sh l)
  · rw [ite_eq_left hC, ite_eq_left ⟨i₁.1 hC.1, i₂.1 hC.2⟩]
    obtain ⟨u₁, s₁, m₁⟩ := r₁ hC.1
    obtain ⟨u₂, s₂, m₂⟩ := r₂ hC.2
    obtain ⟨a1, a2, a3, a4⟩ := side_ray hp (j := j) (near := n) (c := !j) (θ := 0) (by rw [add_zero]) t₁.1 t₁.2 (i₁.1 hC.1).1 s₁ m₁
    obtain ⟨b1, b2, b3, b4⟩ := side_ray hp (j := j) (near := !n) (c := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) t₂.1 t₂.2 (i₂.1 hC.2).1 s₂ m₂
    have hu := lands_null hp (flag j n) (!j) (!n) (seed_one (i₁.1 hC.1).1)
    obtain ⟨-, c2⟩ := land_eval (X := (gapLens a sm).traversal b.packedLine) (X' := (gapLens a sh).traversal b.packedLine) hl₁ hl₂ hB a2 b2 a4 b4 hu
    rw [b3] at c2
    rw [u₁, u₂]
    exact c2
  · rw [ite_eq_right hC, ite_eq_right fun h => hC ⟨i₁.2 h.1, i₂.2 h.2⟩]

/-- **`expMerged` for one held path** is a function of the traversals. -/
theorem fibre_merged {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ}
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) :
    ∀ᵐ Y ∂M, ∀ B, MeasurableSet B → expMerged p j n sm sh B (mk j (q, Y)) = PsiM p j n sm sh B q (N78_Mlp.obs sm sh q Y) := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  obtain ⟨m, e⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at e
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
  rw [← e] at htr
  filter_upwards [h.2.2.2, ae_of_ae_map m htr] with Y hY t B hB
  obtain ⟨e1, e2⟩ := pr_mk j (q, Y)
  dsimp only at e1 e2
  have hc : N77_2Fin.Core (heldLift q).pos (relativeLift (heldLift q) Y).pos := N77_2Fin.core_of_ordered hY.1
  obtain ⟨χ₁, T₁⟩ := Msc.exists_tra hc g₁.1
  obtain ⟨χ₂, T₂⟩ := Msc.exists_tra hc g₂.1
  have el : lensPair j sm sh (mk j (q, Y)) = N78_Mlp.obs sm sh q Y := by
    unfold lensPair N78_Mlp.obs
    dsimp only
    rw [e1, e2]
  have := merged_eval (x := mk j (q, Y)) (j := j) (n := n) (sm := sm) (sh := sh) hp hB
    (by rw [e1, e2]; exact Msc.side_chart hc g₁.1 T₁ z₁ y₁ n) (by rw [e1, e2]; exact Msc.side_chart hc g₂.1 T₂ z₂ y₂ (!n))
    (by rw [e1]; exact g₁.1.1.2.2.1) (by rw [e1]; exact g₂.1.1.2.2.1) (by rw [el]; exact t.1) (by rw [el]; exact t.2)
  rw [this, el, e1]

/-- A bounded a.e. measurable function which is read from `T` is independent of what `T` is independent of. The reading `Ψ` need not be measurable. -/
theorem indep_read {Z U V : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace U] [MeasurableSpace V] [StandardBorelSpace V]
    {M : Measure Z} [IsProbabilityMeasure M] {O : Z → U} {T : Z → V} (hO : AEMeasurable O M) (hT : AEMeasurable T M) (hi : IndepFun O T M)
    {f : Z → ℝ≥0∞} (hf : AEMeasurable f M) (h1 : ∀ᵐ z ∂M, f z ≤ 1) {Ψ : V → ℝ≥0∞} (h : ∀ᵐ z ∂M, f z = Ψ (T z)) {C : Set U} (hC : MeasurableSet C) :
    ∫⁻ z, C.indicator 1 (O z) * f z ∂M = ∫⁻ z, C.indicator 1 (O z) * ∫⁻ z', f z' ∂M ∂M := by
  obtain ⟨Φ, hΦ, hle, hint⟩ := fibre_sup hT hf h
  have h2 : ∀ᵐ z ∂M, Φ (T z) ≤ f z := h.mono fun z hz => (hle _).trans (iSup₂_le fun z' hz' => by
    have h3 : f z' = Ψ (T z') := hz'.1
    rw [h3, hz'.2, hz])
  have hfin : ∫⁻ z, f z ∂M ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae h1).trans (by simp))
  have h3 : (fun z => Φ (T z)) =ᵐ[M] f := ae_eq_of_ae_le_of_lintegral_le h2 (by rw [← hint]; exact hfin) hf hint.le
  have mI : Measurable (C.indicator (1 : U → ℝ≥0∞)) := measurable_one.indicator hC
  have i2 : IndepFun (fun z => C.indicator (1 : U → ℝ≥0∞) (O z)) (fun z => Φ (T z)) M := hi.comp mI hΦ
  calc ∫⁻ z, C.indicator 1 (O z) * f z ∂M = ∫⁻ z, C.indicator 1 (O z) * Φ (T z) ∂M := lintegral_congr_ae (h3.mono fun z hz => by dsimp only; rw [← hz])
    _ = (∫⁻ z, C.indicator 1 (O z) ∂M) * ∫⁻ z, Φ (T z) ∂M :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (mI.comp_aemeasurable hO) (hΦ.comp_aemeasurable hT) i2
    _ = (∫⁻ z, C.indicator 1 (O z) ∂M) * ∫⁻ z, f z ∂M := by rw [← hint]
    _ = _ := (lintegral_mul_const'' _ (mI.comp_aemeasurable hO)).symm

end IGBlueprint.Lib.N78_Myv
