import IGBlueprint.Lib.N78_MsmInt
import IGBlueprint.Lib.N78_MofMea

/-!
# Node 78.1: `success_merged` from the one-field step

`successMerged_of`: `MergeStep → SuccessMerged`. `exp_le`: the experiment of one pair is at most the bound `G` of `N78_MsmInt`. `le_cond`: a bound for the integrals given
the held path gives the bound of the integral; the integrand on the left need not be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mof
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)

attribute [-instance] curveTopology

/-- A bound given the condition gives the bound of the integral. -/
theorem le_cond {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    {e : X × Y → Ω} (he : Measurable e) (e0 : ∀ x, e (F x, G x) = x)
    {R : X → Measure Y → Prop} (hC : Conditional P F G R) {A : Set X} (hA : MeasurableSet A) {f : Ω → ℝ≥0∞} {N : X → ℝ≥0∞}
    (hR : ∀ q ∈ A, ∀ M : Measure Y, IsProbabilityMeasure M → R q M → ∫⁻ y, f (e (q, y)) ∂M ≤ N q) :
    ∫⁻ x in F ⁻¹' A, f x ∂P ≤ ∫⁻ x in F ⁻¹' A, N (F x) ∂P := by
  obtain ⟨K, hK, hKR⟩ := hC
  obtain ⟨κ, hκ, hKκ, hj⟩ := N77_5Glue.exists_kernel_of_given P hK
  have hFA : MeasurableSet (F ⁻¹' A) := hF hA
  have hT : Measurable fun x => (F x, G x) := hF.prodMk hG
  obtain ⟨g, hg, hgf, hge⟩ := exists_measurable_le_lintegral_eq (P.restrict (F ⁻¹' A)) f
  have hge' : Measurable fun z : X × Y => g (e z) := hg.comp he
  have hNm : Measurable fun q => ∫⁻ y, g (e (q, y)) ∂κ q := hge'.lintegral_kernel_prod_right'
  have L : ∫⁻ x in F ⁻¹' A, g x ∂P = ∫⁻ q in A, ∫⁻ y, g (e (q, y)) ∂κ q ∂P.map F := by
    calc ∫⁻ x in F ⁻¹' A, g x ∂P = ∫⁻ x in (fun x => (F x, G x)) ⁻¹' (A ×ˢ univ), g (e (F x, G x)) ∂P := by
          have : (fun x => (F x, G x)) ⁻¹' (A ×ˢ (univ : Set Y)) = F ⁻¹' A := by ext x; simp
          rw [this]
          exact lintegral_congr fun x => by rw [e0]
      _ = ∫⁻ z in A ×ˢ univ, g (e z) ∂(P.map F ⊗ₘ κ) := by
          rw [← hj]
          exact (setLIntegral_map (hA.prod MeasurableSet.univ) hge' hT).symm
      _ = _ := by
          rw [Measure.setLIntegral_compProd hge' hA MeasurableSet.univ]
          simp only [Measure.restrict_univ]
  rw [hge, L, setLIntegral_map hA hNm hF]
  refine lintegral_mono_ae ((ae_restrict_iff' hFA).2 ?_)
  filter_upwards [ae_of_ae_map hF.aemeasurable hKR, ae_of_ae_map hF.aemeasurable hKκ] with x r1 r2 hx
  rw [r2] at r1
  exact (lintegral_mono fun y => hgf _).trans (hR _ hx _ inferInstance r1)

/-- **The experiment for one pair.** -/
theorem exp_le {p : PairParameters} (hp : p.good) {j n : Bool} {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {x : DirectedPair} (h₁ : Sde n sm (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (h₂ : Sde (!n) sh (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (hl₁ : ContinuousOn (gapLens (heldLift (pr x j)) sm).chart (closure half)) (hl₂ : ContinuousOn (gapLens (heldLift (pr x j)) sh).chart (closure half))
    (t₁ : Trv p j n (lensPair j sm sh x).1) (t₂ : Trv p j (!n) (lensPair j sm sh x).2) {G : ℝ≥0∞}
    (hG : Bnd p j n (turn p j (flag j (!n))) (gapSeed (heldLift (pr x j)) sm) (gapSeed (heldLift (pr x j)) sh) (gapLens (heldLift (pr x j)) sm)
      (gapLens (heldLift (pr x j)) sh) B (lensPair j sm sh x) G) : expMerged p j n sm sh B x ≤ G := by
  unfold expMerged
  dsimp only
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  have ex : lensPair j sm sh x = ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine) := rfl
  rw [ex] at t₁ t₂ hG
  obtain ⟨i₁, r₁⟩ := h₁
  obtain ⟨i₂, r₂⟩ := h₂
  by_cases hC : (∃ l, sideLensProp (sidePair a b n).1 (sidePair a b n).2 sm l) ∧ (∃ l, sideLensProp (sidePair a b (!n)).1 (sidePair a b (!n)).2 sh l)
  · rw [ite_eq_left hC]
    obtain ⟨u₁, s₁, m₁⟩ := r₁ hC.1
    obtain ⟨u₂, s₂, m₂⟩ := r₂ hC.2
    obtain ⟨a1, a2, a3, a4⟩ := side_ray hp (j := j) (near := n) (c := !j) (θ := 0) (by rw [add_zero]) t₁.1 t₁.2 (i₁.1 hC.1).1 s₁ m₁
    obtain ⟨b1, b2, b3, b4⟩ := side_ray hp (j := j) (near := !n) (c := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) t₂.1 t₂.2 (i₂.1 hC.2).1 s₂ m₂
    have hu := lands_null hp (flag j n) (!j) (!n) (seed_one (i₁.1 hC.1).1)
    obtain ⟨c1, c2⟩ := land_eval (X := (gapLens a sm).traversal b.packedLine) (X' := (gapLens a sh).traversal b.packedLine) hl₁ hl₂ hB a2 b2 a4 b4 hu
    rw [b3] at c1 c2
    rw [u₁, u₂, c2]
    exact hG (i₁.1 hC.1) (i₂.1 hC.2) s₁ c1
  · rw [ite_eq_right hC]; exact zero_le

/-- **One held path.** -/
theorem fibre_le (hM : MergeStep) {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B)
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) : ∫⁻ Y, expMerged p j n sm sh B (mk j (q, Y)) ∂M ≤ fieldMerged p j n sm sh B q := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  have c₁ : ContinuousOn (gapLens (heldLift q) sm).chart (closure half) := g₁.1.1.2.2.1
  have c₂ : ContinuousOn (gapLens (heldLift q) sh).chart (closure half) := g₂.1.1.2.2.1
  have e : fieldMerged p j n sm sh B q =
      (if (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom then ((movingWord p j).field p.q).map (fun h => (h, h))
        else ((movingWord p j).field p.q).prod ((movingWord p j).field p.q))
      (Mrg2 p.q (movingWord p j) (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) n (gapLens (heldLift q) sm)
        (gapLens (heldLift q) sh) B) := by
    unfold fieldMerged
    dsimp only
    refine congrArg _ (Set.ext fun h => ?_)
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    cases n <;> simp
  obtain ⟨m, el⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at el
  -- the bound for the law of the two traversals
  obtain ⟨G, hGm, hGe, hGb⟩ : ∃ G : Curve × Curve → ℝ≥0∞, AEMeasurable G (twoLaw (chordal p.q (movingWord p j)) q sm sh) ∧
      ∫⁻ x, G x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh = fieldMerged p j n sm sh B q ∧
      ∀ᵐ x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh, Bnd p j n (turn p j (flag j (!n))) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh)
        (gapLens (heldLift q) sm) (gapLens (heldLift q) sh) B x (G x) := by
    rw [e]
    unfold twoLaw
    by_cases hd : (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom
    · rw [ite_eq_left hd, ite_eq_left hd]
      obtain ⟨G, k1, k2, k3⟩ := merged_same (j := j) (n := n) (θ₂ := turn p j (flag j (!n))) hM hp z₁ z₂ c₁ c₂ hB
      have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
      have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
      exact ⟨fun x => G x.1, he.aemeasurable_map_iff.2 k1, (he.lintegral_map _).trans k2, he.ae_map_iff.2 k3⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
      exact merged_two (j := j) (n := n) (θ₂ := turn p j (flag j (!n))) hM hp z₁ z₂ c₁ c₂ hB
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

/-- **`success_merged` from the one-field step.** -/
theorem successMerged_of (hM : MergeStep) : SuccessMerged := by
  intro p P hp hP j n sm sh A hA B hB S
  have := hP.1
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨hs, -⟩ := measStep p P hp hP j
  have hF := N78_Mof.measurable_pr j
  have hG := N78_Mof.measurable_pr (!j)
  have hT : NullMeasurableSet (A ∩ (Hel sm ∩ Hel sh)) (P.map fun x => pr x j) := hA.nullMeasurableSet.inter ((hs sm).inter (hs sh))
  obtain ⟨A', hsub, hA', hae⟩ := hT.exists_measurable_subset_ae_eq
  have hSA : (fun x : DirectedPair => pr x j) ⁻¹' A' =ᵐ[P] S := ae_of_ae_map (p := fun q => A' q = (A ∩ (Hel sm ∩ Hel sh)) q) hF.aemeasurable hae
  have hR : P.restrict S = P.restrict ((fun x : DirectedPair => pr x j) ⁻¹' A') := (Measure.restrict_congr_set hSA).symm
  have hC : Conditional P (fun x => pr x j) (fun x => pr x (!j)) (pairComponents (par p j)) := by
    cases j
    · exact hP.2.2.1
    · exact hP.2.2.2
  have hback : ∀ x : DirectedPair, mk j (pr x j, pr x (!j)) = x := fun x => by cases j <;> rfl
  rw [hR]
  exact le_cond (P := P) (F := fun x => pr x j) (G := fun x => pr x (!j)) (e := mk j) hF hG (measurable_mk j) hback hC hA'
    (N := fieldMerged p j n sm sh B) fun q hq M _ hq' => fibre_le hM hp j n hB (hsub hq).2.1 (hsub hq).2.2 hq'

end IGBlueprint.Lib.N78_Msm
