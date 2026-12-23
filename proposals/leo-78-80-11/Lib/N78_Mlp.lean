import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N78_MlpCht
import IGBlueprint.Lib.N77_5Glue

/-!
# Node 78.1: `LensPairStep`

Given the held path, the traversals of the gap lenses of two seeds are one chord (same lens) or two independent chords.
`pair_law`: the law for one held path. `lintegral_cond`: from the laws for the single paths to the integral.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mlp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

/-- The two traversals as a function of the held path and the moving path. -/
def obs (sm sh : ℂ) (q B : Curve) : Curve × Curve :=
  let a := heldLift q
  let b := relativeLift a B
  ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine)

/-- One chord or two independent ones. -/
def twoLaw (c : Measure Curve) (q : Curve) (sm sh : ℂ) : Measure (Curve × Curve) :=
  if (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom then c.map (fun X => (X, X)) else c.prod c

/-- **The law of the two traversals for one held path.** -/
theorem pair_law {p : PairParameters} {q : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents p q M)
    {sm sh : ℂ} (h1 : ∃ l, gapLensProp (heldLift q) sm l) (h2 : ∃ l, gapLensProp (heldLift q) sh l) :
    AEMeasurable (obs sm sh q) M ∧ M.map (obs sm sh q) = twoLaw (chordal p.q p.word) q sm sh := by
  have s1 : gapLensProp (heldLift q) sm (gapLens (heldLift q) sm) := Classical.epsilon_spec h1
  have s2 : gapLensProp (heldLift q) sh (gapLens (heldLift q) sh) := Classical.epsilon_spec h2
  set l := gapLens (heldLift q) sm with hl
  set l' := gapLens (heldLift q) sh with hl'
  obtain ⟨-, hlaw, hind, hae⟩ := h
  obtain ⟨m1, e1⟩ := hlaw l ⟨s1.1, s1.2.1⟩
  obtain ⟨m2, e2⟩ := hlaw l' ⟨s2.1, s2.2.1⟩
  set f := fun B => l.traversal (relativeLift (heldLift q) B).packedLine with hf
  set g := fun B => l'.traversal (relativeLift (heldLift q) B).packedLine with hg
  have ho : obs sm sh q = fun B => (f B, g B) := rfl
  rw [ho]
  refine ⟨m1.prodMk m2, ?_⟩
  unfold twoLaw
  by_cases hd : l.dom = l'.dom
  · rw [ite_eq_left hd]
    obtain ⟨B, hB, -⟩ := hae.exists
    have hc := chart_same hB s1.1 s2.1 s1.2.1 s2.2.1 hd
    have hk := SeedM.core_of_ordered hB
    obtain ⟨h0, h3⟩ := ends_same (c := (heldLift q).translate 1) hk.lf (SeedM.proper_deck hk.lf 1) (hk.lo.trans hk.hi)
      s1.1 s2.1 (by rw [hd])
    have e : (fun B => (f B, g B)) = (fun X : Curve => (X, X)) ∘ f :=
      funext fun B => Prod.ext rfl (traversal_same hc h0 h3 _).symm
    have hdg : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
    rw [e, ← AEMeasurable.map_map_of_aemeasurable hdg.aemeasurable m1]
    exact congrArg (Measure.map _) e1
  · rw [ite_eq_right hd]
    have hi := hind 2 ![l, l'] (fun i => by
      fin_cases i
      · exact ⟨s1.1, s1.2.1⟩
      · exact ⟨s2.1, s2.2.1⟩) (fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hd
      · exact absurd hij.symm hd
      · rfl)
    have hi2 : IndepFun f g M := hi.indepFun (i := 0) (j := 1) (by decide)
    rw [(indepFun_iff_map_prod_eq_prod_map_map m1 m2).1 hi2]
    exact congrArg₂ Measure.prod e1 e2

/-- From the laws for almost every value of the condition to the integral. `e` gives the point back from the condition
and the rest. -/
theorem lintegral_cond {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    {e : X × Y → Ω} (he : Measurable e) (e0 : ∀ x, e (F x, G x) = x) (e1 : ∀ z, F (e z) = z.1) (e2 : ∀ z, G (e z) = z.2)
    {R : X → Measure Y → Prop} (hC : Conditional P F G R) {A : Set X} (hA : MeasurableSet A) {o : X → Y → Z} {ν : X → Measure Z}
    (hR : ∀ q ∈ A, ∀ M : Measure Y, IsProbabilityMeasure M → R q M → AEMeasurable (o q) M ∧ M.map (o q) = ν q)
    (hm : AEMeasurable (fun x => o (F x) (G x)) (P.restrict (F ⁻¹' A))) {Φ : X × Z → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in F ⁻¹' A, Φ (F x, o (F x) (G x)) ∂P = ∫⁻ x in F ⁻¹' A, (∫⁻ y, Φ (F x, y) ∂ν (F x)) ∂P := by
  obtain ⟨K, hK, hKR⟩ := hC
  obtain ⟨κ, hκ, hKκ, hj⟩ := N77_5Glue.exists_kernel_of_given P hK
  have hFA : MeasurableSet (F ⁻¹' A) := hF hA
  have hT : Measurable fun x => (F x, G x) := hF.prodMk hG
  set g := hm.mk _ with hg
  have hgm : Measurable g := hm.measurable_mk
  have hge : ∀ᵐ x ∂P, F x ∈ A → o (F x) (G x) = g x := (ae_restrict_iff' hFA).1 hm.ae_eq_mk
  have hback : (P.map fun x => (F x, G x)).map e = P := by
    rw [Measure.map_map he hT]
    exact (Measure.map_congr (ae_of_all _ e0)).trans Measure.map_id
  have h2 : ∀ᵐ z ∂P.map F ⊗ₘ κ, z.1 ∈ A → o z.1 z.2 = g (e z) := by
    rw [← hj]
    have := ae_of_ae_map (f := e) (p := fun x => F x ∈ A → o (F x) (G x) = g x) he.aemeasurable (by rw [hback]; exact hge)
    filter_upwards [this] with z hz
    rw [e1, e2] at hz
    exact hz
  have h3 := Measure.ae_ae_of_ae_compProd h2
  have hΨ : Measurable fun z : X × Y => Φ (z.1, g (e z)) := hΦ.comp (measurable_fst.prodMk (hgm.comp he))
  set N : X → ℝ≥0∞ := fun q => ∫⁻ B, Φ (q, g (e (q, B))) ∂κ q with hN
  have hNm : Measurable N := hΨ.lintegral_kernel_prod_right'
  have hNe : ∀ᵐ q ∂P.map F, q ∈ A → ∫⁻ y, Φ (q, y) ∂ν q = N q := by
    filter_upwards [hKR, hKκ, h3] with q r1 r2 r3 hq
    rw [r2] at r1
    obtain ⟨m, l⟩ := hR q hq (κ q) inferInstance r1
    rw [← l, lintegral_map' (f := fun y => Φ (q, y)) (hΦ.comp measurable_prodMk_left).aemeasurable m]
    refine lintegral_congr_ae ?_
    filter_upwards [r3] with B hB
    rw [hB hq]
  have L : ∫⁻ x in F ⁻¹' A, Φ (F x, o (F x) (G x)) ∂P = ∫⁻ q in A, N q ∂P.map F := by
    calc ∫⁻ x in F ⁻¹' A, Φ (F x, o (F x) (G x)) ∂P
        = ∫⁻ x in (fun x => (F x, G x)) ⁻¹' (A ×ˢ univ), Φ (F x, g (e (F x, G x))) ∂P := by
          have : (fun x => (F x, G x)) ⁻¹' (A ×ˢ (univ : Set Y)) = F ⁻¹' A := by ext x; simp
          rw [this]
          refine lintegral_congr_ae ((ae_restrict_iff' hFA).2 ?_)
          filter_upwards [hge] with x hx hxA
          rw [hx hxA, e0]
      _ = ∫⁻ z in A ×ˢ univ, Φ (z.1, g (e z)) ∂(P.map F ⊗ₘ κ) := by
          rw [← hj]
          exact (setLIntegral_map (hA.prod MeasurableSet.univ) hΨ hT).symm
      _ = ∫⁻ q in A, N q ∂P.map F := by
          rw [Measure.setLIntegral_compProd hΨ hA MeasurableSet.univ]
          simp only [Measure.restrict_univ, hN]
  rw [L, setLIntegral_map hA hNm hF]
  refine lintegral_congr_ae ((ae_restrict_iff' hFA).2 ?_)
  filter_upwards [ae_of_ae_map hF.aemeasurable hNe] with x hx hxA using (hx hxA).symm

/-- **`LensPairStep`.** -/
theorem lensPairStep : LensPairStep := by
  intro p P _ hP j sm sh A hA hex hm Φ hΦ
  have := hP.1
  have : Nonempty Curve := ⟨Curve.const pole⟩
  cases j
  · exact lintegral_cond (P := P) (F := Prod.fst) (G := Prod.snd) (e := id) measurable_fst measurable_snd measurable_id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hP.2.2.1 hA (o := obs sm sh)
      (ν := fun q => lensPairLaw p false q sm sh)
      (fun q hq M _ h => pair_law h (hex q hq).1 (hex q hq).2) hm hΦ
  · exact lintegral_cond (P := P) (F := Prod.snd) (G := Prod.fst) (e := Prod.swap) measurable_snd measurable_fst measurable_swap
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hP.2.2.2 hA (o := obs sm sh)
      (ν := fun q => lensPairLaw p true q sm sh)
      (fun q hq M _ h => pair_law h (hex q hq).1 (hex q hq).2) hm hΦ

end IGBlueprint.Lib.N78_Mlp
