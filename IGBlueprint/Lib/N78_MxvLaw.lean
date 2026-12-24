import IGBlueprint.Lib.N78_MxvExp

/-!
# Node 78.1, `WorldStep`: the law of the experiment with the record outside the lens

`rect_eq`: on the pairs with both log points in one lens, `expLines` and `fieldLines` have the same integrals over an event of the held path and the record.
**`law_one`**: so the experiment with two rays, seen together with the record, is the experiment with one new field in the lens.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)
open IGBlueprint.Lib.N78_Mof

attribute [-instance] IGBlueprint.curveTopology

/-- The held path and the record outside the lens of `sm`. -/
def rec (j : Bool) (sm : ℂ) (x : DirectedPair) : Curve × (ℕ → Curve) := (pr x j, out sm (sj j x))

theorem sj_mk (j : Bool) (z : Curve × Curve) : sj j (mk j z) = z := by cases j <;> rfl

theorem rec_aem {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) (sm : ℂ) : AEMeasurable (rec j sm) P := by
  have := hP.1
  have h := out_aem sm (P.map (sj j)) (good_sj hP j)
  exact (measurable_pr j).aemeasurable.prodMk (h.comp_measurable (measurable_sj j))

/-- The conditional law of the moving path as a kernel. -/
theorem moving_kernel {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) :
    ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ (∀ᵐ q ∂P.map fun x => pr x j, pairComponents (par p j) q (κ q)) ∧
      (∀ f : DirectedPair → ℝ≥0∞, AEMeasurable f P → (∀ᵐ q ∂P.map fun x => pr x j, AEMeasurable (fun Y => f (mk j (q, Y))) (κ q)) ∧
        ∫⁻ x, f x ∂P = ∫⁻ q, ∫⁻ Y, f (mk j (q, Y)) ∂κ q ∂P.map fun x => pr x j) ∧
      ∀ r : DirectedPair → Prop, (∀ᵐ x ∂P, r x) → ∀ᵐ q ∂P.map fun x => pr x j, ∀ᵐ Y ∂κ q, r (mk j (q, Y)) := by
  have := hP.1
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have hC : Conditional P (fun x => pr x j) (fun x => pr x (!j)) (pairComponents (par p j)) := by
    cases j
    · exact hP.2.2.1
    · exact hP.2.2.2
  obtain ⟨κ, hκ, h1, h2⟩ := disint hC
  exact ⟨κ, hκ, h1, fun f hf => lintegral_disint (measurable_pr j) (measurable_pr (!j)) (measurable_mk j) (fun x => by cases j <;> rfl) h2 hf,
    fun r hr => ae_disint (measurable_pr j) (measurable_pr (!j)) (measurable_mk j) (fun x => by cases j <;> rfl) h2 hr⟩

/-- **One held path**: on an event of the record the two experiments have the same mass. -/
theorem fibre_eq {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {q : Curve} (hS : Same q sm sh) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) {C : Set (ℕ → Curve)} (hC : MeasurableSet C) {B : Set Four} (hB : MeasurableSet B) :
    ∫⁻ Y, C.indicator 1 (out sm (q, Y)) * expLines p j n sm sh B (mk j (q, Y)) ∂M =
      ∫⁻ Y, C.indicator 1 (out sm (q, Y)) * fieldLines p j n sm sh B q ∂M := by
  obtain ⟨Y₀, hY₀, -⟩ := h.2.2.2.exists
  obtain ⟨h₁, h₂, hd⟩ := (same_iff hY₀).1 hS
  obtain ⟨m, e⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at e
  obtain ⟨mP, eP⟩ := field_eq hp j n hB h₁ h₂
  obtain ⟨mO, iO⟩ := out_indep h h₁
  have hobs : N78_Mlp.obs sm sh q = (fun X : Curve => (X, X)) ∘ fun Y => trv sm (q, Y) := funext fun Y => by
    have g := Classical.epsilon_spec (p := gapLensProp (heldLift q) sm) h₁
    have g' := Classical.epsilon_spec (p := gapLensProp (heldLift q) sh) h₂
    exact Prod.ext rfl (trav_dom hY₀ g.1 g'.1 g.2.1 g'.2.1 hd _).symm
  have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
  have i1 : IndepFun (fun Y => out sm (q, Y)) (N78_Mlp.obs sm sh q) M := by
    rw [hobs]; exact iO.comp measurable_id hdm
  have mI : Measurable (C.indicator (1 : (ℕ → Curve) → ℝ≥0∞)) := measurable_one.indicator hC
  rw [← e] at mP eP
  have i2 : IndepFun (fun Y => C.indicator (1 : (ℕ → Curve) → ℝ≥0∞) (out sm (q, Y))) (fun Y => PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y)) M :=
    i1.comp₀ mO m mI.aemeasurable mP
  calc ∫⁻ Y, C.indicator 1 (out sm (q, Y)) * expLines p j n sm sh B (mk j (q, Y)) ∂M
      = ∫⁻ Y, C.indicator 1 (out sm (q, Y)) * PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y) ∂M :=
        lintegral_congr_ae ((fibre_ae hp j n h₁ h₂ h).mono fun Y hY => by dsimp only; rw [hY B hB])
    _ = (∫⁻ Y, C.indicator 1 (out sm (q, Y)) ∂M) * ∫⁻ Y, PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y) ∂M :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (mI.comp_aemeasurable mO) (mP.comp_aemeasurable m) i2
    _ = (∫⁻ Y, C.indicator 1 (out sm (q, Y)) ∂M) * fieldLines p j n sm sh B q := by rw [← eP, lintegral_map' mP m]
    _ = _ := (lintegral_mul_const'' _ (mI.comp_aemeasurable mO)).symm

/-- `expLines` on the pairs with both points in one lens. -/
theorem exp_aem {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) {B : Set Four}
    (hB : MeasurableSet B) : AEMeasurable (expLines p j n sm sh B) (P.restrict {x | Same (pr x j) sm sh}) := by
  refine ((measStep p P hp hP j).2 n sm sh B hB).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro x ⟨l, h, h'⟩
  exact ⟨⟨l, h⟩, ⟨l, h'⟩⟩

/-- **`fieldLines` of the held path is a.e. measurable** on the pairs with both points in one lens. -/
theorem field_aem {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) {B : Set Four}
    (hB : MeasurableSet B) : AEMeasurable (fun x => fieldLines p j n sm sh B (pr x j)) (P.restrict {x | Same (pr x j) sm sh}) := by
  have := hP.1
  set S : Set DirectedPair := {x | Same (pr x j) sm sh} with hS
  have hN : NullMeasurableSet S P := null_same hP j sm sh
  have hf : AEMeasurable (S.indicator (expLines p j n sm sh B)) P := (aemeasurable_indicator_iff₀ hN).2 (exp_aem hp hP j n sm sh hB)
  obtain ⟨κ, hκ, h1, -, h2⟩ := moving_kernel hP j
  have mg : Measurable fun z : Curve × Curve => hf.mk _ (mk j z) := hf.measurable_mk.comp (measurable_mk j)
  have hN' : Measurable fun q => ∫⁻ Y, hf.mk _ (mk j (q, Y)) ∂κ q := mg.lintegral_kernel_prod_right'
  have e1 := h2 _ hf.ae_eq_mk
  have key : ∀ᵐ q ∂P.map fun x => pr x j, Same q sm sh → fieldLines p j n sm sh B q = ∫⁻ Y, hf.mk _ (mk j (q, Y)) ∂κ q := by
    filter_upwards [h1, e1] with q r1 r2 hq
    have h3 := fibre_eq hp j n hq r1 (C := univ) MeasurableSet.univ hB
    simp only [indicator_univ, Pi.one_apply, one_mul, lintegral_const, measure_univ, mul_one] at h3
    rw [← h3]
    refine lintegral_congr_ae (r2.mono fun Y hY => ?_)
    dsimp only
    rw [← hY, indicator_of_mem]
    show Same (pr (mk j (q, Y)) j) sm sh
    rw [(pr_mk j (q, Y)).1]; exact hq
  refine ⟨_, hN'.comp (measurable_pr j), ?_⟩
  filter_upwards [ae_restrict_mem₀ hN, ae_restrict_of_ae (ae_of_ae_map (measurable_pr j).aemeasurable key)] with x hx h3
  exact h3 hx

/-- **The two experiments agree on the events of the held path and the record.** -/
theorem rect_eq {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ)
    {W : Set (Curve × (ℕ → Curve))} (hW : MeasurableSet W) {B : Set Four} (hB : MeasurableSet B) :
    ∫⁻ x in rec j sm ⁻¹' W, expLines p j n sm sh B x ∂P.restrict {x | Same (pr x j) sm sh} =
      ∫⁻ x in rec j sm ⁻¹' W, fieldLines p j n sm sh B (pr x j) ∂P.restrict {x | Same (pr x j) sm sh} := by
  have := hP.1
  set S : Set DirectedPair := {x | Same (pr x j) sm sh} with hS
  have hN : NullMeasurableSet S P := null_same hP j sm sh
  have hR := rec_aem hP j sm
  have hWn : NullMeasurableSet (rec j sm ⁻¹' W) P := hR.nullMeasurableSet_preimage hW
  obtain ⟨κ, hκ, h1, h2, -⟩ := moving_kernel hP j
  have key : ∀ f : DirectedPair → ℝ≥0∞, AEMeasurable f (P.restrict S) → ∫⁻ x in rec j sm ⁻¹' W, f x ∂P.restrict S =
      ∫⁻ q, ∫⁻ Y, S.indicator (fun x => W.indicator 1 (rec j sm x) * f x) (mk j (q, Y)) ∂κ q ∂P.map fun x => pr x j := fun f hf => by
    have m1 : AEMeasurable (fun x => W.indicator (1 : Curve × (ℕ → Curve) → ℝ≥0∞) (rec j sm x) * f x) (P.restrict S) :=
      ((measurable_one.indicator hW).comp_aemeasurable (hR.mono_measure Measure.restrict_le_self)).mul hf
    rw [← (h2 _ ((aemeasurable_indicator_iff₀ hN).2 m1)).2, lintegral_indicator₀ hN,
      ← lintegral_indicator₀ (hWn.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr fun x => ?_
    by_cases hx : rec j sm x ∈ W
    · rw [indicator_of_mem (show x ∈ rec j sm ⁻¹' W from hx), indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (show x ∉ rec j sm ⁻¹' W from hx), indicator_of_notMem hx, zero_mul]
  rw [key _ (exp_aem hp hP j n sm sh hB), key _ (field_aem hp hP j n sm sh hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with q hq
  by_cases hs : Same q sm sh
  · have e1 : ∀ (f : DirectedPair → ℝ≥0∞) (Y : Curve), S.indicator (fun x => W.indicator 1 (rec j sm x) * f x) (mk j (q, Y)) =
        (Prod.mk q ⁻¹' W).indicator 1 (out sm (q, Y)) * f (mk j (q, Y)) := fun f Y => by
      rw [indicator_of_mem (show mk j (q, Y) ∈ S by show Same (pr (mk j (q, Y)) j) sm sh; rw [(pr_mk j (q, Y)).1]; exact hs)]
      have e2 : rec j sm (mk j (q, Y)) = (q, out sm (q, Y)) := by
        unfold rec; rw [(pr_mk j (q, Y)).1, sj_mk]
      rw [e2]; rfl
    simp only [e1]
    rw [fibre_eq hp j n hs hq (measurable_prodMk_left hW) hB]
    refine lintegral_congr fun Y => ?_
    rw [(pr_mk j (q, Y)).1]
  · have e1 : ∀ (f : DirectedPair → ℝ≥0∞) (Y : Curve), S.indicator f (mk j (q, Y)) = 0 := fun f Y => by
      have hn : mk j (q, Y) ∉ S := fun h => by
        have h : Same (pr (mk j (q, Y)) j) sm sh := h
        rw [(pr_mk j (q, Y)).1] at h; exact hs h
      exact indicator_of_notMem hn _
    simp only [e1]

/-- **The law of the experiment with the record.** -/
theorem law_one {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∃ Λ : Kernel DirectedPair Four, IsFiniteKernel Λ ∧
      (∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ B, MeasurableSet B → expLines p j n sm sh B x = Λ x B) ∧
      ∀ F : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable F →
        ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ t, F (rec j sm x, t) ∂Λ x ∂P ≤
          ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h, F (rec j sm x, two p j n sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P := by
  have := hP.1
  have := N56_3Fin.borel_curve
  have hpν : IsProbabilityMeasure ((movingWord p j).field p.q) := N7_1F.isProb_word _ _
  set S : Set DirectedPair := {x | Same (pr x j) sm sh} with hS
  have hN : NullMeasurableSet S P := null_same hP j sm sh
  obtain ⟨Λ, i1, h1⟩ := exp_kernel hp hP j n sm sh
  have h2 : ∀ᵐ x ∂P.restrict S, AEMeasurable (two p j n sm sh (pr x j)) ((movingWord p j).field p.q) ∧
      ∀ B, MeasurableSet B → fieldLines p j n sm sh B (pr x j) =
        (((movingWord p j).field p.q).restrict (Cond p j n sm sh (pr x j))).map (two p j n sm sh (pr x j)) B := by
    filter_upwards [ae_restrict_mem₀ hN, ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x hx hG
    obtain ⟨a1, a2, a3⟩ := (same_iff (show orderedLifts (heldLift (pr x j)) _ _ from hG)).1 hx
    exact field_law hp j n a1 a2 a3
  obtain ⟨Θ, i2, h3⟩ := kernel_of_sets (T := Four) (μ := P.restrict S) (e := fun B x => fieldLines p j n sm sh B (pr x j))
    (fun B hB => field_aem hp hP j n sm sh hB) (h2.mono fun x hx => ⟨_, by
      rw [Measure.map_apply_of_aemeasurable (hx.1.mono_measure Measure.restrict_le_self) MeasurableSet.univ]
      exact (Measure.restrict_le_self _).trans prob_le_one, hx.2⟩)
  refine ⟨Λ, i1, h1, fun F hF => ?_⟩
  rw [rect_lintegral (κ := Λ) (η := Θ) ((rec_aem hP j sm).mono_measure Measure.restrict_le_self) (fun W B hW hB => ?_) hF]
  · refine lintegral_mono_ae ?_
    filter_upwards [h2, h3] with x a1 a2
    have e : Θ x = (((movingWord p j).field p.q).restrict (Cond p j n sm sh (pr x j))).map (two p j n sm sh (pr x j)) :=
      Measure.ext fun B hB => (a2 B hB).symm.trans (a1.2 B hB)
    rw [e, lintegral_map' (f := fun t => F (rec j sm x, t)) (hF.comp measurable_prodMk_left).aemeasurable (a1.1.mono_measure Measure.restrict_le_self)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  · refine Eq.trans ?_ ((rect_eq hp hP j n sm sh hW hB).trans ?_)
    · exact lintegral_congr_ae (ae_restrict_of_ae (h1.mono fun x hx => (hx B hB).symm))
    · exact lintegral_congr_ae (ae_restrict_of_ae (h3.mono fun x hx => hx B hB))

end IGBlueprint.Lib.N78_Mxv
