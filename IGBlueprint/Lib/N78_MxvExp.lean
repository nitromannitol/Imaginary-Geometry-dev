import IGBlueprint.Lib.N78_MxvOut

/-!
# Node 78.1, `WorldStep`: the two experiments of `OneField` as kernels

`exp_kernel`: the set function `expLines` is one kernel for almost every pair with both log points in one lens. `fibre_ae`: for one held path `expLines` is the
integrand `PsiQ` of the two traversals. `two`, `Cond`, `field_law`: `fieldLines` is the law of `two` on the event `Cond` of the sides.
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

/-- The four curves: the traversal, the two seed lines in the plane, the traversal. -/
abbrev Four := Curve × Curve × Curve × Curve

/-- An a.e. measurable function on a composition is so on almost every fibre. -/
theorem aem_fibre {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {μ : Measure X} [SFinite μ] {κ : Kernel X Y}
    [IsSFiniteKernel κ] {f : X × Y → T} (hf : AEMeasurable f (μ ⊗ₘ κ)) : ∀ᵐ x ∂μ, AEMeasurable (fun y => f (x, y)) (κ x) :=
  (Measure.ae_ae_of_ae_compProd hf.ae_eq_mk).mono fun _ hx => ⟨_, hf.measurable_mk.comp measurable_prodMk_left, hx⟩

/-- **`expLines` is a measure for almost every pair.** -/
theorem exp_measure {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∀ᵐ x ∂P, ∃ L : Measure Four, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → expLines p j n sm sh B x = L B := by
  have := hP.1
  have hQ : IsProbabilityMeasure (P.map (sj j)) := (Measure.isProbabilityMeasure_map_iff (measurable_sj j).aemeasurable).2 inferInstance
  have hG := good_sj hP j
  obtain ⟨κ₁, i₁, l₁, m₁⟩ := Sid.side_kernel hp hG n sm (flag j n) (!j)
  obtain ⟨κ₂, i₂, l₂, m₂⟩ := Sid.side_kernel hp hG (!n) sh (flag j (!n)) j
  have e₁ := (Sid.seedMeasurable _ hG n sm).1
  have e₂ := (Sid.seedMeasurable _ hG (!n) sh).1
  have h1 := (ae_restrict_iff'₀ e₁).1 (l₁.and (aem_fibre m₁))
  have h2 := (ae_restrict_iff'₀ e₂).1 (l₂.and (aem_fibre m₂))
  have h3 : ∀ᵐ y ∂P.map (sj j), ∃ L : Measure Four, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → expo p j n sm sh B y = L B := by
    filter_upwards [h1, h2] with y a₁ a₂
    by_cases hE : (∃ l, Sid.lensProp n y sm l) ∧ (∃ l, Sid.lensProp (!n) y sh l)
    · obtain ⟨b₁, c₁⟩ := a₁ hE.1
      obtain ⟨b₂, c₂⟩ := a₂ hE.2
      let T : Ray × Ray → Four := fun γ => ((gapLens (liftA y) sm).traversal (liftB y).packedLine, Sid.img n sm (y, γ.1), Sid.img (!n) sh (y, γ.2),
        (gapLens (liftA y) sh).traversal (liftB y).packedLine)
      have hT : AEMeasurable T ((κ₁ y).prod (κ₂ y)) := aemeasurable_const.prodMk (c₁.comp_fst.prodMk (c₂.comp_snd.prodMk aemeasurable_const))
      refine ⟨((κ₁ y).prod (κ₂ y)).map T, ?_, fun B hB => ?_⟩
      · exact (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance |>.measure_univ.le
      · rw [Measure.map_apply_of_aemeasurable hT hB]
        unfold expo
        rw [ite_eq_left hE, ← b₁, ← b₂]
        rfl
    · exact ⟨0, by simp, fun B _ => by unfold expo; rw [ite_eq_right hE]; rfl⟩
  exact ae_of_ae_map (measurable_sj j).aemeasurable h3

/-- **`expLines` is a kernel.** -/
theorem exp_kernel {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∃ Λ : Kernel DirectedPair Four, IsFiniteKernel Λ ∧ ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ B, MeasurableSet B → expLines p j n sm sh B x = Λ x B := by
  have := N56_3Fin.borel_curve
  refine kernel_of_sets (fun B hB => ?_) (ae_restrict_of_ae (exp_measure hp hP j n sm sh))
  refine ((measStep p P hp hP j).2 n sm sh B hB).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro x ⟨l, h, h'⟩
  exact ⟨⟨l, h⟩, ⟨l, h'⟩⟩

/-- **`expLines` for one held path**, as the integrand over the traversals. -/
theorem fibre_ae {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ}
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) :
    ∀ᵐ Y ∂M, ∀ B, MeasurableSet B → expLines p j n sm sh B (mk j (q, Y)) = PsiQ p j n sm sh B q (N78_Mlp.obs sm sh q Y) := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  obtain ⟨m, e⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at e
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
  rw [← e] at htr
  filter_upwards [hae, ae_of_ae_map m htr] with Y hY t B hB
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

/-- The four curves drawn from one field. -/
def two (p : PairParameters) (j n : Bool) (sm sh : ℂ) (q : Curve) (h : HField) : Four :=
  (graphPath p.q (movingWord p j) h, (stp p.q (movingWord p j) 0 (gapSeed (heldLift q) sm) h).map (atInfinity (gapLens (heldLift q) sm).project),
    (stp p.q (movingWord p j) (turn p j (flag j (!n))) (gapSeed (heldLift q) sh) h).map (atInfinity (gapLens (heldLift q) sh).project),
    graphPath p.q (movingWord p j) h)

/-- The sides of the two seeds. -/
def Cond (p : PairParameters) (j n : Bool) (sm sh : ℂ) (q : Curve) : Set HField :=
  {h | (onRight (graphPath p.q (movingWord p j) h) (gapSeed (heldLift q) sm) ↔ n = true) ∧
    (onRight (graphPath p.q (movingWord p j) h) (gapSeed (heldLift q) sh) ↔ n = false)}

/-- **`fieldLines` as a law.** -/
theorem field_law {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ} {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l)
    (h₂ : ∃ l, gapLensProp (heldLift q) sh l) (hd : (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom) :
    AEMeasurable (two p j n sm sh q) ((movingWord p j).field p.q) ∧
      ∀ B, MeasurableSet B → fieldLines p j n sm sh B q = (((movingWord p j).field p.q).restrict (Cond p j n sm sh q)).map (two p j n sm sh q) B := by
  obtain ⟨g₁, z₁, -⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, -⟩ := gap_spec h₂
  have hk : flowing p.q := hp.1
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord (q := p.q) ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
  have hT : AEMeasurable (two p j n sm sh q) ((movingWord p j).field p.q) :=
    hGm.aemeasurable.prodMk ((aem_stp hk hGm z₁ g₁.1.1.2.2.1).prodMk ((aem_stp hk hGm z₂ g₂.1.1.2.2.1).prodMk hGm.aemeasurable))
  have side : ∀ {z : ℂ}, z ∈ H → ∀ s : Bool, MeasurableSet {X : Curve | onRight X z ↔ s = true} := fun {z} hz s => by
    have h1 := (isOpen_right hz).measurableSet
    cases s
    · convert h1.compl using 1
      ext X; simp
    · convert h1 using 1
      ext X; simp
  have hC : MeasurableSet (Cond p j n sm sh q) := by
    have h2 := (hGm (side z₁ n)).inter (hGm (side z₂ (!n)))
    convert h2 using 1
    ext h; cases n <;> simp [Cond]
  refine ⟨hT, fun B hB => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hT.mono_measure Measure.restrict_le_self) hB, Measure.restrict_apply₀' hC.nullMeasurableSet]
  unfold fieldLines
  dsimp only
  rw [ite_eq_left hd]
  have hdm : Measurable fun h : HField => (h, h) := measurable_id.prodMk measurable_id
  have he : MeasurableEmbedding fun h : HField => (h, h) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
  rw [he.map_apply]
  refine congrArg _ (Set.ext fun h => ?_)
  exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩

end IGBlueprint.Lib.N78_Mxv
