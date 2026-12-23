import IGBlueprint.Lib.N78_MofImg
import IGBlueprint.Lib.N78_MofGap
import IGBlueprint.Lib.N78_MofTop

/-!
# Node 78.1, `OneField`: the experiment is measurable in the pair, and the theorem

`rays_aem`: the mass of an event of two rays with kernel laws is a.e. measurable. `expo_aem`: this for `expLines`. `measStep`, and
**`oneField : OneField`**.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] curveTopology

/-- The mass of an event of two rays, drawn by kernels, is a.e. measurable in the base point. -/
theorem rays_aem {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {κ₁ κ₂ : Kernel X Ray} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {I₁ I₂ : X × Ray → Curve} {T₁ T₂ : X → Curve} (h₁ : AEMeasurable I₁ (μ ⊗ₘ κ₁)) (h₂ : AEMeasurable I₂ (μ ⊗ₘ κ₂))
    (t₁ : AEMeasurable T₁ μ) (t₂ : AEMeasurable T₂ μ) {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B) :
    AEMeasurable (fun x => ((κ₁ x).prod (κ₂ x)) {γ | (T₁ x, I₁ (x, γ.1), I₂ (x, γ.2), T₂ x) ∈ B}) μ := by
  have hD : MeasurableSet {q : X × (Ray × Ray) | (t₁.mk T₁ q.1, h₁.mk I₁ (q.1, q.2.1), h₂.mk I₂ (q.1, q.2.2), t₂.mk T₂ q.1) ∈ B} :=
    ((t₁.measurable_mk.comp measurable_fst).prodMk ((h₁.measurable_mk.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((h₂.measurable_mk.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk (t₂.measurable_mk.comp measurable_fst)))) hB
  refine ⟨_, Kernel.measurable_kernel_prodMk_left (κ := κ₁ ×ₖ κ₂) hD, ?_⟩
  filter_upwards [t₁.ae_eq_mk, t₂.ae_eq_mk, Measure.ae_ae_of_ae_compProd h₁.ae_eq_mk, Measure.ae_ae_of_ae_compProd h₂.ae_eq_mk] with x a b c d
  rw [Kernel.prod_apply]
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae c, Measure.quasiMeasurePreserving_snd.ae d] with γ c d
  refine propext ?_
  show (T₁ x, I₁ (x, γ.1), I₂ (x, γ.2), T₂ x) ∈ B ↔ (t₁.mk T₁ x, h₁.mk I₁ (x, γ.1), h₂.mk I₂ (x, γ.2), t₂.mk T₂ x) ∈ B
  rw [a, b, c, d]

/-- `expLines` with the held curve in the first place. -/
def expo (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (x : DirectedPair) : ℝ≥0∞ :=
  if (∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l) then
    ((sideRayLaw p (flag j n) (!j) (Sid.chartSeed n x sm)).prod (sideRayLaw p (flag j (!n)) j (Sid.chartSeed (!n) x sh)))
      {γ | ((gapLens (liftA x) sm).traversal (liftB x).packedLine, Sid.img n sm (x, γ.1), Sid.img (!n) sh (x, γ.2),
        (gapLens (liftA x) sh).traversal (liftB x).packedLine) ∈ B}
  else 0

theorem expo_eq (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (x : DirectedPair) :
    expLines p j n sm sh B x = expo p j n sm sh B (pr x j, pr x (!j)) := rfl

/-- **The experiment is a.e. measurable where both lenses of the gap exist.** -/
theorem expo_aem {p : PairParameters} (hp : p.good) {Q : Measure DirectedPair} [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, SeedM.Good x)
    (j n : Bool) (sm sh : ℂ) {B : Set (Curve × Curve × Curve × Curve)} (hB : MeasurableSet B) :
    AEMeasurable (expo p j n sm sh B) (Q.restrict {x | x.1 ∈ Hel sm ∧ x.1 ∈ Hel sh}) := by
  set S : Set DirectedPair := {x | x.1 ∈ Hel sm ∧ x.1 ∈ Hel sh} with hS
  obtain ⟨κ₁, i₁, l₁, m₁⟩ := Sid.side_kernel hp hQ n sm (flag j n) (!j)
  obtain ⟨κ₂, i₂, l₂, m₂⟩ := Sid.side_kernel hp hQ (!n) sh (flag j (!n)) j
  have e₁ := (Sid.seedMeasurable Q hQ n sm).1
  have e₂ := (Sid.seedMeasurable Q hQ (!n) sh).1
  have t₁ := Gp.gap_aem sm Q hQ
  have t₂ := Gp.gap_aem sh Q hQ
  set E₁ : Set DirectedPair := {x | ∃ l, Sid.lensProp n x sm l} with hE₁
  set E₂ : Set DirectedPair := {x | ∃ l, Sid.lensProp (!n) x sh l} with hE₂
  have hE : NullMeasurableSet (E₁ ∩ E₂) (Q.restrict S) := (e₁.inter e₂).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hr : (Q.restrict S).restrict (E₁ ∩ E₂) = Q.restrict ((E₁ ∩ E₂) ∩ S) := Measure.restrict_restrict₀ hE
  set μ := (Q.restrict S).restrict (E₁ ∩ E₂) with hμ
  have a₁ : μ ≤ Q.restrict E₁ := hr ▸ Measure.restrict_mono (fun x hx => hx.1.1) le_rfl
  have a₂ : μ ≤ Q.restrict E₂ := hr ▸ Measure.restrict_mono (fun x hx => hx.1.2) le_rfl
  have b₁ : μ ≤ Q.restrict {x | ∃ l, gapLensProp (liftA x) sm l} := hr ▸ Measure.restrict_mono (fun x hx => hx.2.1) le_rfl
  have b₂ : μ ≤ Q.restrict {x | ∃ l, gapLensProp (liftA x) sh l} := hr ▸ Measure.restrict_mono (fun x hx => hx.2.2) le_rfl
  have key := rays_aem (μ := μ) (κ₁ := κ₁) (κ₂ := κ₂) (m₁.mono_ac (a₁.absolutelyContinuous.compProd_left _))
    (m₂.mono_ac (a₂.absolutelyContinuous.compProd_left _)) (t₁.mono_measure b₁) (t₂.mono_measure b₂) hB
  have h : AEMeasurable (expo p j n sm sh B) μ := by
    refine key.congr ?_
    filter_upwards [ae_restrict_mem₀ hE, ae_mono a₁ l₁, ae_mono a₂ l₂] with x hx c₁ c₂
    unfold expo
    rw [ite_eq_left (show (∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l) from hx), c₁, c₂]
  refine ((aemeasurable_indicator_iff₀ hE).2 h).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ E₁ ∩ E₂
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    exact (ite_eq_right (show ¬((∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l)) from hx)).symm

/-- **The measurability in `OneField`.** -/
theorem measStep : MeasStep := by
  intro p P hp hP j
  have := hP.1
  cases j
  · have hG := SeedM.ae_good p P hP
    exact ⟨fun s => Gp.null_hel s P hG, fun n sm sh B hB => expo_aem hp hG false n sm sh hB⟩
  · set sw : DirectedPair → DirectedPair := fun x => (x.2, x.1) with hsw
    have hm : Measurable sw := measurable_snd.prodMk measurable_fst
    have he : MeasurableEmbedding sw := (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding
    have hQ : IsProbabilityMeasure (P.map sw) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have hG : ∀ᵐ x ∂P.map sw, SeedM.Good x := he.ae_map_iff.2 (Msc.ae_good_swap p P hP)
    refine ⟨fun s => ?_, fun n sm sh B hB => ?_⟩
    · have h := Gp.null_hel s (P.map sw) hG
      rw [Measure.map_map measurable_fst hm] at h
      exact h
    · have h := expo_aem hp hG true n sm sh hB
      rw [he.restrict_map] at h
      exact h.comp_measurable hm

/-- **`OneField` of node 78.1.** -/
theorem oneField : OneField := oneField_of_meas measStep

end IGBlueprint.Lib.N78_Mof
