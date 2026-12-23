import IGBlueprint.Lib.N62_6FinQCSpc
import IGBlueprint.Lib.N62_6FinHel
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N63_6FinCar
import IGBlueprint.Lib.N48_3FinCelSlc
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N7_3FinNst
import IGBlueprint.Lib.N77_3FinBare
import IGBlueprint.Lib.N9_3FinStages

/-!
# Node 62.6, `CopiesStep`: held stages from a conditional law

`held_of_given`: a field whose conditional law given the record is the law of a word read from the record is the field of a held stage. `ae_samp`: the sampled stage
has the path of the graph and lives for ever. `given_mix`: a conditional law on an event of the record, with an independent field elsewhere. `exists_kernel`: the
conditional law of the layer `i` given the record of a regular landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Open62_5 trn)
open IGBlueprint.Lib.N63_6Fin (lyr chd)

/-! ### Held stages -/

/-- The stage with the word `w r`, the field `g`, the number `e r` and the probes `q r`. -/
def heldG (k : ℝ) (e : Rec → ℝ) (q : Rec → ℕ → ℝ) (w : Rec → Word) (r : Rec) (g : HField) : HeldStage :=
  ⟨w r, fun n => n.casesOn (e r) (q r), g, sampleStage (k, w r, g)⟩

theorem held_of_given {k : ℝ} (hk : flowing k) {T : Type} [MeasurableSpace T] {M : Measure T} [IsProbabilityMeasure M] {ρ : T → Rec} (hρ : Measurable ρ)
    {γ : T → HField} {κ : Rec → Measure HField} (hG : Given M ρ γ κ) {w : Rec → Word} (hw : Measurable w) (hwr : ∀ r, (w r).ready)
    (hκ : ∀ᵐ r ∂M.map ρ, κ r = (w r).field k) {e : Rec → ℝ} (he : MeasurableEmbedding e) {q : Rec → ℕ → ℝ} (hq : Measurable q) :
    heldLaw k M fun x => heldG k e q w (ρ x) (γ x) := by
  have hne : Nonempty HField := ⟨0⟩
  let T₂ : Rec × HField → Stage × HField := fun p => (sampleStage (k, w p.1, p.2), p.2)
  have hT : Measurable T₂ := (N42_1Fin.sampler.1.comp (measurable_const.prodMk ((hw.comp measurable_fst).prodMk measurable_snd))).prodMk measurable_snd
  have hG2 := N14_1.given_dependent_output hρ hG hT
  let pr : Rec → ℕ → ℝ := fun r n => n.casesOn (e r) (q r)
  have hpr : Measurable pr := measurable_pi_iff.2 fun n => by
    cases n with
    | zero => exact he.measurable
    | succ n => exact (measurable_pi_apply n).comp hq
  let g : Rec → Word × (ℕ → ℝ) := fun r => (w r, pr r)
  have hg : Measurable g := hw.prodMk hpr
  have hgi : Function.Injective g := fun r r' h => he.injective (congrFun (congrArg Prod.snd h) 0)
  have hge : MeasurableEmbedding g := hg.measurableEmbedding hgi
  let K' : Word × (ℕ → ℝ) → Measure (Stage × HField) := fun b => (κ (Function.invFun g b)).map fun y => T₂ (Function.invFun g b, y)
  have hK : ∀ r, (κ r).map (fun y => T₂ (r, y)) = K' (g r) := fun r => by
    show _ = (κ (Function.invFun g (g r))).map fun y => T₂ (Function.invFun g (g r), y)
    rw [Function.leftInverse_invFun hgi r]
  refine ⟨K', given_code hG2 hge fun r => (hK r).symm, ?_⟩
  have e1 : M.map (fun x => ((heldG k e q w (ρ x) (γ x)).w, (heldG k e q w (ρ x) (γ x)).probes)) = (M.map ρ).map g := by
    rw [Measure.map_map hg hρ]; rfl
  rw [e1, hge.ae_map_iff]
  filter_upwards [hκ] with r hr
  refine ⟨hwr r, ?_⟩
  rw [← hK r, hr]
  exact Measure.absolutelyContinuous_of_eq (N40_1Fin.sample_law hk (hwr r))

/-! ### The sampled stage -/

/-- The samples whose stage has the given path and lives for ever. -/
def Samp (k : ℝ) : Set ((Word × ℝ) × (Curve × HField)) :=
  {x | (sampleStage (k, x.1.1, x.2.2)).life = ⊤ ∧ sampleStage (k, x.1.1, x.2.2) ∈ PathMeasurable.good ∧
    Curve.ofRaw (PathMeasurable.raw (sampleStage (k, x.1.1, x.2.2))) = x.2.1}

theorem Samp.path {k : ℝ} {x : (Word × ℝ) × (Curve × HField)} (h : x ∈ Samp k) : (sampleStage (k, x.1.1, x.2.2)).path = x.2.1 := by
  rw [PathMeasurable.path_eq_raw h.2.1]; exact h.2.2

theorem meas_samp (k : ℝ) : MeasurableSet (Samp k) := by
  have h1 : Measurable fun x : (Word × ℝ) × (Curve × HField) => sampleStage (k, x.1.1, x.2.2) :=
    N42_1Fin.sampler.1.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  exact (measurableSet_eq_fun (PathMeasurable.measurable_life.comp h1) measurable_const).inter ((h1 PathMeasurable.measurableSet_good).inter
    (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h1) (measurable_fst.comp measurable_snd)))

theorem ae_samp {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (r : ℝ) : ∀ᵐ x ∂paired k w, ((w, r), x) ∈ Samp k := by
  have hr : w.ready := N5_2.ready_of_legal hw
  have hm : MeasurableSet {x : Curve × HField | ((w, r), x) ∈ Samp k} := (measurable_const.prodMk measurable_id) (meas_samp k)
  rw [paired, ae_map_iff (N4_1.aemeasurable_pathPair hk.1 hw.1) hm]
  have h1 : ∀ᵐ a ∂coupled k w, a.1.life = ⊤ ∧ a.1 ∈ PathMeasurable.good := by
    have h2 : ∀ᵐ a ∂stageLaw k w, a.life = ⊤ ∧ a ∈ PathMeasurable.good := by
      refine (N6_3.ae_life_legal hk.1 hw).and ?_
      obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
      have hlaw : e.law.map X = stageLaw k w := hlaw
      rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ PathMeasurable.good) hXa PathMeasurable.measurableSet_good]
      filter_upwards [hae] with ω h using PathMeasurable.good_of_generated h.2
    rw [← N15_6.coupled_fst hk.1 hw.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  filter_upwards [h1, N42_1Fin.sampler.2 k ⟨hk.1, hk.2.le⟩ _ hr] with p h2 h3
  have h3 : sampleStage (k, w, p.2) = p.1 := h3
  refine ⟨?_, ?_, ?_⟩
  · show (sampleStage (k, w, p.2)).life = ⊤; rw [h3]; exact h2.1
  · show sampleStage (k, w, p.2) ∈ _; rw [h3]; exact h2.2
  · show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, p.2))) = p.1.path
    rw [h3]; exact (PathMeasurable.path_eq_raw h2.2).symm

/-! ### An independent field off an event -/

theorem given_mix {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M] {ρ : Ω → Rec} (hρ : Measurable ρ) {E : Set Rec}
    (hE : MeasurableSet E) {f g : Ω → HField} {κ : Kernel Rec HField} [IsMarkovKernel κ] {ν : Measure HField} [IsProbabilityMeasure ν]
    (h1 : Given (M.restrict (ρ ⁻¹' E)) ρ f κ) (h2 : Given M ρ g fun _ => ν) [DecidablePred (· ∈ E)] :
    Given M ρ (fun ω => if ρ ω ∈ E then f ω else g ω) fun r => if r ∈ E then κ r else ν := by
  have hm : Measurable fun r => if r ∈ E then κ r else ν := Measurable.ite hE κ.measurable measurable_const
  have hp : ∀ r, IsProbabilityMeasure (if r ∈ E then κ r else ν) := fun r => by split_ifs <;> infer_instance
  have hEm : MeasurableSet (ρ ⁻¹' E) := hρ hE
  have a1 : Given (M.restrict (ρ ⁻¹' E)) ρ (fun ω => if ρ ω ∈ E then f ω else g ω) fun r => if r ∈ E then κ r else ν := by
    refine N7_3Fin.given_congr (RMk.given_congr h1 (ae_eq_refl _) ?_) ?_
    · exact (ae_restrict_iff' hEm).2 (ae_of_all _ fun ω hω => (ite_eq_left hω).symm)
    · rw [← Measure.restrict_map hρ hE]
      exact (ae_restrict_iff' hE).2 (ae_of_all _ fun r hr => (ite_eq_left hr).symm)
  have a2 : Given (M.restrict (ρ ⁻¹' E)ᶜ) ρ (fun ω => if ρ ω ∈ E then f ω else g ω) fun r => if r ∈ E then κ r else ν := by
    refine N7_3Fin.given_congr (RMk.given_congr (given_on h2 hE.compl) (ae_eq_refl _) ?_) ?_
    · exact (ae_restrict_iff' hEm.compl).2 (ae_of_all _ fun ω hω => (ite_eq_right hω).symm)
    · rw [← preimage_compl, ← Measure.restrict_map hρ hE.compl]
      exact (ae_restrict_iff' hE.compl).2 (ae_of_all _ fun r hr => (ite_eq_right hr).symm)
  have := N48_3Fin.given_add hm hp a1 a2
  rwa [Measure.restrict_add_restrict_compl hEm] at this

/-- The independent field. -/
theorem given_snd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure HField} [IsProbabilityMeasure ν] {ρ : Ω → Rec}
    (hρ : Measurable ρ) : Given (P.prod ν) (fun x => ρ x.1) Prod.snd fun _ => ν := by
  refine ⟨(hρ.comp measurable_fst).aemeasurable, measurable_snd.aemeasurable, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have e1 : {x : Ω × HField | ρ x.1 ∈ A ∧ x.2 ∈ B} = (ρ ⁻¹' A) ×ˢ B := rfl
  have e2 : (fun x : Ω × HField => ρ x.1) ⁻¹' A = (ρ ⁻¹' A) ×ˢ univ := by ext x; simp
  rw [e1, Measure.prod_prod, setLIntegral_const, e2, Measure.prod_prod, measure_univ, mul_one, mul_comm]

end IGBlueprint.Lib.N62_6Fin.QC
