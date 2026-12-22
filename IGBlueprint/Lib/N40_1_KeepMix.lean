import IGBlueprint.Lib.N40_1_KeepActual
import IGBlueprint.Lib.N40_1_KeepSection
import IGBlueprint.Lib.N42_1RestrictedMix
import IGBlueprint.Lib.N1_1Cond

/-! One retained switch preserves the conditional word law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem KeepMix {k : ℝ} (hk : flowing k) (i : Switch) (hi : OwnTest.valid i.2) {Ω : Type}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (d : Ω → SwitchState)
    (hl : ∀ᵐ x ∂Q, (d x).done = false)
    (hg : Given Q (fun x => obs40 (d x)) (fun x => (input40 k (d x)).2)
      (fun r => r.2.1.field k)) :
    let A := {x | (d x).available k i}
    let e := fun x => SwitchState.step k (d x) i
    NullMeasurableSet A Q ∧
      Given (Q.restrict A) (fun x => obs40 (e x)) (fun x => (input40 k (e x)).2)
        (fun r => r.2.1.field k) := by
  intro A e
  obtain ⟨-,-,hkeep,hnext,hact⟩ := KeepRead k i hi
  obtain ⟨hgm,hgood⟩ := GoodTurn hk i hi
  let Z : Ω → Obs40 × HField := fun x => input40 k (d x)
  have hZ : AEMeasurable Z Q := hg.1.prodMk hg.2.1
  obtain ⟨κ,hκ,hκK,hpair⟩ := N1_1.map_pair_eq_compProd hg
  letI := hκ
  let μ := Q.map (fun x => obs40 (d x))
  have hPair : Q.map Z = μ ⊗ₘ κ := hpair
  have hGood : ∀ᵐ x ∂Q, Good40 k i.1 (Z x) :=
    N1_1.ae_of_given hg hgm (ae_of_all _ hgood)
  have hact' : ∀ᵐ x ∂Q, ((d x).available k i ↔ Z x ∈ keep40 k i) ∧
      ((d x).available k i → input40 k (e x) = (next40 k i (Z x),active40 k i (Z x))) := by
    filter_upwards [hl,hGood] with x hx hxg
    exact KeepActual i (d x) hx hxg
  have hAZ : A =ᵐ[Q] Z ⁻¹' keep40 k i := by
    filter_upwards [hact'] with x hx
    exact propext hx.1
  have hA : NullMeasurableSet A Q := (hZ.nullMeasurableSet_preimage hkeep).congr hAZ.symm
  refine ⟨hA,?_⟩
  let K : Kernel Obs40 HField := ⟨fun r => r.2.1.field k,
    (N7_3Base.measurable_word_field k hk.1).comp measurable_snd.fst⟩
  letI : IsMarkovKernel K := ⟨fun r => N7_3Base.isProbabilityMeasure_word_field hk.1 r.2.1⟩
  have hmix : Given ((μ ⊗ₘ κ).restrict (keep40 k i)) (next40 k i) (active40 k i) K := by
    apply N42_1RestrictedMix.given_branch_mix hkeep hnext hact K
    filter_upwards [hκK] with r hr
    rw [show κ r = r.2.1.field k from hr]
    exact (KeepSection hk i hi r K (fun _ _ => rfl)).1
  have hres : (Q.restrict A).map Z = (μ ⊗ₘ κ).restrict (keep40 k i) := by
    rw [Measure.restrict_congr_set hAZ,← hPair,
      Measure.restrict_map_of_aemeasurable hZ hkeep]
  have hpull := N21_2.given_pullback (P := Q.restrict A) (U := Z) hZ.restrict K (hres ▸ hmix)
  have hae : ∀ᵐ x ∂Q.restrict A,
      input40 k (e x) = (next40 k i (Z x),active40 k i (Z x)) := by
    filter_upwards [ae_restrict_mem₀ hA,ae_restrict_of_ae hact'] with x hx h
    exact h.2 hx
  apply RMk.given_congr hpull
  · exact hae.mono fun x hx => (congrArg Prod.fst hx).symm
  · exact hae.mono fun x hx => (congrArg Prod.snd hx).symm

end IGBlueprint.Lib.N40_1
