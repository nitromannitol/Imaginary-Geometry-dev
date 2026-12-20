import IGBlueprint.Lib.N21_3TestMean
import IGBlueprint.Lib.N21_1DiskJointStop
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair

/-- A standard Borel variable whose events are determined by a completed
record has a Borel version as a function of the record. -/
theorem factor_known {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω→H} {M : Ω→Y}
    (hF : AEMeasurable F P) (hM : AEMeasurable M P)
    (hKnown : ∀ B : Set Y,MeasurableSet B → Known P (readSigma P F) (M ⁻¹' B)) :
    ∃ b : H→Y,Measurable b ∧ M=ᵐ[P] b ∘ F := by
  let F' := hF.mk F
  let M' := hM.mk M
  have hEq : readSigma P F=readSigma P F' := disk_readSigma_congr hF.ae_eq_mk
  have hRead : Measurable[readSigma P F'] M' := by
    intro B hB
    have hh : Known P (readSigma P F') (M' ⁻¹' B) := by
      rw [←hEq]
      refine known_congr (hKnown B hB) ?_
      filter_upwards [hM.ae_eq_mk] with x hx
      change M x=M' x at hx
      change M' x∈B ↔ M x∈B
      rw [←hx]
    have hB' := hM.measurable_mk hB
    have hh' := hh
    obtain ⟨A,hA,he⟩ := hh'
    exact MeasurableSpace.measurableSet_generateFrom ⟨hB',known_congr (known_of_readSigma P F' hA) he⟩
  let f := embeddingReal Y
  have hf := measurableEmbedding_embeddingReal Y
  let g := Real.arctan ∘ f ∘ M'
  have hgm : Measurable g := Real.continuous_arctan.measurable.comp (hf.measurable.comp hM.measurable_mk)
  have hgr : Measurable[readSigma P F'] g := Real.continuous_arctan.measurable.comp (hf.measurable.comp hRead)
  have hgi : Integrable g P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable Real.pi (ae_of_all _ fun x=>?_)
    change ‖Real.arctan (f (M' x))‖≤Real.pi
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two (f (M' x)),Real.neg_pi_div_two_lt_arctan (f (M' x)),Real.pi_pos]
  obtain ⟨c,hcm,hc⟩ := exists_record_condExp hF.measurable_mk hgi
  have hgc : g=ᵐ[P] c ∘ F' := by
    rw [condExp_of_stronglyMeasurable (readSigma_le P F') hgr.stronglyMeasurable hgi] at hc
    exact hc
  let b := hf.invFun ∘ Real.tan ∘ c
  have htan : Measurable Real.tan := by
    rw [show Real.tan=fun x=>Real.sin x/Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨b,hf.measurable_invFun.comp (htan.comp hcm),?_⟩
  filter_upwards [hM.ae_eq_mk,hF.ae_eq_mk,hgc] with x hx hy hz
  change M x=hf.invFun (Real.tan (c (F x)))
  rw [hy,show c (F' x)=Real.arctan (f (M' x)) from hz.symm,Real.tan_arctan,hf.leftInverse_invFun]
  exact hx

end IGBlueprint.Lib.N22_1
