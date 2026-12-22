import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N8_2CutMeas

/-!
# Node 8.3, piece P2: two couplings with a common middle law are glued

Stages are replaced by their codes, which live in a standard Borel space, and the two couplings are
disintegrated over the code of the common walk.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib

/-- A generated stage is recovered from its code. -/
theorem decode_code_of_gen {a : Stage} (ha : a ∈ N4_6Gen.Gen) : N2_3.decode (N2_3.code a) = a :=
  N2_3.decode_code ⟨⟨ha.1.1.1, ha.1.1.2.1⟩, ha.1.1.2.2, fun n k => by rw [← ha.2.2]⟩

theorem glueStage (k : ℝ) (hk : 0 < k) (w₁ w₂ w₃ : Word) (h₁ : w₁.ordered) (h₂ : w₂.ordered)
    (h₃ : w₃.ordered) (J₁ J₂ : Measure (Stage × Stage))
    (c₁ : Coupling J₁ (stageLaw k w₁) (stageLaw k w₂))
    (c₂ : Coupling J₂ (stageLaw k w₂) (stageLaw k w₃)) :
    ∃ T : Measure (Stage × Stage × Stage),
      T.map (fun x => (x.1, x.2.1)) = J₁ ∧ T.map (fun x => (x.2.1, x.2.2)) = J₂ := by
  haveI : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
  haveI : Nonempty N2_3.StageCode := ⟨(0, fun _ => 0, fun _ _ => 0, fun _ _ => 0)⟩
  haveI := StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk h₂)
  haveI : IsFiniteMeasure J₁ := ⟨by
    have := Measure.le_map_apply (μ := J₁) measurable_snd.aemeasurable univ
    rw [c₁.2, preimage_univ] at this
    exact this.trans_lt (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure J₂ := ⟨by
    have := Measure.le_map_apply (μ := J₂) measurable_fst.aemeasurable univ
    rw [c₂.1, preimage_univ] at this
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hc := N2_3.measurable_code
  have hd := N2_3.measurable_decode
  -- codes, the common walk first
  set f : Stage × Stage → N2_3.StageCode × N2_3.StageCode :=
    fun p => (N2_3.code p.2, N2_3.code p.1) with hf
  set g : Stage × Stage → N2_3.StageCode × N2_3.StageCode :=
    fun p => (N2_3.code p.1, N2_3.code p.2) with hg
  have hfm : Measurable f := (hc.comp measurable_snd).prodMk (hc.comp measurable_fst)
  have hgm : Measurable g := (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  set μ := J₁.map f with hμ
  set ν := J₂.map g with hν
  have hfst : ν.fst = μ.fst := by
    have h1 : μ.fst = (stageLaw k w₂).map N2_3.code := by
      rw [Measure.fst, hμ, Measure.map_map measurable_fst hfm, ← c₁.2,
        Measure.map_map hc measurable_snd]
      rfl
    have h2 : ν.fst = (stageLaw k w₂).map N2_3.code := by
      rw [Measure.fst, hν, Measure.map_map measurable_fst hgm, ← c₂.1,
        Measure.map_map hc measurable_fst]
      rfl
    rw [h1, h2]
  set T' := μ.fst ⊗ₘ (μ.condKernel ×ₖ ν.condKernel) with hT'
  have e1 : T'.map (Prod.map id Prod.fst) = μ := by
    rw [hT', ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
    exact μ.disintegrate μ.condKernel
  have e2 : T'.map (Prod.map id Prod.snd) = ν := by
    rw [hT', ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, ← hfst]
    exact ν.disintegrate ν.condKernel
  set D : N2_3.StageCode × N2_3.StageCode × N2_3.StageCode → Stage × Stage × Stage :=
    fun x => (N2_3.decode x.2.1, N2_3.decode x.1, N2_3.decode x.2.2) with hD
  have hDm : Measurable D :=
    (hd.comp (measurable_fst.comp measurable_snd)).prodMk
      ((hd.comp measurable_fst).prodMk (hd.comp (measurable_snd.comp measurable_snd)))
  have gen : ∀ (J : Measure (Stage × Stage)) (u u' : Word), u.ordered → u'.ordered →
      Coupling J (stageLaw k u) (stageLaw k u') →
      ∀ᵐ p ∂J, N2_3.decode (N2_3.code p.1) = p.1 ∧ N2_3.decode (N2_3.code p.2) = p.2 := by
    intro J u u' hu hu' cJ
    have a1 : ∀ᵐ p ∂J, p.1 ∈ N4_6Gen.Gen := by
      refine ae_of_ae_map measurable_fst.aemeasurable ?_
      rw [cJ.1]; exact N8_2Arc.ae_gen_stageLaw hk hu
    have a2 : ∀ᵐ p ∂J, p.2 ∈ N4_6Gen.Gen := by
      refine ae_of_ae_map measurable_snd.aemeasurable ?_
      rw [cJ.2]; exact N8_2Arc.ae_gen_stageLaw hk hu'
    filter_upwards [a1, a2] with p hp1 hp2
    exact ⟨decode_code_of_gen hp1, decode_code_of_gen hp2⟩
  refine ⟨T'.map D, ?_, ?_⟩
  · have m : Measurable fun y : N2_3.StageCode × N2_3.StageCode =>
        (N2_3.decode y.2, N2_3.decode y.1) :=
      (hd.comp measurable_snd).prodMk (hd.comp measurable_fst)
    have m' : Measurable fun x : Stage × Stage × Stage => (x.1, x.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have : T'.map (fun x => (N2_3.decode x.2.1, N2_3.decode x.1)) = J₁ := by
      have hmid : Measurable (Prod.map id Prod.fst :
          N2_3.StageCode × N2_3.StageCode × N2_3.StageCode → _) :=
        measurable_id.prodMap measurable_fst
      calc T'.map (fun x => (N2_3.decode x.2.1, N2_3.decode x.1))
          = (T'.map (Prod.map id Prod.fst)).map
              (fun y => (N2_3.decode y.2, N2_3.decode y.1)) := by
            rw [Measure.map_map m hmid]; rfl
        _ = J₁.map (fun p => (N2_3.decode (N2_3.code p.1), N2_3.decode (N2_3.code p.2))) := by
            rw [e1, hμ, Measure.map_map m hfm]; rfl
        _ = J₁.map id := by
            refine Measure.map_congr ?_
            filter_upwards [gen J₁ w₁ w₂ h₁ h₂ c₁] with p hp
            rw [hp.1, hp.2]; rfl
        _ = J₁ := Measure.map_id
    rw [Measure.map_map m' hDm]
    exact this
  · have m : Measurable fun y : N2_3.StageCode × N2_3.StageCode =>
        (N2_3.decode y.1, N2_3.decode y.2) :=
      (hd.comp measurable_fst).prodMk (hd.comp measurable_snd)
    have m' : Measurable fun x : Stage × Stage × Stage => (x.2.1, x.2.2) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    have : T'.map (fun x => (N2_3.decode x.1, N2_3.decode x.2.2)) = J₂ := by
      have hmid : Measurable (Prod.map id Prod.snd :
          N2_3.StageCode × N2_3.StageCode × N2_3.StageCode → _) :=
        measurable_id.prodMap measurable_snd
      calc T'.map (fun x => (N2_3.decode x.1, N2_3.decode x.2.2))
          = (T'.map (Prod.map id Prod.snd)).map
              (fun y => (N2_3.decode y.1, N2_3.decode y.2)) := by
            rw [Measure.map_map m hmid]; rfl
        _ = J₂.map (fun p => (N2_3.decode (N2_3.code p.1), N2_3.decode (N2_3.code p.2))) := by
            rw [e2, hν, Measure.map_map m hgm]; rfl
        _ = J₂.map id := by
            refine Measure.map_congr ?_
            filter_upwards [gen J₂ w₂ w₃ h₂ h₃ c₂] with p hp
            rw [hp.1, hp.2]; rfl
        _ = J₂ := Measure.map_id
    rw [Measure.map_map m' hDm]
    exact this

end IGBlueprint.Lib.N8_3
