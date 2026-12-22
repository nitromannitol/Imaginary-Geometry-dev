import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N14_1CommonObservation
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N5_4SubwindowField

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Complete the one common two-ended observation against the actual
finite word field. The proper full maximal law survives exactly, and
the comparison full field law is absolutely continuous. -/
theorem terminal_common_observation {U A : Window} (hAU : A≤U)
    {k : ℝ} {w : Word} {C : Corridor} {m : ℂ→ℝ}
    {μ : Measure (MaxPair U)} [IsProbabilityMeasure μ]
    (hm : (μ.map Prod.snd).map (restrictField A)=gffLaw A m)
    (hfit : C.fits A) (hcmp : C.comparison A k w m) :
    ∃ P : Measure (MaxPair U×HField),IsProbabilityMeasure P∧
      P.map Prod.fst=μ∧P.map Prod.snd≪w.field k∧
      ∀ᵐ x∂P,coordField C.obs C.f C.a (chi k) (restrictField A x.1.2)=
        restrictField C.obs x.2 := by
  haveI := N7_1F.isProb_word k w
  obtain ⟨_,_,hH,_,_,_,hobs,_,_,_,hd,hi,hmap,hLift,_⟩:=hfit
  have hmd : Measurable (coordField C.obs C.f C.a (chi k) : Fld A→Fld C.obs) :=
    measurable_pullAdd_window (hd.mono hobs) (hi.mono hobs) (hmap.mono_left hobs)
      (continuousOn_const.mul (hLift.1.mono hobs))
  let f (x:MaxPair U):=coordField C.obs C.f C.a (chi k) (restrictField A x.2)
  have hf : Measurable f:=hmd.comp ((N25_2.measurable_restrictField hAU).comp measurable_snd)
  have hg : Measurable (restrictField (U:=hWin) C.obs):=
    N25_2.measurable_restrictField (hobs.trans hH)
  have hobsLaw : μ.map f=(gffLaw A m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [←hm,Measure.map_map (N25_2.measurable_restrictField hAU) measurable_snd,
      Measure.map_map hmd ((N25_2.measurable_restrictField hAU).comp measurable_snd)]
    rfl
  exact N14_1.exists_common_observation μ (w.field k) f hf _ hg (hobsLaw.symm ▸ hcmp.1)

/-- A proper tested opening segment equals the finite-word segment
on a completed common observation whenever their exact local field
reads coincide. The law on the proper side may be the conditional
maximal law; only its selected compact level is used in the test. -/
theorem terminal_common_cap_graph {U : Window} {p : Seed} {o : Opening} {N : Nest}
    {B : Launch} {s : ℝ} {μ : Measure (MaxPair U)} {j : ℕ}
    (hTest : o.tested N p.q ((μ.map (maxLevelRead j)).map (o.fromExit N p s)))
    (hB : B.valid N) (hMatch : o.model.matchesOn N p.q B)
    {P : Measure (MaxPair U×HField)} (hP₁ : P.map Prod.fst=μ)
    (hP₂ : P.map Prod.snd≪B.word.field p.q)
    (hReadM : AEMeasurable (o.fromExit N p s) (μ.map (maxLevelRead j)))
    (hRead : ∀ᵐ x∂P,(o.fromExit N p s (maxLevelRead j x.1)).2=B.localField N p.q x.2)
    (hp : p.good) :
    ∀ᵐ x∂P,(o.fromExit N p s (maxLevelRead j x.1)).1=
      B.segment N (graphPath p.q B.word x.2) := by
  obtain ⟨_,G,hGm,hG,_,hGB⟩:=hTest
  have hμ : ∀ᵐ x∂μ,G (o.fromExit N p s (maxLevelRead j x)).2=
      (o.fromExit N p s (maxLevelRead j x)).1 := by
    have hx:=ae_of_ae_map hReadM hG
    exact ae_of_ae_map (measurable_maxLevelRead j).aemeasurable hx
  have hP : ∀ᵐ x∂P,G (o.fromExit N p s (maxLevelRead j x.1)).2=
      (o.fromExit N p s (maxLevelRead j x.1)).1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hP₁.symm ▸ hμ)
  have hGB' := N5_4.graph_agreement_field hp.1 hB.1.1 (hGB B hB hMatch)
  have hRef := ae_of_ae_map (μ:=P) measurable_snd.aemeasurable (hP₂.ae_le hGB')
  filter_upwards [hP,hRef,hRead] with x hx hRef hRead
  exact hx.symm.trans ((congrArg G hRead).trans hRef)

end IGBlueprint.Lib.N25_6
