import IGBlueprint.Lib.N21_2CutStoppedField
import IGBlueprint.Lib.N21_2PhysicalStoppedGaussian
import IGBlueprint.Lib.N21_2MeanRep

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk LQGMetric

def stoppedPhysical (p : Seed) (s : ℝ) (V : Window) (τ : PlaneRay→ℝ)
    (x : PlaneRay×DiskField) : Fld V :=
  shift (physicalAt p s V x) (normalHeight p ((x.1.inward s).W (τ x.1-s).toNNReal))

def stoppedPhysicalMean (p : Seed) (s : ℝ) (V : Window) (τ : PlaneRay→ℝ)
    (A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField) (e : PlaneRay) : Fld V :=
  stoppedPhysical p s V τ (e,A (((e.w s,e.v s),e.inward s),(τ e-s).toNNReal))

theorem exists_plane_cut_physical_field (p : Seed) (hp : p.good) (s : ℝ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField} (hA : Measurable A)
    (hStop : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ)) τ →
        let a := CircleWord.reciprocal w v p.ρ
        GreenGiven (L a) (readSigma (L a) (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
          (fun x=>A (((w,v),x.1),τ x.1)) (fun x=>x.1.residual (τ x.1)))
    {E : Set ((ℝ×ℝ)×Radial)} (hE : MeasurableSet E)
    (hAE : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E)
    (hSound : ∀ (u : ℝ×ℝ) (r : Radial), (u,r)∈E → r.valid → r.life=⊤ →
        Continuous r.W ∧ (∀ i,Continuous (r.V i)) →
        r.sealedMeans (CircleWord.reciprocal u.1 u.2 p.ρ) p.q p.b p.C (fun t=>A ((u,r),t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ))
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2))
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (V : Window) (hV : ∀ e : PlaneRay,e.generated→points V⊆e.exterior (s+1)) :
    ∃ K : Kernel CutRec (Fld V),IsMarkovKernel K ∧
      Given Q (fun x=>x.1.record p.ρ (s+(τ x.1-s).toNNReal)) (stoppedPhysical p s V τ) K ∧
      (∀ᵐ x∂Q,
        let t := (τ x.1-s).toNNReal
        let H := x.1.record p.ρ (s+t)
        let M := stoppedPhysicalMean p s V τ A x.1
        (∀ φ : Test V,(K H).map (fun g=>g φ)=gaussianReal (M φ)
          (greenCov (x.1.outside (s+t)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
        ∀ k : ℤ,x.1.U (s+t)-fracTurn (x.1.U (s+t))=2*π*(k:ℝ) →
          Represents M (x.1.outside (s+t)) (fun z=>x.1.mean p (s+t) z+(-k:ℤ)*p.r)) := by
  obtain ⟨K,hK,hKG,hLaw⟩ := exists_plane_cut_stopped_field p hp s hL hA hStop hE hAE hQ hG hτ
  letI := hK
  obtain ⟨I,hIm,hI⟩ := exists_earlier_record_read p hp s
  have hV' (e : PlaneRay) (he : e.generated) : points V⊆e.exterior s :=
    (hV e he).trans (plane_exterior_antitone e (by linarith))
  obtain ⟨F,hFm,hF⟩ := exists_cut_past_pull p hp s V hV'
  let S (z : CutRec×DiskField) := shift (F (encodePlanePast (I z.1).1.2.1,z.2))
    (normalHeight p (I z.1).2.2.2.w)
  have hSm : Measurable S := measurable_shift_eval.comp (((measurable_normalHeight p).comp
    (measurable_cw.comp (hIm.snd.snd.snd.comp measurable_fst))).prodMk
    (hFm.comp ((measurable_encodePlanePast.comp (hIm.fst.snd.fst.comp measurable_fst)).prodMk measurable_snd)))
  let K' := (Kernel.id ×ₖ K).map S
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ hSm
  have hK' (z : CutRec) : K' z=(K z).map (fun g=>S (z,g)) := by
    ext B hB
    rw [Kernel.map_apply _ hSm,Measure.map_apply hSm hB,Kernel.id_prod_apply' _ _ (hSm hB),
      Measure.map_apply (show Measurable fun g=>S (z,g) from hSm.comp measurable_prodMk_left) hB]
    rfl
  let H (x : PlaneRay×DiskField) := x.1.record p.ρ (s+(τ x.1-s).toNNReal)
  have hRead : ∀ᵐ x∂Q,∀ g : DiskField,S (H x,g)=stoppedPhysical p s V τ (x.1,g) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hI),
      ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hF)] with x hi hf g
    unfold S H
    rw [hi]
    change shift (F (encodePlanePast (x.1.past s),g)) (normalHeight p ((radialCutRecord p ((τ x.1-s).toNNReal) (x.1.inward s)).2.2.w))=_
    rw [hf]
    rfl
  have hG' : Given Q H (stoppedPhysical p s V τ) K' := by
    apply RMk.given_congr (given_recode hKG measurable_id hSm K' (ae_of_all _ fun z=>(hK' z).symm))
    · exact ae_of_all _ fun _=>rfl
    · filter_upwards [hRead] with x hx
      exact hx x.2
  refine ⟨K',inferInstance,hG',?_⟩
  have hGen := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  filter_upwards [hLaw,hRead,hGen] with x hx hr he
  let t := (τ x.1-s).toNNReal
  let r := x.1.inward s
  let M := A (((x.1.w s,x.1.v s),r),t)
  have hExt : V≤physicalExterior x.1 s := by
    change points V⊆points (physicalExterior x.1 s)
    rw [points_physicalExterior he]
    exact hV' x.1 he
  let c := normalHeight p (r.W t)
  have hRes (g : DiskField) :
      restrictField V (shift (pullAdd (physicalExterior x.1 s) (x.1.jCoord s) (x.1.chartTerm p s) g) c)=
        stoppedPhysical p s V τ (x.1,g) := by
    rw [restrict_shift hExt,exterior_pull_restrict he p s hExt (by rw [points_physicalExterior he])];rfl
  constructor
  · intro φ
    have hψ := physical_stopped_gaussian p he s t hx.2.1 (K (H x)) M hx.2.2.2.2 (asTest (physicalExterior x.1 s) φ) c
    have hTest : asTest ⊤ (asTest (physicalExterior x.1 s) φ)=asTest ⊤ φ := by
      ext z
      rw [asTest_apply_of_le le_top,asTest_apply_of_le hExt,asTest_apply_of_le le_top]
    rw [hTest] at hψ
    have hEval (g : DiskField) : shift (pullAdd (physicalExterior x.1 s) (x.1.jCoord s) (x.1.chartTerm p s) g) c (asTest (physicalExterior x.1 s) φ)=
        stoppedPhysical p s V τ (x.1,g) φ := by rw [← N2_3R.restrictField_apply hExt,hRes]
    simp_rw [hEval] at hψ
    change (K' (H x)).map _=_
    rw [hK',Measure.map_map (measurable_distOn_apply φ) (show Measurable (fun g=>S (H x,g)) from hSm.comp measurable_prodMk_left)]
    have hFun : (fun g : Fld V=>g φ) ∘ (fun g : DiskField=>S (H x,g))=(fun g=>stoppedPhysical p s V τ (x.1,g) φ) := by
      funext g
      exact congrArg (fun F : Fld V=>F φ) (hr g)
    rw [hFun]
    exact hψ
  · intro k hk
    have hS := hSound (x.1.w s,x.1.v s) r hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
    exact normalized_mean_represents p hp he s t hx.2.1 hS.1 hS.2 (hV x.1 he) k hk

end IGBlueprint.Lib.N21_2
