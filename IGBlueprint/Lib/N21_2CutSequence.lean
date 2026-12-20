import IGBlueprint.Lib.N21_2CutRestart
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

abbrev EntranceSequence := (n : ℕ) → PlaneCode × DiskField

instance : MeasurableSpace EntranceSequence := @MeasurableSpace.pi ℕ (fun _=>PlaneCode × DiskField) (fun _=>inferInstance)

def sequenceCut (n : ℕ) (x : EntranceSequence) : PlaneRay×DiskField :=
  (decodePlane (x n).1,(x n).2)

theorem measurable_sequence_coord (n : ℕ) : Measurable (fun x : EntranceSequence=>x n) :=
  @measurable_pi_apply ℕ (fun _=>PlaneCode × DiskField) (fun _=>inferInstance) n

theorem measurable_sequenceCut (n : ℕ) : Measurable (sequenceCut n) :=
  (measurable_decodePlane.comp ((measurable_sequence_coord n).fst)).prodMk (measurable_sequence_coord n).snd

/-- Construct a single probability space containing every normalized
deterministic disk cut, with their exact joint rechart transitions. -/
theorem exists_entrance_cut_sequence (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L) :
    ∃ P : Measure EntranceSequence,IsProbabilityMeasure P ∧
      (∀ n,(P.map (sequenceCut n)).map Prod.fst=p.rayLaw) ∧
      (∀ n,Given (P.map (sequenceCut n)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
        (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2)) ∧
      (∀ᵐ x∂P,∀ n,(x (n+1)).1=(x n).1 ∧
        (x n).2=shift (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x (n+1)).2)
          (normalHeight p (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).W 1))) := by
  choose Q hQ hQf hGiven using fun n : ℕ=>exists_plane_disk_cut p hp hL (-(n:ℝ))
  haveI (n : ℕ) : IsProbabilityMeasure (Q n) := hQ n
  have hr (n : ℕ) : ∃ f : PlaneRay×DiskField→DiskField,Measurable f ∧
      (∀ᵐ x∂Q (n+1),f x=shift ((x.1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 x.2)
          (normalHeight p ((x.1.inward (-((n+1:ℕ):ℝ))).W 1))) ∧
      (Q (n+1)).map (fun x=>(x.1,f x))=Q n := by
    obtain ⟨f,hf,hfa,hmap,hRest⟩ := exists_plane_cut_restart p hp (-((n+1:ℕ):ℝ)) 1 hL (hQf (n+1)) (hGiven (n+1))
    let R (x : PlaneRay×DiskField) := (x.1,f x)
    have hRm : Measurable R := measurable_fst.prodMk hf
    haveI : IsProbabilityMeasure ((Q (n+1)).map R) := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 inferInstance
    have ht : -((n+1:ℕ):ℝ)+(1:ℝ≥0)=-(n:ℝ) := by push_cast;ring
    rw [ht] at hRest
    exact ⟨f,hf,hfa,plane_cut_joint_unique p hp (-(n:ℝ)) hmap (hQf n) hRest (hGiven n)⟩
  choose f hfm hfa hfmap using hr
  let E (x : PlaneRay×DiskField) := (encodePlane x.1,x.2)
  let D (x : PlaneCode×DiskField) := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := measurable_decodePlane.comp measurable_fst |>.prodMk measurable_snd
  let μ (n : ℕ) := (Q n).map E
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hDE (n : ℕ) : D ∘ E =ᵐ[Q n] id := by
    have he := ae_of_ae_map measurable_fst.aemeasurable ((hQf n).symm ▸ hPL.2.1)
    filter_upwards [he] with x hx
    exact Prod.ext (decodePlane_encode ⟨N20_0.continuous_of_generated hx.1,hx.2.1⟩) rfl
  let R (n : ℕ) (x : PlaneCode×DiskField) := (x.1,f n (D x))
  have hR (n : ℕ) : Measurable (R n) := measurable_fst.prodMk ((hfm n).comp hD)
  have hμ (n : ℕ) : (μ (n+1)).map (R n)=μ n := by
    have he : R n ∘ E =ᵐ[Q (n+1)] E ∘ (fun x=>(x.1,f n x)) := by
      filter_upwards [hDE (n+1)] with x hx
      change (encodePlane x.1,f n (D (E x)))=(encodePlane x.1,f n x)
      exact Prod.ext rfl (congrArg (f n) hx)
    change ((Q (n+1)).map E).map (R n)=(Q n).map E
    rw [Measure.map_map (hR n) hE,Measure.map_congr he,← Measure.map_map hE (measurable_fst.prodMk (hfm n)),hfmap n]
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _=>StandardBorelSpace.prod
  letI : ∀ n : ℕ, Nonempty (PlaneCode × DiskField) := fun _=>⟨(default,0)⟩
  obtain ⟨P,hP,hPn,hPc⟩ := @exists_compatible_sequence (fun _ : ℕ=>PlaneCode × DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod) (fun _=>⟨(default,0)⟩) μ (fun n=>inferInstance) R hR hμ
  letI := hP
  have hLaw (n : ℕ) : P.map (sequenceCut n)=Q n := by
    change P.map (D ∘ fun x=>x n)=Q n
    rw [← Measure.map_map hD (measurable_sequence_coord n),hPn n]
    change ((Q n).map E).map D=Q n
    rw [Measure.map_map hD hE,Measure.map_congr (hDE n),Measure.map_id]
  have hfaP (n : ℕ) : ∀ᵐ x∂P,f n (sequenceCut (n+1) x)=shift
      (((sequenceCut (n+1) x).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x (n+1)).2)
      (normalHeight p (((sequenceCut (n+1) x).1.inward (-((n+1:ℕ):ℝ))).W 1)) :=
    ae_of_ae_map (measurable_sequenceCut _).aemeasurable ((hLaw (n+1)).symm ▸ hfa n)
  refine ⟨P,hP,fun n=>by rw [hLaw n];exact hQf n,fun n=>by rw [hLaw n];exact hGiven n,?_⟩
  filter_upwards [hPc,ae_all_iff.2 hfaP] with x hx hy
  intro n
  have he := hx n
  have he1 := congrArg (fun z : PlaneCode × DiskField=>z.1) he
  change (x (n+1)).1=(x n).1 at he1
  have he2 := congrArg (fun z : PlaneCode × DiskField=>z.2) he
  change f n (sequenceCut (n+1) x)=(x n).2 at he2
  refine ⟨he1,?_⟩
  rw [← he2,hy n]
  have hh : (sequenceCut (n+1) x).1=(sequenceCut n x).1 := congrArg decodePlane he1
  rw [hh]

end IGBlueprint.Lib.N21_2
