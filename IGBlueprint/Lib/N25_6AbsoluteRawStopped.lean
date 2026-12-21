import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N25_6AnchoredRawFiber
import IGBlueprint.Lib.N22_1AbsoluteStopped

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1

/-- The full absolute raw restart holds at every marked record stop,
by the original countable earlier-anchor disintegration. The same
global Markov kernel works on every one of these components. -/
theorem absolute_raw_stopped_given {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (p : Seed) (hp : p.good) {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K]
    (hData : ∀ θ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past θ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := θ∘e
      Given Q (fun x=>(e x).record p.ρ (t x))
        (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
          (shift (F x) (-((e x).index (t x):ℝ)*p.r)))) K)
    {τ : PlaneRay→ℝ} (hτ : RecordStop
      ((Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F) |>.map Prod.fst) PlaneRay.absolute τ) :
    let J := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    Given J (markedObservation τ) (fun x=>absoluteDiskRead p (τ x.1) x) (rawMarkedKernel p K) := by
  intro J
  let H := markedObservation τ
  let G := fun x : PlaneRay×PlaneField=>absoluteDiskRead p (τ x.1) x
  let a (j : ℕ×ℤ) : ℝ := -(j.1:ℝ)
  let J₀ (j : ℕ×ℤ) := Q.map (anchoredSampler p (a j) j.2 F)
  let A (j : ℕ×ℤ) := anchorSlice (a j) j.2
  let E (j : ℕ×ℤ) := H ⁻¹' (markedPartition ⁻¹' {j})
  let J' (j : ℕ×ℤ) := J.restrict (H ⁻¹' A j)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable
      (hQ.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hle (j : ℕ×ℤ) : J₀ j≤J := by
    change Q.map (anchoredSampler p (a j) j.2 F)≤_
    rw [show J=Measure.sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) from absolute_eq_anchor_sum p (a j) hF]
    exact Measure.le_sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) j.2
  have hStop (j : ℕ×ℤ) : RecordStop p.rayLaw PlaneRay.past (fun e=>max (a j) (τ (anchoredRay (a j) j.2 e))) := by
    have hτ' := recordStop_mono_ac ((Measure.absolutelyContinuous_of_le (hle j)).map measurable_fst) hτ
    rw [show (J₀ j).map Prod.fst=p.rayLaw.map (anchoredRay (a j) j.2) from anchored_sampler_rayLaw p (a j) j.2 hF hQ] at hτ'
    have hc := (N21_3.rayLaw_planeLaw p hp).2.1.mono fun e h=>show e∈planeCont from
      ⟨N20_0.continuous_of_generated h.1,h.2.1⟩
    exact anchored_recordStop hc (a j) j.2 hτ'
  have hτ₀ (j : ℕ×ℤ) : AEMeasurable τ ((J₀ j).map Prod.fst) :=
    hτ.1.mono_ac ((Measure.absolutelyContinuous_of_le (hle j)).map measurable_fst)
  have hFiber (j : ℕ×ℤ) : Given (J' j) H G (rawMarkedKernel p K) := by
    rw [show J' j=(J₀ j).restrict {x|a j<τ x.1} from marked_slice_eq p (a j) j.2 hF τ]
    exact anchored_raw_fiber p (a j) j.2 hF τ K hData (hStop j) (hτ₀ j) hGen
  have ht : AEMeasurable (τ ∘ Prod.fst) J := hτ.1.comp_measurable measurable_fst
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (absolute_sampler_cont p hF) ht)
  have hEsub (j : ℕ×ℤ) : E j⊆H ⁻¹' A j := by
    intro x hx
    change markedPartition (H x)=j at hx
    change H x∈anchorSlice (a j) j.2
    rw [←hx]
    exact markedPartition_slice (H x)
  have hRest (j : ℕ×ℤ) : J.restrict (E j)=(J' j).restrict (E j) := by
    unfold J'
    exact (Measure.restrict_restrict_of_subset (hEsub j)).symm
  have hGiven (j : ℕ×ℤ) : Given (J.restrict (E j)) H G (rawMarkedKernel p K) := by
    rw [hRest j]
    exact given_restrict_record (hFiber j) (measurable_markedPartition (measurableSet_singleton j))
  have hsum : Measure.sum (fun j=>J.restrict (E j))=J := by
    have hU : ⋃ j,E j=univ := by ext x;simp [E]
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hx hy
      change markedPartition (H x)=i at hx
      change markedPartition (H x)=j at hy
      exact hij (hx.symm.trans hy)
    rw [←Measure.restrict_iUnion_ae hd.aedisjoint
      (fun j=>hH.nullMeasurableSet_preimage (measurable_markedPartition (measurableSet_singleton j))),hU,Measure.restrict_univ]
  have hG : AEMeasurable G J := by
    rw [←hsum,aemeasurable_sum_measure_iff]
    exact fun j=>(hGiven j).2.1
  have h := given_indexed hH hG measurable_markedPartition (fun _ : ℕ×ℤ=>rawMarkedKernel p K) hGiven
  change Given J H G (indexedKernel measurable_markedPartition (fun _ : ℕ×ℤ=>rawMarkedKernel p K)) at h
  exact h

end IGBlueprint.Lib.N25_6
