import IGBlueprint.Lib.N22_1MarkedFiber
import IGBlueprint.Lib.N22_1IndexedGiven
import IGBlueprint.Lib.N22_1MarkedSigma

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- Choose a deterministic earlier integer time and the absolute driver
index there, using only the marked history. -/
def markedPartition (z : MarkedHistory) : ℕ×ℤ :=
  let n := ⌈-z.1⌉₊+1
  (n,anchorIndex (-(n:ℝ)) z)

theorem measurable_markedPartition : Measurable markedPartition := by
  let n (z : MarkedHistory) := ⌈-z.1⌉₊+1
  have hn : Measurable n := (Nat.measurable_ceil.comp measurable_fst.neg).add_const _
  exact hn.prodMk (measurable_select hn fun i=>measurable_anchorIndex (-(i:ℝ)))

theorem markedPartition_slice (z : MarkedHistory) : z∈anchorSlice (-(markedPartition z).1) (markedPartition z).2 := by
  refine ⟨?_,rfl⟩
  change -((⌈-z.1⌉₊+1:ℕ):ℝ)<z.1
  push_cast
  linarith [Nat.le_ceil (-z.1)]

/-- The unpinned plane intensity satisfies the full real Gaussian
conditional law at every absolute marked stop, obtained by countably
partitioning the observed histories into finite anchored components. -/
theorem absolute_stopped_given {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (p : Seed) (hp : p.good) {F : EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (hBank : ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t)
    (hData : ∀ (θ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past θ →
      let e := fun x : EntranceSample=>(entranceJoin p x).1
      let t := θ ∘ e
      let H := fun x=> (e x).record p.ρ (t x)
      let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
      ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
        Given Q H G K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
          (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
        (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
          (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r)))
    {τ : PlaneRay→ℝ} (hτ : RecordStop ((Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F) |>.map Prod.fst) PlaneRay.absolute τ) :
    let J := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    let H := markedObservation τ
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given J H Prod.snd K ∧
      (∀ φ : PlaneTest,∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  intro J H
  let a (j : ℕ×ℤ) : ℝ := -(j.1:ℝ)
  let J₀ (j : ℕ×ℤ) := Q.map (anchoredSampler p (a j) j.2 F)
  let A (j : ℕ×ℤ) := anchorSlice (a j) j.2
  let E (j : ℕ×ℤ) := H ⁻¹' (markedPartition ⁻¹' {j})
  let J' (j : ℕ×ℤ) := J.restrict (H ⁻¹' A j)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable (hQ.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hStop (j : ℕ×ℤ) : RecordStop p.rayLaw PlaneRay.past (fun e=>max (a j) (τ (anchoredRay (a j) j.2 e))) := by
    have hle : J₀ j≤J := by
      change Q.map (anchoredSampler p (a j) j.2 F)≤_
      rw [show J=Measure.sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) from absolute_eq_anchor_sum p (a j) hF]
      exact Measure.le_sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) j.2
    have hτ' := recordStop_mono_ac ((Measure.absolutelyContinuous_of_le hle).map measurable_fst) hτ
    rw [show (J₀ j).map Prod.fst=p.rayLaw.map (anchoredRay (a j) j.2) from anchored_sampler_rayLaw p (a j) j.2 hF hQ] at hτ'
    have hc := (rayLaw_planeLaw p hp).2.1.mono fun e h=>show e∈N20_0.planeCont from ⟨N20_0.continuous_of_generated h.1,h.2.1⟩
    exact anchored_recordStop hc (a j) j.2 hτ'
  have hτ₀ (j : ℕ×ℤ) : AEMeasurable τ ((J₀ j).map Prod.fst) := by
    have hle : J₀ j≤J := by
      change Q.map (anchoredSampler p (a j) j.2 F)≤_
      rw [show J=Measure.sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) from absolute_eq_anchor_sum p (a j) hF]
      exact Measure.le_sum (fun i : ℤ=>Q.map (anchoredSampler p (a j) i F)) j.2
    exact hτ.1.mono_ac ((Measure.absolutelyContinuous_of_le hle).map measurable_fst)
  have hfiber (j : ℕ×ℤ) := anchored_fiber p hp (a j) j.2 hF τ hData (hStop j) (hτ₀ j) hBank hGen
  have hFiber (j : ℕ×ℤ) : ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given (J' j) H Prod.snd K ∧
      (∀ φ : PlaneTest,∀ᵐ x∂J' j,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J' j,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
    rw [show J' j=(J₀ j).restrict {x|a j < τ x.1} from marked_slice_eq p (a j) j.2 hF τ]
    exact hfiber j
  choose K hK M hMm hKG hChar hRep using hFiber
  letI : ∀ j,IsMarkovKernel (K j) := hK
  let L := indexedKernel measurable_markedPartition K
  let M' (z : MarkedHistory) := M (markedPartition z) z
  have hM' : Measurable M' := measurable_select measurable_markedPartition hMm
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
  have hGiven (j : ℕ×ℤ) : Given (J.restrict (E j)) H Prod.snd (K j) := by
    rw [hRest j]
    exact given_restrict_record (hKG j) (measurable_markedPartition (measurableSet_singleton j))
  have hsum : Measure.sum (fun j=>J.restrict (E j))=J := by
    have hU : ⋃ j,E j=univ := by ext x;simp [E]
    have hd : Pairwise (Disjoint on E) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hx hy
      change markedPartition (H x)=i at hx
      change markedPartition (H x)=j at hy
      exact hij (hx.symm.trans hy)
    rw [←Measure.restrict_iUnion_ae hd.aedisjoint (fun j=>hH.nullMeasurableSet_preimage (measurable_markedPartition (measurableSet_singleton j))),hU,Measure.restrict_univ]
  refine ⟨L,inferInstance,M',hM',given_indexed hH measurable_snd.aemeasurable measurable_markedPartition K hGiven,?_,?_⟩
  · intro φ
    rw [←hsum,Measure.ae_sum_iff]
    intro j
    rw [hRest j]
    filter_upwards [ae_restrict_of_ae (hChar j φ),ae_restrict_mem₀ ((hKG j).1.nullMeasurableSet_preimage (measurable_markedPartition (measurableSet_singleton j)))] with x hx hj
    change markedPartition (H x)=j at hj
    change (K (markedPartition (H x)) (H x)).map _=gaussianReal (M (markedPartition (H x)) (H x) φ) _
    rwa [hj]
  · rw [←hsum,Measure.ae_sum_iff]
    intro j
    rw [hRest j]
    filter_upwards [ae_restrict_of_ae (hRep j),ae_restrict_mem₀ ((hKG j).1.nullMeasurableSet_preimage (measurable_markedPartition (measurableSet_singleton j)))] with x hx hj
    change markedPartition (H x)=j at hj
    change _ ∧ Represents (M (markedPartition (H x)) (H x)) _ _
    rwa [hj]

end IGBlueprint.Lib.N22_1
