import IGBlueprint.Lib.N24_3RadialGerm
import IGBlueprint.Lib.N21_2ReciprocalRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_2
open QuantumZipper.GermZeroOne

abbrev RadialPast := Angle × (ℕ→Angle) × ℝ≥0∞

/-- Any earlier radial prefix is a Borel read from a later one, retaining
the killing information exactly at the earlier capacity. -/
def radialPastClip (u : ℝ≥0) (p : RadialPast) : RadialPast :=
  (fun s=>p.1 (min u s),fun i s=>p.2.1 i (min u s),if p.2.2≤(u:ℝ≥0∞) then p.2.2 else ⊤)

theorem measurable_radialPastClip (u : ℝ≥0) : Measurable (radialPastClip u) := by
  refine (measurable_pi_iff.2 fun s=>(measurable_pi_apply _).comp measurable_fst).prodMk ?_
  refine (measurable_pi_iff.2 fun i=>measurable_pi_iff.2 fun s=>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk ?_
  exact Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd measurable_const

theorem radialPastClip_eq (r : Radial) {u v : ℝ≥0} (h : u≤v) :
    radialPastClip u (r.past v)=r.past u := by
  have he (s : ℝ≥0) : min v (min u s)=min u s :=
    min_eq_right ((min_le_left _ _).trans h)
  refine Prod.ext (funext fun s=>by simp [radialPastClip,Radial.past,he]) ?_
  refine Prod.ext (funext fun i=>funext fun s=>by simp [radialPastClip,Radial.past,he]) ?_
  change (if (if r.life≤(v:ℝ≥0∞) then r.life else ⊤)≤(u:ℝ≥0∞) then
    (if r.life≤(v:ℝ≥0∞) then r.life else ⊤) else ⊤)=(if r.life≤(u:ℝ≥0∞) then r.life else ⊤)
  by_cases hu : r.life≤(u:ℝ≥0∞)
  · have hv := hu.trans (ENNReal.coe_le_coe.2 h)
    simp [hu,hv]
  · by_cases hv : r.life≤(v:ℝ≥0∞) <;> simp [hu,hv]

variable {H : Type} [MeasurableSpace H]

/-- One Borel limsup of future prefix events. The finite initial
part disappears, so this is a germ event on every fixed record. -/
def radialFiberLimsup (D : ℕ→Set (H×RadialPast)) : Set (H×Radial) :=
  ⋂ k : ℕ,⋃ n≥k,(fun x : H×Radial=>(x.1,x.2.past (epsSeq n))) ⁻¹' D n

theorem measurableSet_radialFiberLimsup {D : ℕ→Set (H×RadialPast)}
    (hD : ∀ n,MeasurableSet (D n)) : MeasurableSet (radialFiberLimsup D) :=
  MeasurableSet.iInter fun k=>MeasurableSet.biUnion (Set.to_countable _) fun n _=>
    (measurable_fst.prodMk ((measurable_radial_past _).comp measurable_snd)) (hD n)

theorem radialFiberLimsup_known {D : ℕ→Set (H×RadialPast)} (hD : ∀ n,MeasurableSet (D n))
    (h : H) (ν : Measure Radial) (k : ℕ) :
    Known ν (observed (fun r=>r.past (epsSeq k))) {r|(h,r)∈radialFiberLimsup D} := by
  let E : Set RadialPast := ⋂ j : ℕ,⋃ n≥max j k,
    (fun x : RadialPast=>(h,radialPastClip (epsSeq n) x)) ⁻¹' D n
  have hE : MeasurableSet E := MeasurableSet.iInter fun j=>
    MeasurableSet.biUnion (Set.to_countable _) fun n _=>
      (measurable_const.prodMk (measurable_radialPastClip _)) (hD n)
  refine ⟨(fun r=>r.past (epsSeq k))⁻¹' E,
    MeasurableSpace.measurableSet_comap.2 ⟨_,hE,rfl⟩,ae_of_all _ fun r=>?_⟩
  change (h,r)∈radialFiberLimsup D↔r.past (epsSeq k)∈E
  simp only [radialFiberLimsup,E,mem_iInter,mem_iUnion,mem_preimage]
  constructor
  · intro h₀ j
    obtain ⟨n,hn,hD⟩ := h₀ (max j k)
    exact ⟨n,hn,by rwa [radialPastClip_eq r (epsSeq_antitone ((le_max_right j k).trans hn))]⟩
  · intro h₀ j
    obtain ⟨n,hn,hD⟩ := h₀ j
    refine ⟨n,(le_max_left j k).trans hn,?_⟩
    rwa [radialPastClip_eq r (epsSeq_antitone ((le_max_right j k).trans hn))] at hD

/-- A measurable restarted kernel with the actual radial law has
a single measurable zero-or-one read of the limsup on the initial
record. This is the disintegration step in the completed right germ. -/
theorem radialFiberLimsup_record {μ : Measure H} [IsProbabilityMeasure μ]
    (K : Kernel H Radial) [IsMarkovKernel K] {q μ₀ : ℝ} {a : H→CircleWord}
    (hLaw : ∀ᵐ h∂μ,RadialLaw q μ₀ (a h) (K h))
    (hStrong : ∀ᵐ h∂μ,RadialStrong q μ₀ (a h))
    {D : ℕ→Set (H×RadialPast)} (hD : ∀ n,MeasurableSet (D n)) :
    ∃ S : Set H,MeasurableSet S ∧
      ∀ᵐ x∂μ⊗ₘK,x∈radialFiberLimsup D↔x.1∈S := by
  let A := radialFiberLimsup D
  have hA : MeasurableSet A := measurableSet_radialFiberLimsup hD
  let S : Set H := {h|1/2<K h (Prod.mk h ⁻¹' A)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left hA)
  refine ⟨S,hS,?_⟩
  have hEvent : MeasurableSet {x : H×Radial|x∈A↔x.1∈S} := by
    have he : {x : H×Radial|x∈A↔x.1∈S}=(A∩Prod.fst⁻¹' S)∪(Aᶜ∩(Prod.fst⁻¹' S)ᶜ) := by
      ext x;simp;tauto
    rw [he]
    exact (hA.inter (measurable_fst hS)).union (hA.compl.inter (measurable_fst hS).compl)
  apply (Measure.ae_compProd_iff hEvent).2
  filter_upwards [hLaw,hStrong] with h hh hs
  have hM : MeasurableSet (Prod.mk h ⁻¹' A) := measurable_prodMk_left hA
  have h0 := radial_completed_germ_zero_one hh hs hM (radialFiberLimsup_known hD h (K h))
  rcases h0 with h0|h1
  · have hnot : h∉S := by simp [S,h0]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r hr
    exact iff_of_false hr hnot
  · have hyes : h∈S := by simp [S,h1]
    filter_upwards [ae_iff.2 (show K h {r | r∉Prod.mk h ⁻¹' A}=0 from (prob_compl_eq_zero_iff hM).2 h1)] with r hr
    exact iff_of_true hr hyes

end IGBlueprint.Lib.N24_3
