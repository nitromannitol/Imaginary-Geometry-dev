import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1GivenWeight
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

/-- A finite weight read from the initial marked observation preserves
the given kernel at any later marked observation. -/
theorem given_weight_initial_record {Ω H Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace Y]
    {P : Measure Ω} {A B : Ω→H} {F : Ω→Y} (hB : Measurable B) (hF : Measurable F)
    (K : Kernel H Y) [IsMarkovKernel K] (hK : Given P B F K)
    {g : H→H} (hg : Measurable g) (hA : A=ᵐ[P] g∘B)
    {d : H→ℝ≥0∞} (hd : Measurable d) :
    Given (P.withDensity (d∘A)) B F K := by
  have hEq : d∘A=ᵐ[P] d∘(g∘B) := hA.mono fun x hx=>congrArg d hx
  have hMeasure : P.withDensity (d∘A)=P.withDensity ((d∘g)∘B) :=
    withDensity_congr_ae hEq
  have hGiven : Given (P.withDensity ((d∘g)∘B)) B F K :=
    given_weight_observation hB hF K hK (hd.comp hg)
  exact hMeasure.symm ▸ hGiven

/-- All truncated records at later capacities retain an initial cut
which is earlier than the actual compact exit. -/
theorem absolute_initial_record_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} {V : Window} {s : ℝ}
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ s≤(R x).exitTime V)
    (A : ℝ≥0→Ω→MarkedHistory)
    (hA : ∀ t : ℝ≥0,A t=ᵐ[P] fun x=>(min (s+t) ((R x).exitTime V),
      (R x).absolute (min (s+t) ((R x).exitTime V)))) :
    ∃ g : MarkedHistory→MarkedHistory,Measurable g ∧ ∀ t,A 0=ᵐ[P] g∘A t := by
  let g (z : MarkedHistory) := (s,(planeContinuous z.2).absolute s)
  have hg : Measurable g := measurable_const.prodMk
    (measurable_absolute_cont (measurable_planeContinuous.comp measurable_snd)
      (fun _=>planeContinuous_cont _) measurable_const)
  refine ⟨g,hg,?_⟩
  intro t
  filter_upwards [hGood,hA 0,hA t] with x hx h0 ht
  let u := min (s+t) ((R x).exitTime V)
  have hs : s≤u := le_min (by linarith [t.2]) hx.2
  have hc : (R x).absolute u∈planeCont :=
    ⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),hx.1.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.1.2.comp (continuous_const.min continuous_id)⟩
  change A t x=(u,(R x).absolute u) at ht
  change A 0 x=(min (s+0) ((R x).exitTime V),(R x).absolute (min (s+0) ((R x).exitTime V))) at h0
  rw [add_zero,min_eq_left hx.2] at h0
  rw [h0,Function.comp_apply,ht]
  change (s,(R x).absolute s)=(s,(planeContinuous ((R x).absolute u)).absolute s)
  rw [planeContinuous,if_pos hc,absolute_absolute,min_eq_right hs]


/-- Normalizing any nonzero initial-record restriction preserves all later
given kernels. -/
theorem given_normalized_initial_record {Ω H Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω→H} {F : Ω→Y}
    (hA₀ : Measurable A) (hB : Measurable B) (hF : Measurable F)
    (K : Kernel H Y) [IsMarkovKernel K] (hK : Given P B F K)
    {g : H→H} (hg : Measurable g) (hA : A=ᵐ[P] g∘B)
    {E : Set H} (hE : MeasurableSet E) (hpos : P (A ⁻¹' E)≠0) :
    let Q := (P (A ⁻¹' E))⁻¹ • P.restrict (A ⁻¹' E)
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ Given Q B F K := by
  intro Q
  have hfin : P (A ⁻¹' E)≠∞ := measure_ne_top _ _
  have hs : MeasurableSet (A ⁻¹' E) := hA₀ hE
  refine ⟨⟨?_⟩,Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous,?_⟩
  · change (P (A ⁻¹' E))⁻¹ * P.restrict (A ⁻¹' E) univ=1
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.inv_mul_cancel hpos hfin]
  · let d := E.indicator (fun _=> (P (A ⁻¹' E))⁻¹)
    have hd : Measurable d := measurable_const.indicator hE
    have hEq : d∘A=(A ⁻¹' E).indicator (fun _=> (P (A ⁻¹' E))⁻¹) := rfl
    have hr := given_weight_initial_record hB hF K hK hg hA hd
    rw [hEq,withDensity_indicator hs,withDensity_const] at hr
    exact hr

/-- An almost-everywhere property on each nonzero normalized member of a
countable exhausting family holds for the original probability law. -/
theorem ae_of_normalized_exhaustion {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ→Set Ω}
    (hE : ∀ n,MeasurableSet (E n)) (hUnion : ⋃ n,E n=univ) {p : Ω→Prop}
    (h : ∀ n,P (E n)≠0→∀ᵐ x∂(P (E n))⁻¹ • P.restrict (E n),p x) :
    ∀ᵐ x∂P,p x := by
  rw [←Measure.restrict_univ (μ:=P),←hUnion,ae_restrict_iUnion_iff]
  intro n
  by_cases hn : P (E n)=0
  · rw [Measure.restrict_eq_zero.2 hn]
    simp
  · have hfin : P (E n)≠∞ := measure_ne_top _ _
    have hEq : P.restrict (E n)=P (E n) • ((P (E n))⁻¹ • P.restrict (E n)) := by
      rw [smul_smul,ENNReal.mul_inv_cancel hn hfin,one_smul]
    rw [hEq]
    exact Measure.smul_absolutelyContinuous.ae_le (h n hn)

end IGBlueprint.Lib.N22_1
