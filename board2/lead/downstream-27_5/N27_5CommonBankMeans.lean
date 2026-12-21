import IGBlueprint.Lib.N27_5CommonMeans
import IGBlueprint.Lib.N27_5BankEligibility

/-! Apply the two actual conditional decompositions to all fixed
ordinary exterior-bank collars of one finite survey before any
sample-dependent selection. The grounded mean, union mean and
marks are all on the same physical reference experiment. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical N25Bank

namespace IGBlueprint.Lib.N27_5CommonBankMeans
open N22_1 N20_0 N27_5ClippedSchedule N27_5CommonMeans
open N27_5BankCharts N27_5BankEligibility N27_5EligibleBank

variable {n : ℕ} [NeZero n]

/-- The original clipped absolute record is a genuine geometric
prefix at the fixed cut on the event that this cut was reached. -/
theorem clipped_prefix_geometry {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {p : Seed} {m : ℂ→ℝ} (hPD : properData U m) (hp : p.good)
    {γ : Ω→Ray} (hGeom : ∀ᵐ x∂P,Ray.consistent (exhauster U) (γ x) ∧
      ∀ l,γ x l∈planeCont ∧ (γ x l).admissibleTo (Ray.endTime U (γ x) l))
    (q : ℝ) (N : ℕ) :
    let τ (x : Ω) := min q (Ray.endTime U (γ x) N)
    let R (x : Ω) := (τ x,(γ x N).absolute (τ x))
    ∀ᵐ x∂P,(R x).1=q→(R x).2∈PrefixRegular ∧ (R x).2.geometricTo q ∧
      (R x).2.absolute q=(R x).2 ∧ IsCompact ((R x).2.trace q) := by
  intro τ R
  have hEx := Classical.epsilon_spec (n22_1 p U m hp hPD).2.1
  filter_upwards [hGeom] with x hx
  intro ht
  change τ x=q at ht
  let e := γ x N
  have hq : q≤e.exitTime (exhauster U N) := by rw [←ht];exact min_le_right _ _
  have hc := (hx.2 N).1
  have hAdm := (hx.2 N).2
  have hC : e.absolute q∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),
    hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  have hG := (admissibleTo_absolute hAdm hq).1
  have hClosed := N21_3.isClosed_trace _ _ hG.1 hG.2.2.1
  have hK : IsCompact ((e.absolute q).trace q) := by
    apply (hEx.1 N).1.2.2.1.of_isClosed_subset hClosed
    rw [trace_absolute,min_self]
    exact stopped_trace_subset_closure (hEx.1 N).1.1 (hx.1 N).1 hAdm hq
  change (e.absolute (τ x))∈PrefixRegular ∧ (e.absolute (τ x)).geometricTo q ∧
    (e.absolute (τ x)).absolute q=e.absolute (τ x) ∧ IsCompact ((e.absolute (τ x)).trace q)
  rw [ht]
  exact ⟨prefixRegular_of_cont hC hG.1,hG,by rw [absolute_absolute,min_self],hK⟩

/-- The exposed-bank result holds for every countable fixed chart
on the actual individual observation and union germ. A later
sample-dependent chart selection is therefore made on this one
conull event. -/
theorem simultaneous_bank_means {Ω : Type} [mΩ : MeasurableSpace Ω] {b : Background}
    {P : Measure Ω} (hb : b.U≠⊤) (hAbs : b.gauge=.absolute)
    (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ)
    (h : Ω→Fld b.U) (γ : Ω→Fin n→Ray) (hγ : Measurable γ)
    (hf : OrdinaryFamily b k P z θ h γ)
    (hPD : ∀ i,properData (around b.U (z i))
      (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    (q : Fin n→ℝ) (N : Fin n→ℕ) :
    let p := Seed.flow k 0 0
    let s := fun x=>schedule b.U z (γ x) q N
    let Z := fun x=>Schedule.record b.U z (γ x) (s x) .all
    let B := fun x=>Schedule.outside b.U z (γ x) (s x)
    let R (i : Fin n) (x : Ω) := (clipTime b.U z (γ x) q N i,
      (γ x i (N i)).absolute (clipTime b.U z (γ x) q N i))
    let A (i : Fin n) := N27_5IndividualWindow.read b.U (z i)∘R i
    ∃ M : Ω→Fld b.U,∃ M₀ : (i : Fin n)→Ω→Fld (around b.U (z i)),
      GermMean b P h Z B M ∧ Recovers P Z B ∧
      (∀ᵐ x∂P,∀ i,(γ x i (N i)).grounded p (fun w=>b.m (w+z i)+θ i*p.σ)
        (clipTime b.U z (γ x) q N i) (M₀ i x)) ∧
      ∀ᵐ x∂P,∀ (i : Fin n) (α : ℚ) (a : ℕ) (j : ℚ×ℚ×ℚ),
        let back := pullAdd b.U (invFunOn (fun w=>w+z i) (points (around b.U (z i))))
          (fun _=>-(θ i*p.σ))
        let f := actual (R i x).2 (q i) (z i) α
        buffer j⊆points b.U→(R i x).1=q i→MapsTo f (halfDisk (radius a)) (buffer j)→
        MapsTo f (halfDisk (radius a)) (points (B x))→
        ∀ u∈Ioo 0 (radius a),OddAcrossHyp[u,hvalue (M x-back (M₀ i x))∘f] := by
  intro p s Z B R A
  letI : IsProbabilityMeasure P := hf.2.2.1
  have hp : p.good := by
    refine ⟨hf.1.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hf.1.2]
  have hh := hf.2.2.2.1.1
  obtain ⟨M,M₀,hM,hB,hGa,hInd⟩ := simultaneous_means hb hAbs k z θ h γ hγ hf hPD q N
  refine ⟨M,M₀,hM,hB,?_,?_⟩
  · exact ae_all_iff.2 fun i=>(hInd i).2.2.2.2.mono fun _ hx=>hx.1
  refine ae_all_iff.2 fun i=>ae_all_iff.2 fun α=>ae_all_iff.2 fun a=>ae_all_iff.2 fun j=>?_
  by_cases hJ : buffer j⊆points b.U
  · let back := pullAdd b.U (invFunOn (fun w=>w+z i) (points (around b.U (z i))))
      (fun _=>-(θ i*p.σ))
    obtain ⟨hR,hLe,hSplit,hSub,hGround⟩ := hInd i
    have hSample : RaySample b p P (z i) (θ i) h (fun x=>γ x i) := hf.2.2.2.2.1 i
    have hGood := clipped_prefix_geometry (hPD i) hp (sample_geometry hb hp hSample (hPD i)) (q i) (N i)
    obtain ⟨E,f,hE,hRec,hElig,hBank⟩ := exists_eligible_reader (z i) (q i) α a j hJ hR hGood
    have hBank' := (ae_restrict_iff' ((N21_3.readSigma_le P (R i)) E hE)).2
      (hBank.mono fun _ hx he=>(hx he).1)
    have hOdd := splitMean_oddAcross_on_eligible P b hLe hGa h (back∘M₀ i) M
      (A i) B f (radius a) hh hSub hSplit hM.1 hRec hE hBank'
    filter_upwards [hElig,hBank,hOdd] with x he hc ho
    intro _ ht hMap hAvoid u hu
    have hx := he.2 ⟨ht,hMap⟩
    have hEq := (hc hx).2
    obtain ⟨g,hg,hgEq,hgOdd⟩ := ho hx (hAvoid.congr hEq.symm) u hu
    refine ⟨g,hg,?_ ,hgOdd⟩
    intro w hw
    have heq := hEq ⟨hw.1,ball_subset_ball hu.2.le hw.2⟩
    simpa [Function.comp_apply,heq] using hgEq hw
  · exact ae_of_all _ fun _ h=>False.elim (hJ h)

end IGBlueprint.Lib.N27_5CommonBankMeans

#print axioms IGBlueprint.Lib.N27_5CommonBankMeans.clipped_prefix_geometry
#print axioms IGBlueprint.Lib.N27_5CommonBankMeans.simultaneous_bank_means
