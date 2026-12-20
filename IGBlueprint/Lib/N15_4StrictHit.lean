import IGBlueprint.Lib.N5_2FlowCompletion
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2StrictRealRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- A successful target test in the constant-height launch interval is reached
at a positive strictly live capacity time, and its whole capacity prefix
is in the prescribed tube. -/
theorem ae_strict_test_hit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x b r R : ℝ} (hk : flowing k) (hb : b∈Ioo 0 (2*lam k)) (hR : r<R)
    {D : Steps} (hD : D.valid) (hh : ∀ y∈Ioo (x-R) (x+R),D.value y=b-lam k)
    {H₀ : Ω → HField} (hH : IsGFFWithBoundaryData P H₀ D.value D.changes)
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hη : IsFlowLine k D.value D.changes x 0 P H₀ η ζ)
    (hw : (D.word k x 0).ready) {E : Set ℝ} (he : E⊆Ioo x (x+r)) {U : Set ℂ} :
    ∀ᵐ ω ∂P, (∃ s∈unitInterval,(completedTrace (η ω) (ζ ω)).run s∈realPt '' E ∧
      (completedTrace (η ω) (ζ ω)).run '' Icc 0 s⊆pt '' U) →
      ∃ t : ℝ≥0,0<t ∧ (t:ℝ≥0∞)<ζ ω ∧ (∃ y∈E, η ω t=(y:ℂ)) ∧
        η ω '' Icc 0 t⊆U := by
  filter_upwards [ae_flow_completion hk hw hη,ae_continuousOn hη,ae_transient hk.1 hw.1 hη,
    Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hη,
    ae_real_reading hk hD hH hη] with ω hcomp hc ht hinj hread
  -- The original (not centered) completed trace has the same canonical capacity clock properties.
  have hr : Regular (η ω) (ζ ω) := ⟨hc,ht⟩
  have hpos : 0<ζ ω := hcomp.2.2.1
  have hstart : η ω 0=(x:ℂ) := sub_eq_zero.1 hcomp.2.2.2.1
  have hL := ct_capacity_positive hr hinj hpos
  have hs := ct_simple hr hinj hL
  rintro ⟨s,hsI,⟨y,hy,hyhit⟩,hT⟩
  obtain ⟨t,htt,hte⟩ := capacity_of_finiteTrace hr (show pt (y:ℂ) ∈(completedTrace (η ω) (ζ ω)).trace from
    by rw [show pt (y:ℂ) = (completedTrace (η ω) (ζ ω)).run s from hyhit]; exact N9_8.run_mem_trace _ s)
  have hyI := he hy
  have htpos : 0<t := by
    by_contra! hn
    have ht0 : t=0 := le_antisymm hn bot_le
    rw [ht0,hstart] at hte
    exact hyI.1.ne (Complex.ofReal_injective hte)
  have hstrict : (t:ℝ≥0∞)<ζ ω := by
    by_contra! hn
    have heq := le_antisymm htt hn
    have hfin : ζ ω≠⊤ := heq.symm ▸ ENNReal.coe_ne_top
    have ht_eq : t=(ζ ω).toNNReal := by rw [←heq,ENNReal.toNNReal_coe]
    have hbad := (hread.2 hpos hfin y (ht_eq ▸ hte)).2 hyI.1
    have hR' : y<x+R := hyI.2.trans (by linarith)
    have hl := Sec4.rightLim_eq_of_forall hR' (fun z hz => hh z ⟨by linarith [hyI.1,hz.1,hR],hz.2⟩)
    rw [zero_mul,add_zero,hl] at hbad
    change (b-lam k)/lam k-1≤ -2 at hbad
    have hLam : 0<lam k := Sec4.sleLambda_pos hk.1
    have hb' := (div_le_iff₀ hLam).mp (show (b-lam k)/lam k≤-1 by linarith)
    linarith [hb.1]
  have hsclock : (capacityClock (η ω) (ζ ω) t : ℝ)=s :=
    hs (capacityClock (η ω) (ζ ω) t).property hsI (by rw [capacityClock_run hr hL htt,hte]; exact hyhit)
  refine ⟨t,htpos,hstrict,?_,?_⟩
  · exact ⟨y,hy,hte⟩
  · rintro z ⟨v,hv,rfl⟩
    have hvc := capacityClock_mono (η ω) (ζ ω) hv.2
    have hvζ : (v:ℝ≥0∞)≤ζ ω := (ENNReal.coe_le_coe.2 hv.2).trans htt
    have hz := hT ⟨capacityClock (η ω) (ζ ω) v,⟨(capacityClock (η ω) (ζ ω) v).property.1,
      hsclock ▸ hvc⟩,capacityClock_run hr hL hvζ⟩
    obtain ⟨z,hz,hze⟩ := hz
    exact (OnePoint.coe_injective hze) ▸ hz

end IGBlueprint.Lib.N15_4
