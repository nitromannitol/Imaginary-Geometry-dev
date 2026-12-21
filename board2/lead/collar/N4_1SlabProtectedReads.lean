import IGBlueprint.Lib.N4_1StoppedReads
import IGBlueprint.Lib.N4_1SlabClockRead
import IGBlueprint.Lib.N4_1SlabAdapted

/-! Protected deterministic-time observations of the real coordinates
and chart derivatives suffice for the adapted stopped slab. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

private theorem protected_reads {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℝ → Ω → E} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hm : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator (Y t)))
    (hc : ∀ ω, ContinuousOn (fun u => Y u ω) (Icc 0 (σ ω : ℝ))) :
    StronglyAdapted 𝓕 (fun t ω => Y (cut (σ ω) t) ω) :=
  (adapted_stopped_reads hσ hm (fun ω => (hc ω).comp NNReal.continuous_coe.continuousOn
    (fun u hu => ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩))).stronglyAdapted

theorem Observed.of_protected_reads {R : Ω → ℝ → ℝ}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hw : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).w t))
    (hv : ∀ i, ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).v t i))
    (hW : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).W ((p ω).s t)))
    (hV : ∀ i, ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).V ((p ω).s t) i))
    (ha : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).a t))
    (hsecond : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω =>
      deriv (deriv ((p ω).f t)) ((p ω).w t)))
    (hr : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => R ω t))
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ))) :
    Observed 𝓕 p R := by
  have ha' : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t) := by
    refine protected_reads (Y := fun t ω => (p ω).a t) hσ ha fun ω => ?_
    have hc : ContinuousOn (fun t : ℝ => (p ω).a (cut (σ ω) t.toNNReal)) (Icc 0 (σ ω : ℝ)) :=
      ((p ω).cont_slope.comp continuous_real_toNNReal).continuousOn
    exact hc.congr fun t ht => by dsimp only; rw [cut_real le_rfl ht]
  refine ⟨hσ,protected_reads (Y := fun t ω => (p ω).w t) hσ hw (fun ω => (p ω).cont),
    fun i => protected_reads (Y := fun t ω => (p ω).v t i) hσ (hv i) (fun ω => ?_),
    protected_reads (Y := fun t ω => (p ω).W ((p ω).s t)) hσ hW (fun ω => (p ω).mapped_cont),
    fun i => protected_reads (Y := fun t ω => (p ω).V ((p ω).s t) i) hσ (hV i) (fun ω => ?_),
    adapted_clock_of_slope hσ ha',ha',protected_reads (Y := fun t ω => deriv (deriv ((p ω).f t)) ((p ω).w t)) hσ hsecond (fun ω => ?_),
    protected_reads (Y := fun t ω => R ω t) hσ hr hRc⟩
  · have h := ((p ω).ac i).continuousOn
    rwa [uIcc_of_le (σ ω).coe_nonneg] at h
  · have hI := ((p ω).image_force i).1
    have h0 := (p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)
    have hC := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    rw [uIcc_of_le h0.1] at hC
    have h' : ContinuousOn (fun u => (p ω).V u i) (Icc 0 ((p ω).s (σ ω))) :=
      (continuousOn_const.add hC).congr fun u hu => ((p ω).image_force i).2.1 u hu
    exact h'.comp (p ω).clock (fun t ht => (p ω).clock_mem ht)
  · exact (p ω).second.comp
      (continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn (p ω).cont))
      (fun t ht => ⟨ht,(p ω).driver_mem t ht⟩)

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.of_protected_reads
