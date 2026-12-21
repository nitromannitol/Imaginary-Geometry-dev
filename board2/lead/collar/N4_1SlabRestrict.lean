import IGBlueprint.Lib.N4_1SlabProtectedReads

/-! The same compact chart and force system can be stopped earlier.
The restriction keeps the actual chart, force paths and clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T) {S : ℝ≥0}

def restrict (h : S ≤ T) : SharedSlab ι S where
  O := p.O
  left := p.left
  right := p.right
  s := p.s
  a := p.a
  f := p.f
  w := p.w
  W := p.W
  v := p.v
  V := p.V
  opened := p.opened
  convex := p.convex
  interior := p.interior
  driver := p.driver.mono_left (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  forces := fun i => (p.forces i).mono_left (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  clock := p.clock.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  start := p.start
  speed := fun t ht => p.speed t ⟨ht.1,ht.2.trans_le (NNReal.coe_le_coe.2 h)⟩
  cont := p.cont.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  hol := fun t ht => p.hol t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  inj := fun t ht => p.inj t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  first := p.first.mono (prod_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h)) subset_rfl)
  second := p.second.mono (prod_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h)) subset_rfl)
  slope := fun t ht => p.slope t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  positive := fun t ht => p.positive t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  mapped := fun t ht => p.mapped t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  marks := fun t ht i => p.marks t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩ i
  ac := fun i => (p.ac i).mono (by rw [uIcc_of_le S.coe_nonneg,uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  ode := fun i => (p.ode i).mono fun t ht hts => ht ⟨hts.1,hts.2.trans_le (NNReal.coe_le_coe.2 h)⟩
  flow := fun t ht => p.flow t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩

section Random
variable [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ τ : Ω → ℝ≥0} {a : ∀ ω, SharedSlab ι (σ ω)}
    {R : Ω → ℝ → ℝ}

private theorem protected_restrict_read {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ → Ω → E} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hle : ∀ ω, τ ω ≤ σ ω)
    (hY : StronglyAdapted 𝓕 fun t ω => Y (cut (σ ω) t) ω) :
    ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ τ ω}.indicator (Y t)) := by
  intro t
  have hG : MeasurableSet[𝓕 t] {ω | t ≤ τ ω} := by simpa only [WithTop.coe_le_coe] using hτ.measurableSet_ge t
  convert (hY t).measurable.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ {ω | t ≤ τ ω}
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    change Y t ω = Y (cut (σ ω) t) ω
    rw [cut_eq ((show t ≤ τ ω from hω).trans (hle ω))]
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]

theorem Observed.restrict (h : Observed 𝓕 a R)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hle : ∀ ω, τ ω ≤ σ ω)
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ))) :
    Observed 𝓕 (fun ω => (a ω).restrict (hle ω)) R := by
  apply Observed.of_protected_reads hτ
  · exact protected_restrict_read (Y := fun t ω => (a ω).w t) hτ hle h.w
  · intro i
    exact protected_restrict_read (Y := fun t ω => (a ω).v t i) hτ hle (h.v i)
  · exact protected_restrict_read (Y := fun t ω => (a ω).W ((a ω).s t)) hτ hle h.W
  · intro i
    exact protected_restrict_read (Y := fun t ω => (a ω).V ((a ω).s t) i) hτ hle (h.V i)
  · exact protected_restrict_read (Y := fun t ω => (a ω).a t) hτ hle h.slope
  · exact protected_restrict_read (Y := fun t ω => deriv (deriv ((a ω).f t)) ((a ω).w t)) hτ hle h.second
  · exact protected_restrict_read (Y := fun t ω => R ω t) hτ hle h.remote
  · intro ω
    exact (hRc ω).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle ω)))

end Random
end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.restrict
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.restrict
