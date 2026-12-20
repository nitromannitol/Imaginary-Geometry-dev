import IGBlueprint.Lib.N5_2InteriorContact
import IGBlueprint.Lib.N5_2X

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE IGBlueprint.Lib.N5_2L

/-- For ready words the actual conull pair satisfies the interior
contact assertion simultaneously for every eligible incident pocket. -/
theorem ae_ready_pocket_contact {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) (huv : u≠v) {b : Steps} (hb : b.valid)
    {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready)
    {A B : Ω → Curve} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    (h₁ : IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : IsFlowLine k b.value b.changes v θ P h η₂ ζ₂)
    (hAe : ∀ᵐ ω ∂P,A ω=completedTrace (η₁ ω) (ζ₁ ω))
    (hBe : ∀ᵐ ω ∂P,B ω=completedTrace (η₂ ω) (ζ₂ ω)) :
    ∀ᵐ ω ∂P, ∀ p : Pocket,
      p.ofChord ((A ω).map (translate (-u))) → (p.last<1 ∨ (b.word k u θ).legal) →
      realPt (v-u)∈p.base →
      (∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum s |z|) →
      ∃ s t, IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t ∧
        (s:ℝ≥0∞)<ζ₁ ω ∧ (t:ℝ≥0∞)<ζ₂ ω ∧ η₁ ω s∈H ∧
        pt (η₁ ω s-u)∈bank p.chart p.side.opp := by
  obtain ⟨side,hside⟩ : ∃ side : Side,v-u∈side.ray := by
    rcases N4_5H.ray_cases .right (sub_ne_zero.mpr huv.symm) with h|h
    · exact ⟨.right,h⟩
    · exact ⟨.left,h⟩
  filter_upwards [hAe,hBe,ae_continuousOn h₁,ae_continuousOn h₂,
    ae_transient hk.1 hu.1 h₁,ae_transient hk.1 hv.1 h₂,
    ae_flow_completion hk hu h₁,ae_flow_completion hk hv h₂,
    ae_avoid_other_seed hk huv hb hh h₁ h₂,ae_avoid_other_seed hk huv.symm hb hh h₂ h₁,
    ae_real_reading hk hb hh h₁,ae_real_reading hk hb hh h₂,
    ae_actual_bank_closing hk h41 hb hu hv hside hA hB,
    ae_chronological_contact hk huv hb hh h₁ h₂] with ω hAe hBe hco₁ hco₂ htr₁ htr₂ hcomp₁ hcomp₂ hmiss₁ hmiss₂ hread₁ hread₂ hEvent hfc
  have eA : (A ω).map (translate (-u))=completedTrace (fun q=>η₁ ω q-u) (ζ₁ ω) := by
    rw [hAe,map_translate_ct ⟨hco₁,htr₁⟩]
  have eB : (B ω).map (translate (-v))=completedTrace (fun q=>η₂ ω q-v) (ζ₂ ω) := by
    rw [hBe,map_translate_ct ⟨hco₂,htr₂⟩]
  rw [eA,eB] at hEvent
  obtain ⟨hr₁,hi₁,hpos₁,hzero₁,hS₁,hstart₁,hhalf₁,hterminal₁,hcomp₁⟩ := hcomp₁
  obtain ⟨hr₂,hi₂,hpos₂,hzero₂,hS₂,hstart₂,hhalf₂,hterminal₂,hcomp₂⟩ := hcomp₂
  intro p hp helig hbase hstrict
  rw [eA] at hp
  have hs : side=p.side := N6_6.side_eq_of_sign hside (N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hbase))
  subst side
  let c := completedTrace (fun q=>η₁ ω q-u) (ζ₁ ω)
  let d := completedTrace (fun q=>η₂ ω q-v) (ζ₂ ω)
  have hI := incident_read_of_pocket hS₁ hp hbase
  have hstrict' : measuredBaseLegal p.side (v-u) (b.word k v θ) c := by
    intro r side hr hbase'
    rw [hI.2.1] at hbase'
    exact hstrict side r hr (by simpa only [add_sub_assoc] using hbase')
  have hcontact := hEvent.1 hI.1 (by rw [hI.2.2.2.1]; exact helig) hstrict'
  rw [hI.2.2.1,hI.2.2.2.1] at hcontact
  let z := firstPhysical (v-u) c d
  have hz : z≠pole := by
    intro he
    obtain ⟨ht,hr⟩ := N17_2Step.firstTime_spec hcontact.1
    have h := pole_only_terminal hr₁ hS₁ ht (hr.trans he)
    exact (hcontact.2.2.trans_le hp.2.2.1).ne h
  obtain ⟨x,hx⟩ : ∃ x : ℂ,z=pt x := by
    generalize he : z=w at hz ⊢
    induction w using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe x => exact ⟨x,rfl⟩
  obtain ⟨s,hs,hsx⟩ := capacity_of_finiteTrace hr₁ (show pt x∈c.trace from hx ▸ hcontact.1)
  let r := d.firstTime (c.map (translate (-(↑(v-u):ℂ)))).trace
  have hrun : d.run r=pt (x-(↑(v-u):ℂ)) := by
    have hEq : translate (↑(v-u):ℂ) (d.run r)=pt x := hx
    apply translate_injective (↑(v-u):ℂ)
    rw [hEq]
    change pt x=pt (x-↑(v-u)+↑(v-u))
    rw [sub_add_cancel]
  obtain ⟨t,ht,htx⟩ := capacity_of_finiteTrace hr₂ (show pt (x-(↑(v-u):ℂ))∈d.trace from hrun ▸ N9_8.run_mem_trace d r)
  have heq : η₁ ω s=η₂ ω t := by push_cast at htx; linear_combination hsx-htx
  obtain ⟨s₀,t₀,hfc₀⟩ := hfc ⟨s,t,hs,ht,heq⟩
  have hInside := interior_of_bank_closing hk hb hfc₀ hr₁ hr₂ hi₁ hi₂ hpos₁ hpos₂
    (sub_eq_zero.1 hzero₁) (sub_eq_zero.1 hzero₂) (hmiss₁ hpos₂) (hmiss₂ hpos₁) hread₁.1
    (hread₂.2 hpos₂) hp hbase hcomp₁ hcomp₂ hstart₂ hhalf₂
    (fun hz=>by simpa using hterminal₂ hz) hEvent.1 helig hstrict hEvent.2
  exact ⟨s₀,t₀,hfc₀,hInside⟩

end IGBlueprint.Lib.N5_2
