import IGBlueprint.Lib.N28_1BankMesh
import IGBlueprint.Lib.N23_1CoverReflection

/-! The oriented original-circle bank conclusion, its reflection and
its restriction to earlier horizons. This is the exact radial part of
PlaneRay.retained. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N28_1BankOutcome
open N23_1 N28_1BankState N28_1BankMesh

def BankOutcome (W : Angle) (e : Side) (t : ℝ≥0) : Prop :=
  ∃ ε∈Ioo (0:ℝ) (2*π),
    (∀ v∈Ioo 0 ε,cis (W 0-e.sign*v)∈closure (radialDomain W t) ∧
      cis (W 0-e.sign*v)∉radialTip W '' Icc 0 t) ∧
    ∃ c : ℝ≥0→ℝ,StrictMonoOn c (hits W t) ∧
      ∀ u∈hits W t,c u∈Ioo 0 (2*π-ε) ∧ radialTip W u=cis (W 0+e.sign*c u)

theorem right_outcome {W g : Angle} {t : ℝ≥0} (hgen : diskGenerated W t)
    (h0 : diskGenerated W 0) (h : BankState W g t) : BankOutcome W .right t := by
  simpa [BankOutcome,Side.sign] using retained_of_bank hgen h0 h

/-- Reflection of the actual radial domain is the conjugated domain. -/
theorem radialDomain_neg_eq (W : Angle) (t : ℝ≥0) :
    radialDomain (fun s=>-W s) t=conj '' radialDomain W t := by
  ext z
  constructor
  · rintro ⟨y,hy⟩
    have hy' := N20_2.diskSol_conj hy
    have hn : (fun s=>-(-W s))=W := by funext s;simp
    rw [hn] at hy'
    exact ⟨conj z,⟨_,hy'⟩,Complex.conj_conj z⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := hz
    exact ⟨_,N20_2.diskSol_conj hy⟩

/-- The same bank conclusion for the opposite force orientation is the
literal conjugate of the rightward conclusion. -/
theorem left_outcome_of_reflection {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : ∀ r≤t,diskGenerated W r) (h : BankOutcome (fun u=>-W u) .right t) :
    BankOutcome W .left t := by
  let V : Angle := fun u=>-W u
  have hgen (r : ℝ≥0) (hr : r≤t) := diskGenerated_neg hW hg hr
  have htip (r : ℝ≥0) (hr : r≤t) : radialTip V r=conj (radialTip W r) :=
    N20_2.radialTip_neg (hg r hr) (hgen r hr)
  have hcis (v : ℝ) : cis (V 0-v)=conj (cis (W 0+v)) := by
    rw [show V 0-v=-(W 0+v) by dsimp [V];ring,N20_2.cis_neg_eq_conj]
  have hcis' (v : ℝ) : cis (V 0+v)=conj (cis (W 0-v)) := by
    rw [show V 0+v=-(W 0-v) by dsimp [V];ring,N20_2.cis_neg_eq_conj]
  have hDom : closure (radialDomain V t)=conj '' closure (radialDomain W t) := by
    rw [radialDomain_neg_eq]
    exact (Complex.conjCLE.toHomeomorph.image_closure _).symm
  have hHits : hits V t=hits W t := by
    ext r
    constructor <;> intro hr
    · refine ⟨hr.1,?_⟩
      have hh := mem_sphere_zero_iff_norm.1 hr.2
      rw [htip r hr.1.2,Complex.norm_conj] at hh
      exact mem_sphere_zero_iff_norm.2 hh
    · refine ⟨hr.1,?_⟩
      rw [htip r hr.1.2,mem_sphere_zero_iff_norm,Complex.norm_conj]
      exact mem_sphere_zero_iff_norm.1 hr.2
  obtain ⟨ε,hε,hB,c,hc,hRead⟩ := h
  refine ⟨ε,hε,?_,c,by rwa [←hHits],?_⟩
  · intro v hv
    have hEq : cis (W 0-Side.left.sign*v)=cis (W 0+v) := by simp [Side.sign]
    have hm := hB v hv
    simp only [Side.sign,one_mul] at hm
    rw [hcis,hDom] at hm
    rw [hEq]
    refine ⟨?_,?_⟩
    · obtain ⟨z,hz,he⟩ := hm.1
      exact Complex.conjCLE.injective he ▸ hz
    · rintro ⟨r,hr,he⟩
      exact hm.2 ⟨r,hr,by rw [htip r hr.2,he]⟩
  · intro r hr
    have hr' : r∈hits V t := hHits.symm ▸ hr
    obtain ⟨hcr,hEq⟩ := hRead r hr'
    simp only [Side.sign,one_mul] at hEq
    rw [htip r hr.1.2,hcis'] at hEq
    refine ⟨hcr,?_⟩
    simpa [Side.sign] using Complex.conjCLE.injective hEq

/-- Accessibility, avoided trace and ordered contacts at a later
horizon descend to every earlier horizon. -/
theorem BankOutcome.mono {W : Angle} {e : Side} {s t : ℝ≥0}
    (hs : diskGenerated W s) (ht : diskGenerated W t) (hst : s≤t)
    (h : BankOutcome W e t) : BankOutcome W e s := by
  obtain ⟨ε,hε,hB,c,hc,hRead⟩ := h
  have hTrace : radialTip W '' Icc 0 s⊆radialTip W '' Icc 0 t := image_mono (Icc_subset_Icc_right hst)
  have hHits : hits W s⊆hits W t := fun _ hr=>⟨⟨hr.1.1,hr.1.2.trans hst⟩,hr.2⟩
  refine ⟨ε,hε,fun v hv=>⟨closure_mono (radialDomain_mono_of_generated hs ht hst) (hB v hv).1,
    fun hv'=> (hB v hv).2 (hTrace hv')⟩,c,hc.mono hHits,fun u hu=>hRead u (hHits hu)⟩

end IGBlueprint.Lib.N28_1BankOutcome

#print axioms IGBlueprint.Lib.N28_1BankOutcome.BankOutcome
#print axioms IGBlueprint.Lib.N28_1BankOutcome.right_outcome
#print axioms IGBlueprint.Lib.N28_1BankOutcome.radialDomain_neg_eq
#print axioms IGBlueprint.Lib.N28_1BankOutcome.left_outcome_of_reflection
#print axioms IGBlueprint.Lib.N28_1BankOutcome.BankOutcome.mono
