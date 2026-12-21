import IGBlueprint.Lib.N3_2VisitPhysical
import IGBlueprint.Lib.N3_2BankLevel
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B
open Sec7.Lemma71L
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The actual chart sends the physical neighbor visits through its
relative visit clock onto exactly the interior normalized prefix. -/
theorem physical_prefix_chart_image {R : ℝ≥0→ℂ} {c y : Curve} {p : Pocket} (hp : p.ofChord c)
    (hB : (p.branch y).Simple ∧ halfChord (p.branch y)) {κ : ℝ→ℝ}
    (hκ : IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R
      (fun v=>properParam (p.branch y) v.toNNReal) κ)
    (hchart : ∀ v : ℝ,p.chart (pt (properParam (p.branch y) v.toNNReal))=pt (R (κ v).toNNReal))
    {u : ℝ} (hu : 0≤u) :
    (fun z=>value (InverseOn p.chart (closure half) (pt z))) '' (R '' Icc 0 (κ u).toNNReal ∩ (p.dom:Set ℂ)) =
      ((fun v=>properParam (p.branch y) v.toNNReal) '' Icc 0 u)∩IGBlueprint.H := by
  let B := p.branch y
  let Γ : ℝ→ℂ := fun v=>properParam B v.toNNReal
  let Ψ : ℂ→ℂ := fun z=>value (InverseOn p.chart (closure half) (pt z))
  have hpt (v : ℝ) : pt (Γ v)∈closure half := hB.2.2.2 (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _)
  have hκ0 : 0≤κ u := hκ.2.2.1.trans (hκ.2.1.monotoneOn (mem_Ici.2 le_rfl) hu hu)
  have he (v : ℝ) : Ψ (R (κ v).toNNReal)=Γ v := by
    change value (InverseOn p.chart (closure half) (pt (R (κ v).toNNReal)))=Γ v
    rw [←hchart v,N6_6Branch.inverse_at hp (hpt v)]
    rfl
  have hin (v : ℝ) : R (κ v).toNNReal∈p.dom ↔ Γ v∈IGBlueprint.H := by
    constructor
    · intro hz
      have hm : pt (R (κ v).toNNReal)∈onSphere p.dom := ⟨_,hz,rfl⟩
      rw [←N9_8.image_half hp] at hm
      obtain ⟨z,hz,he'⟩ := hm
      have hq : z=pt (Γ v) := hp.2.2.2.2.1.2 (subset_closure hz) (hpt v) (he'.trans (hchart v).symm)
      rw [hq] at hz
      exact N1_1.pt_mem_half_iff.1 hz
    · intro hz
      have hm : p.chart (pt (Γ v))∈onSphere p.dom := by rw [←N9_8.image_half hp]; exact mem_image_of_mem _ (N6_6.pt_mem_half hz)
      rw [hchart v] at hm
      obtain ⟨z,hz,he'⟩ := hm
      exact (OnePoint.coe_injective he') ▸ hz
  ext z
  constructor
  · rintro ⟨_,⟨⟨t,ht,rfl⟩,htC⟩,rfl⟩
    obtain ⟨v,hv,hve⟩ := hκ.2.2.2.2.1 t htC
    have hle : v≤u := by
      by_contra hn
      have hlt := hκ.2.1 hu hv (lt_of_not_ge hn)
      rw [hve] at hlt
      have h := NNReal.coe_le_coe.2 ht.2
      rw [Real.coe_toNNReal _ hκ0] at h
      exact h.not_gt hlt
    have htv : (κ v).toNNReal=t := by rw [hve,Real.toNNReal_coe]
    change Ψ (R t)∈Γ '' Icc 0 u∩IGBlueprint.H
    rw [←htv,he]
    exact ⟨⟨v,⟨hv,hle⟩,rfl⟩,(hin v).1 (by rwa [htv])⟩
  · rintro ⟨⟨v,hv,rfl⟩,hvH⟩
    have hle := hκ.2.1.monotoneOn hv.1 hu hv.2
    refine ⟨R (κ v).toNNReal,⟨⟨(κ v).toNNReal,⟨zero_le,Real.toNNReal_mono hle⟩,rfl⟩,(hin v).2 hvH⟩,he v⟩

/-- A mapped unbounded component after a finite relative prefix is a
union of components of the full physical stopped union complement.
Only the component property of the old holder pocket and the actual
charted prefix image are used. -/
theorem charted_prefix_component_cover {C L R A : Set ℂ} {ψ : ℂ→ℂ}
    (hC : ∃ z∈QuantumZipper.H\L,C=connectedComponentIn (QuantumZipper.H\L) z)
    (hψc : ContinuousOn ψ C) (hψH : MapsTo ψ C QuantumZipper.H) (hψi : InjOn ψ C)
    (hA : IsClosed A) (hR : ψ '' (R∩C)=A∩QuantumZipper.H) :
    let Q := {z∈C | ψ z∈QuantumZipper.H\fillH A}
    Q⊆QuantumZipper.H\((L∪R)∩QuantumZipper.H) ∧
      ∀ z∈Q,connectedComponentIn (QuantumZipper.H\((L∪R)∩QuantumZipper.H)) z⊆Q := by
  obtain ⟨a,ha,hCa⟩ := hC
  have hCH : C⊆QuantumZipper.H\L := by rw [hCa]; exact connectedComponentIn_subset _ _
  let K := QuantumZipper.H\((L∪R)∩QuantumZipper.H)
  let Q := {z∈C | ψ z∈QuantumZipper.H\fillH A}
  have hQ : Q⊆K := by
    intro z hz
    refine ⟨(hCH hz.1).1,?_⟩
    rintro ⟨hzL|hzR,hzH⟩
    · exact (hCH hz.1).2 hzL
    · have hmem : ψ z∈A∩QuantumZipper.H := by rw [←hR]; exact mem_image_of_mem _ ⟨hzR,hz.1⟩
      exact (HalfPlaneSep.H_diff_fillH_subset_H_diff hA hz.2).2 hmem.1
  refine ⟨hQ,fun z hz=>?_⟩
  have hK : K⊆QuantumZipper.H\L := fun w hw=>⟨hw.1,fun h=>hw.2 ⟨Or.inl h,hw.1⟩⟩
  have hsub : connectedComponentIn K z⊆C := by
    have he : connectedComponentIn (QuantumZipper.H\L) z=connectedComponentIn (QuantumZipper.H\L) a := (connectedComponentIn_eq (hCa ▸ hz.1)).symm
    rw [hCa,←he]
    exact connectedComponentIn_mono _ hK
  have hmap : MapsTo ψ (connectedComponentIn K z) (QuantumZipper.H\A) := by
    intro w hw
    have hwC := hsub hw
    refine ⟨hψH hwC,?_⟩
    intro hwA
    have hm : ψ w∈ψ '' (R∩C) := by rw [hR]; exact ⟨hwA,hψH hwC⟩
    obtain ⟨v,hv,he⟩ := hm
    have hvw : v=w := hψi hv.2 hwC he
    have hwK := connectedComponentIn_subset _ _ hw
    exact hwK.2 ⟨Or.inr (hvw ▸ hv.1),hwK.1⟩
  intro w hw
  have hcon : IsPreconnected (ψ '' connectedComponentIn K z) := isPreconnected_connectedComponentIn.image _ (hψc.mono hsub)
  have hcc := hcon.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn (hQ hz))) hmap.image_subset
  exact ⟨hsub hw,HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH hA hz.2 (hcc (mem_image_of_mem _ hw))⟩

end IGBlueprint.Lib.N3_2
