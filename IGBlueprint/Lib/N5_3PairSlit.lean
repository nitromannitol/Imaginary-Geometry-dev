import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.S04Path
import IGBlueprint.Lib.N25_2

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N5_3
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def pairSlit (L R : Curve) : Set ℂ := H ∩ (L.finiteTrace ∪ R.finiteTrace)

def pairWindow (L R : Curve) : Window := win (H \ pairSlit L R)

theorem pairSlit_closed (L R : Curve) : IsOpen (H \ pairSlit L R) := by
  have hL : IsClosed L.finiteTrace := (N9_8.isClosed_trace L).preimage OnePoint.continuous_coe
  have hR : IsClosed R.finiteTrace := (N9_8.isClosed_trace R).preimage OnePoint.continuous_coe
  have he : H \ pairSlit L R = H \ (L.finiteTrace ∪ R.finiteTrace) := by
    ext z; simp [pairSlit]
  rw [he]
  exact N1_1.isOpen_H.sdiff (hL.union hR)

theorem points_pairWindow (L R : Curve) : points (pairWindow L R) = H \ pairSlit L R :=
  (pairSlit_closed L R).interior_eq

private theorem measurable_trace_hit {U : Set Sph} (hU : IsOpen U) :
    MeasurableSet {c : Curve | (U ∩ c.trace).Nonempty} := by
  have he : {c : Curve | (U ∩ c.trace).Nonempty} =
      ⋃ q : ℚ, {c : Curve | c.run q ∈ U} := by
    ext c
    constructor
    · rintro ⟨z,hzU,hz⟩
      rw [N4_1.trace_eq_closure] at hz
      obtain ⟨z',hz'U,⟨q,rfl⟩⟩ := mem_closure_iff.1 hz U hU hzU
      exact mem_iUnion.2 ⟨q,hz'U⟩
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.1 h
      exact ⟨_,hq,N9_8.run_mem_trace c q⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (N1_1.measurable_run q) hU.measurableSet

/-- The complement of the two traces is a measurable observed window. -/
theorem measurable_pairWindow : Measurable (fun z : Curve × Curve => pairWindow z.1 z.2) := by
  apply measurable_generateFrom
  rintro S ⟨U,hU,rfl⟩
  have hE : IsOpen (pt '' (U ∩ H)) := OnePoint.isOpenMap_coe _ (hU.inter N1_1.isOpen_H)
  have he : (fun z : Curve × Curve => pairWindow z.1 z.2) ⁻¹' {V : Window | (U \ points V).Nonempty} =
    {z | (U \ H).Nonempty} ∪
      Prod.fst ⁻¹' {c : Curve | (pt '' (U ∩ H) ∩ c.trace).Nonempty} ∪
      Prod.snd ⁻¹' {c : Curve | (pt '' (U ∩ H) ∩ c.trace).Nonempty} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq,mem_union,points_pairWindow,pairSlit,Set.Nonempty,Set.mem_sdiff,mem_inter_iff,mem_image]
    constructor
    · rintro ⟨x,hx,h⟩
      by_cases hh : x ∈ H
      · have ht : pt x ∈ z.1.trace ∪ z.2.trace := by
          by_contra hn
          exact h ⟨hh,fun h => hn h.2⟩
        rcases ht with hl | hr
        · exact Or.inl (Or.inr ⟨_,⟨x,⟨hx,hh⟩,rfl⟩,hl⟩)
        · exact Or.inr ⟨_,⟨x,⟨hx,hh⟩,rfl⟩,hr⟩
      · exact Or.inl (Or.inl ⟨x,hx,hh⟩)
    · rintro ((⟨x,hx,hh⟩ | ⟨_,⟨x,⟨hx,hh⟩,rfl⟩,ht⟩) | ⟨_,⟨x,⟨hx,hh⟩,rfl⟩,ht⟩)
      · exact ⟨x,hx,fun h => hh h.1⟩
      · exact ⟨x,hx,fun h => h.2 ⟨hh,Or.inl ht⟩⟩
      · exact ⟨x,hx,fun h => h.2 ⟨hh,Or.inr ht⟩⟩
  rw [he]
  exact ((MeasurableSet.const _).union (measurable_fst (measurable_trace_hit hE))).union
    (measurable_snd (measurable_trace_hit hE))

/-- The actual field restriction outside the two traces is a measurable
patch, with its variable domain included in the observation. -/
def pairPatch (z : Curve × Curve × HField) : Patch :=
  slitRecord (pairSlit z.1 z.2.1) z.2.2

theorem measurable_pairPatch : Measurable pairPatch := by
  classical
  apply measurable_comap_iff.2
  let f : Curve × Curve × HField → Curve × Curve := fun z => (z.1,z.2.1)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  have hW : Measurable (fun z : Curve × Curve × HField => pairWindow z.1 z.2.1) := by
    change Measurable ((fun z : Curve × Curve => pairWindow z.1 z.2) ∘ f)
    exact measurable_pairWindow.comp hf
  refine hW.prodMk (measurable_pi_iff.2 fun φ => ?_)
  have hT : MeasurableSet {z : Curve × Curve × HField | tsupport φ ⊆ points (pairWindow z.1 z.2.1)} :=
    hW (N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact)
  have he : (fun z => Patch.read (pairPatch z) φ) =
      fun z : Curve × Curve × HField => if tsupport φ ⊆ points (pairWindow z.1 z.2.1)
        then z.2.2 (asTest hWin φ) else 0 := by
    funext z
    let V := pairWindow z.1 z.2.1
    have hV : V ≤ hWin := by
      intro x hx
      exact (show x ∈ H \ pairSlit z.1 z.2.1 from points_pairWindow _ _ ▸ hx).1
    change (if tsupport φ ⊆ points V then (restrictField V z.2.2) (asTest V φ) else 0) =
      if tsupport φ ⊆ points V then z.2.2 (asTest hWin φ) else 0
    split_ifs with h
    · rw [N4_7.restrictField_apply hV]
      congr 1
      let ψ : Test V := ⟨φ,φ.contDiff,φ.hasCompactSupport,h⟩
      have hψ : asTest V φ = ψ := by
        ext x
        exact N4_7.asTest_apply (show V ≤ V from le_rfl) ψ x
      let ψ' : HTest := ⟨φ,φ.contDiff,φ.hasCompactSupport,h.trans hV⟩
      have hψ' : asTest hWin φ = ψ' := by
        ext x
        exact N4_7.asTest_apply (show hWin ≤ hWin from le_rfl) ψ' x
      rw [hψ,hψ']
      ext x
      exact N4_7.asTest_apply hV ψ x
    · rfl
  rw [he]
  exact Measurable.ite hT ((N25_2.measurable_eval _).comp measurable_snd.snd) measurable_const

end IGBlueprint.Lib.N5_3
