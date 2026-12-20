import IGBlueprint.Lib.N62_4BufferedDomain
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE

/-- A bounded complementary component of a closed plane set has its
entire frontier on that set. -/
theorem frontier_component_subset {A : Set ℂ} (hA : IsClosed A) (z : ℂ) :
    frontier (connectedComponentIn Aᶜ z)⊆A := by
  let C := connectedComponentIn Aᶜ z
  have ho : IsOpen C := hA.isOpen_compl.connectedComponentIn
  intro q hq
  by_contra hqA
  obtain ⟨r,hr,hrA⟩ := Metric.isOpen_iff.mp hA.isOpen_compl q hqA
  obtain ⟨v,hv,hqv⟩ := Metric.mem_closure_iff.mp hq.1 r hr
  have hvB : v∈ball q r := mem_ball.mpr (by rwa [dist_comm])
  have hsub := (convex_ball q r).isPreconnected.subset_connectedComponentIn hvB hrA
  have he : connectedComponentIn Aᶜ z=connectedComponentIn Aᶜ v := connectedComponentIn_eq hv
  have hqC : q∈C := by
    change q∈connectedComponentIn Aᶜ z
    rw [he]
    exact hsub (mem_ball_self hr)
  exact hq.2 (ho.interior_eq.symm ▸ hqC)

/-- Filling bounded planar holes of a compact connected set gives a
compact connected full set. -/
theorem compact_fillHoles {A : Set ℂ} (hA : IsCompact A) (hc : IsPreconnected A)
    {a : ℂ} (ha : a∈A) :
    IsCompact (fillHoles A) ∧ IsPreconnected (fillHoles A) ∧
      IsPreconnected (fillHoles A)ᶜ := by
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall (0:ℂ)
  have hR0 : 0≤R := (norm_nonneg a).trans (mem_closedBall_zero_iff.mp (hR ha))
  have hEq := compl_fillHoles_eq hR hR0
  have hclosed : IsClosed (fillHoles A) := by
    rw [←isOpen_compl_iff,hEq]
    exact hA.isClosed.isOpen_compl.connectedComponentIn
  have hcompact : IsCompact (fillHoles A) :=
    (isCompact_closedBall (0:ℂ) R).of_isClosed_subset hclosed (fillHoles_subset_closedBall hR)
  refine ⟨hcompact,?_,hEq.symm ▸ isPreconnected_connectedComponentIn⟩
  refine isPreconnected_of_forall a fun y hy=>?_
  by_cases hyA : y∈A
  · exact ⟨A,subset_fillHoles A,ha,hyA,hc⟩
  let C := connectedComponentIn Aᶜ y
  have hyC : y∈C := mem_connectedComponentIn hyA
  have hCb : Bornology.IsBounded C := hy
  have hCsub : C⊆fillHoles A := fun v hv=>by
    change Bornology.IsBounded (connectedComponentIn Aᶜ v)
    rw [←connectedComponentIn_eq hv]
    exact hCb
  have hCne : C≠univ := fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hCb)
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨⟨y,hyC⟩,hCne⟩
  have hpA := frontier_component_subset hA.isClosed y hp
  have hclSub : closure C⊆fillHoles A := closure_minimal hCsub hclosed
  exact ⟨A∪closure C,union_subset (subset_fillHoles A) hclSub,
    Or.inl ha,Or.inr (subset_closure hyC),
    hc.union p hpA hp.1 isPreconnected_connectedComponentIn.closure⟩

/-- If a compact arc with connected complement is attached to a compact
set at a connected intersection, it creates no new bounded hole. -/
theorem fillHoles_append {A S : Set ℂ} (hA : IsCompact A) (hS : IsCompact S)
    (hc : IsPreconnected (A∩S)) (hSc : IsPreconnected Sᶜ) :
    fillHoles (A∪S)⊆fillHoles A∪S := by
  obtain ⟨R,hR⟩ := (hA.union hS).isBounded.subset_closedBall (0:ℂ)
  intro z hz
  by_contra hnot
  have hzA : z∉fillHoles A := fun h=>hnot (Or.inl h)
  have hzS : z∉S := fun h=>hnot (Or.inr h)
  have hzAc : z∉A := fun h=>hzA (subset_fillHoles A h)
  let p : ℂ := ((|R|+1:ℝ):ℂ)
  have hp : R<‖p‖ := by
    dsimp [p]; rw [norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith [le_abs_self R]
  have hpAS : p∉A∪S := fun h=>hp.not_ge (mem_closedBall_zero_iff.mp (hR h))
  have hnotBound : ¬Bornology.IsBounded (connectedComponentIn Aᶜ z) := hzA
  obtain ⟨q,hq,hqR⟩ : ∃ q∈connectedComponentIn Aᶜ z,R<‖q‖ := by
    by_contra! hn
    exact hnotBound ((isBounded_closedBall (x:=(0:ℂ)) (r:=R)).subset fun u hu=>mem_closedBall_zero_iff.mpr (hn u hu))
  have hqP := setOf_lt_norm_subset_connectedComponentIn (subset_union_left.trans hR) hqR hp
  have hpA : p∈connectedComponentIn Aᶜ z := (connectedComponentIn_eq hq).symm ▸ hqP
  have hpS : p∈connectedComponentIn Sᶜ z := by
    rw [hSc.connectedComponentIn hzS]
    exact fun hs=>hpAS (Or.inr hs)
  have hJ := QuantumZipper.CA.Topo.janiszewski hA hS hc
    (show z∉A∪S from fun h=>h.elim hzAc hzS) hpAS hpA hpS
  have hsub := setOf_lt_norm_subset_connectedComponentIn hR hp
  rw [←connectedComponentIn_eq hJ] at hsub
  exact not_isBounded_setOf_lt_norm R ((mem_fillHoles.mp hz).subset hsub)

end IGBlueprint.Lib.N62_4
