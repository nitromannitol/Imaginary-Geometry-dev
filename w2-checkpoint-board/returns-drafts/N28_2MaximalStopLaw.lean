import IGBlueprint.Lib.N28_2MaximalLaw
import IGBlueprint.Lib.N28_2CommonLocalKernel

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every compact exit region is contained compactly in one member
of a genuine nested exhaustion. -/
theorem exhaustion_contains_exit {U V : Window} {O : ℕ→Window}
    (hO : Exhausts U O) (hV : exitWindow V U) : ∃ i,insideCompactly V (O i) := by
  have hMono : Monotone (fun i=>points (O i)) := monotone_nat_of_le_succ fun i=>subset_closure.trans (hO.1 i).2.2
  have hSub : closure (points V)⊆⋃ i,points (O i) := hO.2.symm ▸ hV.2.2.2
  obtain ⟨s,hs⟩ := hV.2.2.1.elim_finite_subcover (fun i=>points (O i)) (fun i=>(O i).isOpen) hSub
  let i := s.sup id
  refine ⟨i,hV.2.2.1,?_⟩
  intro z hz
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.1 (hs hz)
  exact hMono (Finset.le_sup (f:=id) hj) hzj

/-- The actual maximal helper, stopped at an arbitrary compact exit
window, has exactly the original compact-exit joint field law. -/
theorem maximal_stop_joint {p : Seed} {U V : Window} {m : ℂ→ℝ}
    (hp : p.good) (hU : properData U m) (hV : exitWindow V U) :
    HasLawOn (maximal p U m) (fun x=>(Ray.stop U V x.1,x.2)) (exitJoint p m V U) := by
  have hn := n22_1 p U m hp hU
  have hO : Exhausts U (exhauster U) := Classical.epsilon_spec hn.2.1
  let i := sInf {j : ℕ | insideCompactly V (exhauster U j)}
  have hi : insideCompactly V (exhauster U i) := Nat.sInf_mem (exhaustion_contains_exit hO hV)
  have hMax := (maximal_reference_law hp hU).1
  have hLaw := hMax.2.2 i
  have hStop := ((hn.1 V hV).2.2 (exhauster U i) (hO.1 i).1 hi).1
  have hComp : (fun x : MaxPair U=>(Ray.stop U V x.1,x.2))=exitRestrict V ∘ (fun x : MaxPair U=>(x.1 i,x.2)) := rfl
  rw [hComp]
  refine ⟨hStop.1.comp_aemeasurable hLaw.1,?_⟩
  rw [←AEMeasurable.map_map_of_aemeasurable (hLaw.2.symm ▸ hStop.1) hLaw.1,hLaw.2]
  exact hStop.2

end IGBlueprint.Lib.N28_2
