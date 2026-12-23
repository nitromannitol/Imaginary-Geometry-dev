import IGBlueprint.Lib.N51_3FinUni
import IGBlueprint.Lib.N51_3FinSwa
import IGBlueprint.Lib.N51_3FinMes
import IGBlueprint.Lib.N51_3FinVis

/-!
# Node 51.3: the shape of the filling

`shapeStep`: the insertion is a filling with blocks from zero to the closing. The one hypothesis next to the inputs is `RootBlocks`: the rooted filling
has blocks.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

section
variable {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve}

/-- **The insertion visits each component without interruption.** -/
theorem uni_tour (he : e.good) (hz : inHalf z) (hC : Cel K w g e z) (hL : Lps K w g e z) (hS : ∀ i, Sd K w g z i)
    (hP : ∀ Z v, (boundaryTree K w e g).tours e Z v → ∀ i, position (boundaryTree K w e g) v (fusedAt K w g (z i)) ∈ unitInterval ∧
      Z.run (position (boundaryTree K w e g) v (fusedAt K w g (z i))) = (Fusion.past (fusedAt K w g (z i))).finish)
    (hR : ∀ i, (rootFill K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))).blocks half)
    (hT : tourInsertions K w g e z X) (hX : X.denseVisits z) : N36_2Fin.Uni X := by
  obtain ⟨Z, v, T, h1, h2, h3, h4, h5, h6, h7⟩ := hT
  have hB := hL.blk hz h1 (hP Z v h1) h4 h3
  have hF : Flt Z (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) (fun i => Fusion.cell (fusedAt K w g (z i)))
      (fun i => Fusion.block (fusedAt K w g (z i))) X T :=
    ⟨h2, fun i => ⟨(h5 i).2.1.2.1, (h5 i).2.1.2.2.1, (h5 i).2.2.2⟩, h6, h7,
      fun i => (h5 i).2.1.2.2.2.1.trans (h5 i).2.2.1.symm, fun i => (h5 i).2.1.2.2.2.2.trans (h5 i).2.2.1.symm⟩
  obtain ⟨a, hSit, hPa⟩ := sits he hC h1
  have hne : Z.run 0 ≠ Z.run 1 := by
    rw [show Z.run 0 = pt 0 from h1.1.1, show Z.run 1 = pole from h1.1.2.1]; exact OnePoint.coe_ne_infty _
  have hcell : ∀ j, Fusion.cell (fusedAt K w g (z j)) = ((targetBranch K w (pt (z j)) g).part 0 (a j)).atPoint (z j) := fun j => by rw [hPa j]; rfl
  have hBr : Brs Z (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) (fun i => Fusion.cell (fusedAt K w g (z i)))
      (fun i => Fusion.block (fusedAt K w g (z i))) X T (range e) (fun v => targetBranch K w v g) e v (fun i => targetBranch K w (pt (z i)) g) a z := by
    refine ⟨hF, hSit, fun j => ?_, hcell, fun j k hjk => ?_, fun i => ⟨_, (hS i).whole, N49_2Fin.branch_int (mem_dense hz.1 i) g⟩⟩
    · show _ = ps _ _ _ _
      rw [hPa j]; exact hC.pos he h1 j
    · refine (h4 j k).2 ?_
      have g1 := (hL.dec k).2.1
      have g2 := (hL.dec j).2.1
      show Fusion.cell (fusedAt K w g (z j)) = Fusion.cell (fusedAt K w g (z k))
      rw [g1] at hjk ⊢; rw [g2]
      rw [show (fusedAt K w g (z k)).u = z k from rfl, face_eq (mem_dense hz.1 k) (hL.off k)] at hjk ⊢
      rw [show (fusedAt K w g (z j)).u = z j from rfl, face_eq (mem_dense hz.1 j) (hL.off j)]
      exact (connectedComponentIn_eq hjk).symm
  refine hBr.uni h4 (fun i => ?_) (fun i => (hF.blockClock hB hne i).1) hX
  obtain ⟨φ, hφ, hφ'⟩ := loop_clock (hL.rfl' i) (hL.dec i).1.2.1 (hL.sub i) hz
  exact ⟨_, _, φ, (hL.dec i).1.2.1, rfl, (hL.rfl' i).tr, hφ, hφ', hR i⟩

end

/-- **The step `ShapeStep`**, if the rooted fillings have blocks. -/
theorem shapeStep (hR : RootBlocks) : ShapeStep := by
  intro hI K w G hK hw hG
  have hb := two_branching hK.1 hw
  obtain ⟨e, he⟩ := exists_good
  obtain ⟨z, hz⟩ := exists_inHalf
  have hR' : ∀ᵐ g ∂w.field K, ∀ i, (rootFill K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))).blocks half :=
    ae_all_iff.2 fun i => N51_1Fin.cell_law hI.1 N51_1Fin.lawStep hK hb (mem_dense hz.1 i) fun s => hR K s hK
  filter_upwards [lps_ae hI hK hw he hz, cel_ae hI hK hw he hz, sd_ae hI hK hw hz, placeStep hI K w e z hK hw he hz, hG.2 e he z hz, hR',
    projStep hI K w G hK hw hG pole N17_2Chart.pole_mem] with g h1 h2 h3 h4 h5 h6 h7
  obtain ⟨a1, a2⟩ := fills hz h1 h5.1 h5.2
  have a3 := (tour_ends h5.1).2
  have hU := uni_tour he hz h2 h1 h3 (fun Z v hZ => (h4 Z v hZ).1) h6 h5.1 h5.2
  have hbl := N36_2Fin.blocks_of_cvx a2 hU
  have hp : pole ∈ range e := he.2.1
  have a4 := pole_times a1 a3 a2 hbl hz h5.2 h7 fun y hy => h2.tree.swallow hp he.2.2 hy
  refine ⟨a1, a3, a4, a2, hbl, N36_2Fin.fills_of a2 hU a3 a4 fun a b hab => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := exists_between hab
  have hO : IsOpen {x : ℝ | (a : ℝ) < x ∧ x < b} := isOpen_Ioo
  obtain ⟨x, hx, hxI, hx'⟩ := mem_closure_iff.1 (visits_dn hz h5.2 c.2) _ hO ⟨hc1, hc2⟩
  exact ⟨⟨x, hxI⟩, hx.1, hx.2, hx'⟩

end IGBlueprint.Lib.N51_3Fin
