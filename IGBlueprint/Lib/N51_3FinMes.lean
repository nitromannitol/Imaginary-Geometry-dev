import IGBlueprint.Lib.N51_3FinMea
import IGBlueprint.Lib.N51_3FinRec

/-!
# Node 51.3: the insertion is measurable

`measStep`: the order of the visits of the seeds is a measurable function of the branches, the cuts and the blocks; the curve is a measurable function
of this order (44.1).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The ends of an insertion. -/
theorem tour_ends {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve} (h : tourInsertions K w g e z X) :
    X.start = pt 0 ∧ X.finish = pole := by
  obtain ⟨Z, v, T, h1, h⟩ := flt_of h
  constructor
  · show X.run 0 = _
    rw [h.run 0 ⟨le_rfl, zero_le_one⟩ (by rintro ⟨s, hs, _, _, h', _⟩; exact absurd hs.1 (not_le.2 h')), h.T01.1]; exact h1.1.1
  · show X.run 1 = _
    rw [h.run 1 ⟨zero_le_one, le_rfl⟩ (by rintro ⟨_, _, u, hu, _, h', _⟩; exact absurd hu.2 (not_le.2 h')), h.T01.2]; exact h1.1.2.1

/-- The order of the visits, read from the branches `d.1`, the cuts `d.2.1` and the blocks `d.2.2`. -/
def Vo (e : BoundaryList) (z : SeedList) (d : (ℕ → Curve) × (ℕ → Curve) × (ℕ → Curve)) (i j : ℕ) : Prop :=
  Lower e d.1 (d.2.1 i) (d.2.1 j) ∨ (¬ Lower e d.1 (d.2.1 i) (d.2.1 j) ∧ ¬ Lower e d.1 (d.2.1 j) (d.2.1 i)) ∧
    (d.2.2 i).firstTime {pt (z i)} < (d.2.2 i).firstTime {pt (z j)}

theorem meas_vo (e : BoundaryList) (z : SeedList) : Measurable fun d => orderCode (Vo e z d) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_to_bool ?_
  have e' : (fun d => orderCode (Vo e z d) i j) ⁻¹' {true} = {d | Vo e z d i j} := by
    ext d; exact decide_eq_true_iff
  rw [e']
  have hP : ∀ i, Measurable fun d : (ℕ → Curve) × (ℕ → Curve) × (ℕ → Curve) => d.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hQ : ∀ i, Measurable fun d : (ℕ → Curve) × (ℕ → Curve) × (ℕ → Curve) => d.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hL := fun i j => meas_lower e (measurable_fst (α := ℕ → Curve) (β := (ℕ → Curve) × (ℕ → Curve))) (hP i) (hP j)
  exact (hL i j).union (((hL i j).compl.inter (hL j i).compl).inter
    (measurableSet_lt ((N44_1Fin.Cod.meas_first (z i)).comp (hQ i)) ((N44_1Fin.Cod.meas_first (z j)).comp (hQ i))))

/-- **The step `MeasStep`.** -/
theorem measStep : MeasStep := by
  intro hI K w e z hK hw he hz hX
  have hb := two_branching hK.1 hw
  obtain ⟨Θ, hΘ, hΘ'⟩ := N44_1Fin.codeStep z hz
  have m1 : AEMeasurable (fun g n => targetBranch K w (e n) g) (w.field K) :=
    aemeasurable_pi_iff.2 fun n => N51_1Fin.treeMeas hI.1 K w hK hb (e n) (he.1 (mem_range_self n))
  have m2 : AEMeasurable (fun g i => Fusion.past (fusedAt K w g (z i))) (w.field K) :=
    aemeasurable_pi_iff.2 fun i => (N51_1Fin.codeStep hI.1 K w hK hb (z i) (mem_dense hz.1 i)).1
  have m3 : AEMeasurable (fun g i => Fusion.block (fusedAt K w g (z i))) (w.field K) :=
    aemeasurable_pi_iff.2 fun i =>
      (N51_1Fin.rootStep N51_1Fin.lawStep N51_1Fin.markStep N51_1Fin.codeStep hI.1 hI.2.1 K w hK hb (z i) (mem_dense hz.1 i)).1
  have hG := hΘ.comp_aemeasurable ((meas_vo e z).comp_aemeasurable (m1.prodMk (m2.prodMk m3)))
  refine ⟨hG.mk _, hG.measurable_mk, ?_⟩
  filter_upwards [hG.ae_eq_mk, hX, lps_ae hI hK hw he hz, cel_ae hI hK hw he hz] with g h1 ⟨X, a1, a2⟩ h3 h4
  have h5 : hG.mk _ g = X := by
    rw [← h1]
    show Θ (orderCode (Vo e z _)) = X
    rw [← hΘ' X ⟨(tour_ends a1).1, (tour_ends a1).2, (fills hz h3 a1 a2).2⟩ a2]
    congr 2
    funext i j
    refine propext ?_
    obtain ⟨Z, v, T, b1, -, -, b4⟩ := ins_of a1
    have hR := h4.rd he b1
    have hl : ∀ i j, Lower e (fun n => targetBranch K w (e n) g) (Fusion.past (fusedAt K w g (z i))) (Fusion.past (fusedAt K w g (z j))) ↔
        position (boundaryTree K w e g) v (fusedAt K w g (z i)) < position (boundaryTree K w e g) v (fusedAt K w g (z j)) := fun i j => by
      rw [h4.pos he b1 i, h4.pos he b1 j]
      exact lower_iff hR (h4.grown he b1 i) (h4.grown he b1 j)
    refine Iff.trans ?_ (b4.order a2 hz i j).symm
    show (Lower e (fun n => targetBranch K w (e n) g) (Fusion.past (fusedAt K w g (z i))) (Fusion.past (fusedAt K w g (z j))) ∨
      (¬ Lower e (fun n => targetBranch K w (e n) g) (Fusion.past (fusedAt K w g (z i))) (Fusion.past (fusedAt K w g (z j))) ∧
        ¬ Lower e (fun n => targetBranch K w (e n) g) (Fusion.past (fusedAt K w g (z j))) (Fusion.past (fusedAt K w g (z i)))) ∧ _) ↔ _
    rw [hl i j, hl j i]
    refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
    rw [not_lt, not_lt, and_comm]; exact le_antisymm_iff.symm
  rw [h5]; exact ⟨a1, a2⟩

end IGBlueprint.Lib.N51_3Fin
