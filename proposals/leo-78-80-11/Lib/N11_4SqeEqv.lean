import IGBlueprint.Lib.N11_4SqeLaw
import IGBlueprint.Lib.N11_4ScwPar
import IGBlueprint.Lib.N11_3RmuOne

/-! # Node 11.4, the strokes: the arcs of an antichain in the two domains of a comparison

`arcL k d Q`: the law of the beginning in `Q` for the chord `d`. For a comparison `E` which keeps off the arcs of `Q` it is the picture of the law of `E`
for the stop `stopE E Q` and the test `Kq E.before Q`, on both sides (`arc_law_cmp`), so the two laws have the same null sets (`arcs_ac`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Gate (inner_closed)
open IGBlueprint.Lib.N11_4Scw (withStop)

/-- The law of the beginning in `Q`. -/
def arcL (k : ℝ) (d : ChordData) (Q : Set Curve) : Measure Curve := ((d.law k).restrict (stopOf Q).hits).map (stopOf Q).cut

/-- The comparison `E` with the stop at the arcs of `Q`. -/
def atArcs (E : Comparison 1) (Q : Set Curve) : Comparison 1 := withStop E (stopOf (Kq E.before Q)) (Kq E.before Q)

variable {N : ℕ} {k δ B : ℝ} {Q : Set Curve} {E : Comparison 1}

theorem valid_of (hδ : 0 < δ) {n : ℕ} {P : Partition n} (h : Partition.validW P N B δ) : P.valid N B δ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i => ?_, h4⟩
  obtain ⟨a1, a2, a3, a4, x, hx, a5⟩ := h3 i
  exact ⟨a1, a2, a3, a4, x, hx, (lt_min hδ one_pos).trans_le hx.1, a5⟩

/-- What is asked of the arcs: a Borel antichain of simple curves off the gate. -/
structure Arr (E : Comparison 1) (Q : Set Curve) : Prop where
  meas : MeasurableSet Q
  anti : Anti Q
  simple : ∀ σ ∈ Q, σ.Simple
  off : ∀ σ ∈ Q, Disjoint σ.trace (⋃ i, E.before.place i '' withRails)

theorem phys_same (hE : Comparison.validW E N B δ) (t : Bool) {e : Curve} (he : e.trace ⊆ closure half) : (E.A t).physical e = E.before.physical e := by
  cases t
  · rfl
  · exact (N17_2Chart.map_congr he hE.2.2.1.1).symm

theorem kq_same (hE : Comparison.validW E N B δ) (t : Bool) : Kq (E.A t) Q = Kq E.before Q := by
  ext e
  refine and_congr_right fun he => ?_
  rw [phys_same hE t (inner_closed he)]

theorem place_same (hE : Comparison.validW E N B δ) (t : Bool) : (⋃ i, (E.A t).place i '' withRails) = ⋃ i, E.before.place i '' withRails := by
  cases t
  · rfl
  · exact iUnion_congr fun i => (hE.2.2.2.2.1 i).image_eq.symm

theorem atArcs_valid (hδ : 0 < δ) (hE : Comparison.validW E N B δ) (hQ : Arr E Q) :
    (atArcs E Q).S.Valid ∧ MeasurableSet (atArcs E Q).keep ∧ Comparison.validW (atArcs E Q) N B δ := by
  have hP := valid_of hδ (hE.2.2.2.1 false)
  have h1 := meas_kq hP hQ.meas
  have h2 := stopOf_valid h1 (kq_anti hP hQ.anti)
  exact ⟨h2, h1, h2, h1, hE.2.2⟩

/-- **The law of the arcs in both domains.** -/
theorem arc_law_cmp (hk : ordinary k) (hδ : 0 < δ) (hE : Comparison.validW E N B δ) (hQ : Arr E Q) (t : Bool) :
    ((atArcs E Q).law k t).map E.before.physical = arcL k (E.A t).d Q := by
  have hP := valid_of hδ (hE.2.2.2.1 t)
  have h := arc_law hk hδ hP hQ.meas hQ.anti hQ.simple fun σ hσ => by rw [place_same hE t]; exact hQ.off σ hσ
  rw [kq_same hE t] at h
  unfold arcL
  rw [← h]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (atArcs_valid hδ hE hQ).2.1] with e he
  exact (phys_same hE t (inner_closed he.1)).symm

theorem arcs_ac (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (hE : Comparison.validW E N B δ) (hQ : Arr E Q) (t t' : Bool) :
    arcL k (E.A t).d Q ≪ arcL k (E.A t').d Q := by
  obtain ⟨M, g, ok, m, -, h1, -⟩ := N11_3Rmu.n11_1W k δ B hk hδ hB 1 N
  obtain ⟨hv, hK, hC⟩ := atArcs_valid hδ hE hQ
  have hP := valid_of hδ (hE.2.2.2.1 false)
  have h2 := (h1 _ hC).1.2.1
  have key : ∀ t t', (atArcs E Q).law k t ≪ (atArcs E Q).law k t' := fun t t' => by
    cases t <;> cases t'
    exacts [Measure.AbsolutelyContinuous.rfl, h2.2, h2.1, Measure.AbsolutelyContinuous.rfl]
  have hm : ∀ t, ((atArcs E Q).law k t).map E.before.physical = ((atArcs E Q).law k t).map (phB E.before) := fun t => by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hK] with e he
    exact (phB_eq (inner_closed he.1)).symm
  rw [← arc_law_cmp hk hδ hE hQ t, ← arc_law_cmp hk hδ hE hQ t', hm, hm]
  exact (key t t').map (meas_phB hP)

end IGBlueprint.Lib.N11_4Sqe
