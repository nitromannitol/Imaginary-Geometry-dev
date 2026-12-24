import IGBlueprint.Lib.N78_MyrTrf
import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N78_MysTop

/-!
# Node 78.1, `LineStep`, 4: with `Joined` the removed set of the record is attached to the outside

`cont_meets`: with `Joined` the continuation meets the seed line. `attached_rec`: then the three lines and the stopped boundary line are attached.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mco (Attached)
open IGBlueprint.Lib.N78_Mxu (ruleOf headOf head_prefix prefix_start)

attribute [-instance] IGBlueprint.curveTopology

/-- With `Joined` the continuation meets the seed line. -/
theorem cont_meets {X L C : Curve} (hX : X.Simple) (hJ : N78_Myu.Joined X L) (hC : Merged X L → AgreeToBank (afterEnd X L) C L) : (C.trace ∩ L.trace).Nonempty := by
  have hM := hJ.merged hX
  rcases hC hM with h | ⟨u, -, v, hv, -, h1, -, h2⟩
  · obtain ⟨t, ht, -, hsub⟩ := hM
    have h1 : L.finish ∈ X.trace := hsub ⟨1, ⟨ht.2.le, le_rfl⟩, rfl⟩
    refine ⟨L.finish, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
    obtain ⟨f1, f2⟩ := N5_4Fin.firstTime_hit (isClosed_singleton (x := L.finish)) X
    have h2 : X.run (X.firstTime {L.finish}) = L.finish := by
      rcases f2 with f2 | f2
      · exact f2
      · obtain ⟨y, hy, e⟩ := h1
        have h3 := N78_Mvk.time_le (Z := X) (C := {L.finish}) hy e
        rw [f2] at h3 ⊢
        rwa [le_antisymm h3 hy.2]
    rw [h]
    show (X.part (X.firstTime {L.finish}) 1).run 0 = L.finish
    exact (N1_1J.part_start X _ _).trans h2
  · exact ⟨C.run v, ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩, h1 ▸ h2⟩

/-- A curve which meets an attached curve. -/
theorem attached_meet {c d : Curve} (hc : Attached c.finiteTrace) (h : (d.trace ∩ c.trace).Nonempty) : Attached (c.finiteTrace ∪ d.finiteTrace) := by
  have hinf : ∀ A : Set ℂ, (OnePoint.infty : Sph) ∉ pt '' A := by rintro A ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
  have hco : ∀ (x : ℂ) (A : Set ℂ), (x : Sph) ∈ pt '' A ↔ x ∈ A := fun x A => OnePoint.coe_injective.mem_set_image
  have e : (pt '' (H \ (c.finiteTrace ∪ d.finiteTrace)))ᶜ = (pt '' (H \ c.finiteTrace))ᶜ ∪ d.trace := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [hinf]
    | coe x =>
      have h3 : x ∈ d.finiteTrace ↔ (x : Sph) ∈ d.trace := Iff.rfl
      rw [mem_compl_iff, mem_union, mem_compl_iff, hco, hco, ← h3]
      show ¬ (_ ∧ _) ↔ ¬ (x ∈ H ∧ x ∉ c.finiteTrace) ∨ _
      rw [mem_union]
      tauto
  unfold Attached
  rw [e]
  obtain ⟨p, hp, hq⟩ := h
  refine IsConnected.union ⟨p, ?_, hp⟩ hc ?_
  · rintro ⟨x, hx, he⟩
    exact hx.2 (show pt x ∈ c.trace from he ▸ hq)
  · rw [N19_2.trace_eq_range]; exact isConnected_range d.rep.continuous

theorem attached_end {c : Curve} (h : c.finish ∉ half) : Attached c.finiteTrace := N43_5Fin.connected_off h

/-- **The removed set of the record is attached.** -/
theorem attached_rec {zm zh : ℂ} {r : Three × Curve} (h1 : (Ray.limitPath hWin zm r.1.1).finish ∉ half) (h2 : (Ray.limitPath hWin zh r.1.2.2).finish ∉ half)
    (h3 : (r.1.2.1.trace ∩ (Ray.limitPath hWin zm r.1.1).trace).Nonempty) (h4 : r.2.start = pt 0) : Attached (recSet zm zh r) :=
  N78_Mse.Attached.union (N78_Mse.Attached.union (attached_meet (attached_end h1) h3) (attached_end h2)) (N78_Mse.attached_curve (by rw [h4]; exact N78_Mse.zero_not_half))

end IGBlueprint.Lib.N78_Mzg
