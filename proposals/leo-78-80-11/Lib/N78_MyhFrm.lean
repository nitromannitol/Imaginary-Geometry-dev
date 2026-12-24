import IGBlueprint.Lib.N78_MyhPos
import IGBlueprint.Lib.N78_MueCut
import IGBlueprint.Lib.N78_MugSem

/-!
# Node 78.1, `MoveSideStep`: the mean beside the moving path

`frame_in`: `N78_Mue.frame` for a connected set with a point in a chamber which the moving path enters. The formula is read in the CANONICAL chamber (`canonLeave`), with no
turn, and the inner mean is `flowMean` of the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N79_1PosSta (E inv)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

theorem canon_idem (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    canonLeave I (canonLeave I D) = canonLeave I D := by
  obtain ⟨-, h2, h3⟩ := N78_Mub.canon_facts hI o hD
  by_cases hd : Disjoint (closure D.U) I.oneEdge
  · have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left hd]
    rw [e, e]
  · exact (N78_Mxd.canon_same hd h2.symm h3.symm).symm

/-- `V` is the held value, read with the turns `Q` of the chambers, over each connected set in the strip off the held path. -/
def Held (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (V : ℂ → ℝ) (Q : Chamber → (ℂ → ℝ) → Prop) : Prop :=
  ∀ D ∈ I.disks A second, ∀ v : Word, ChamberWord p I A second D v → ∀ τ : ℂ → ℝ, Q D τ → ∀ N : Set ℂ, IsPreconnected N → N ⊆ I.openStrip →
    (∀ w ∈ N, I.logPoint w ∉ inRegion I A) → ∀ w₀ ∈ N, pt w₀ ∈ D.U → ∀ w ∈ N, V (E I w) = form p I D v (if second then p.d else 0) τ w

/-- **The mean beside the moving path**, read in the canonical chamber. -/
theorem frame_in {V : ℂ → ℝ} {Q : Chamber → (ℂ → ℝ) → Prop} (hV : Held p I A second V Q) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A)))
    (hr : ∀ D ∈ I.disks A second, ∃ v τ, ChamberWord p I A second D v ∧ Q D τ) {N : Set ℂ}
    (hN : IsPreconnected N) (hs : N ⊆ I.openStrip) (hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I A) {w₀ : ℂ} (hw₀ : w₀ ∈ N) {D' : Chamber}
    (hD' : D' ∈ I.disks A second) (h0 : pt w₀ ∈ D'.U) (hB : (B.openTrace ∩ D'.U).Nonempty) :
    ∃ D ∈ I.disks A second, canonLeave I D = D ∧ (B.openTrace ∩ D.U).Nonempty ∧ ∃ v τ, ChamberWord p I A second D v ∧
      Q D τ ∧ ∀ w ∈ N, pt w ∈ D.U ∧
        V (E I w) + cellCorr p I A second B (E I w) - AnnularCut.γ p * I.edgeExt w =
          flowMean p.q v (cellPiece I D B) (inv D.chart w) + chi p.q * τ (inv D.chart w) - (if second then p.d else 0) := by
  have hA : HeldPath I A second := ⟨B, o⟩
  have hx : ∀ w ∈ N, ∃ D ∈ I.disks A second, E I w ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := fun w hw => by
    have h1 : E I w₀ ∈ cellDomain I D' := ⟨w₀, h0, N78_Mub.read_E hI (hs hw₀)⟩
    obtain ⟨j, hj⟩ := N78_Mub.cover hI o hD' hN hs hoff hw₀ h1
    exact ⟨D', hD', ⟨_, (hj w hw).1, (hj w hw).2.1⟩, hB⟩
  have same : ∀ u ∈ N, (fun D => D ∈ I.disks A second ∧ E I u ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) =
      fun D => D ∈ I.disks A second ∧ E I w₀ ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := fun u hu => by
    funext D
    refine propext ⟨fun h => ⟨h.1, ?_, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    · obtain ⟨j, hj⟩ := N78_Mub.cover hI o h.1 hN hs hoff hu h.2.1
      exact ⟨_, (hj w₀ hw₀).1, (hj w₀ hw₀).2.1⟩
    · obtain ⟨j, hj⟩ := N78_Mub.cover hI o h.1 hN hs hoff hw₀ h.2.1
      exact ⟨_, (hj u hu).1, (hj u hu).2.1⟩
  have h : ∃ D, D ∈ I.disks A second ∧ E I w₀ ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := hx w₀ hw₀
  obtain ⟨d1, d2, d3⟩ := h.choose_spec
  obtain ⟨c1, c2, -⟩ := N78_Mub.canon_facts hI o d1
  have d2' : E I w₀ ∈ cellDomain I (canonLeave I h.choose) := by
    obtain ⟨u, hu, e⟩ := d2; exact ⟨u, c2.symm ▸ hu, e⟩
  obtain ⟨j, hj⟩ := N78_Mub.cover hI o c1 hN hs hoff hw₀ d2'
  -- there is no turn
  have j0 : ∀ w : ℂ, deck j w = w := by
    have h1 := N78_Mxd.one_lift hI hA c1 hD' (hj w₀ hw₀).1 h0 (by rw [I.logPoint_deck])
    intro w
    have h2 : (fullTurn * j * Complex.I : ℂ) = 0 := by
      have h3 : w₀ + fullTurn * j * Complex.I = w₀ := h1
      simpa using h3
    show w + fullTurn * j * Complex.I = w
    rw [h2, add_zero]
  simp only [j0] at hj
  set K := canonLeave I h.choose with hK
  obtain ⟨v₀, τ, a, b⟩ := hr K c1
  have a' := Classical.epsilon_spec (p := ChamberWord p I A second K) ⟨v₀, a⟩
  refine ⟨K, c1, canon_idem hI o d1, by rw [c2]; exact d3, _, τ, a', b, fun w hw => ⟨(hj w hw).1, ?_⟩⟩
  have h3 := hV K c1 _ a' τ b N hN hs hoff w₀ hw₀ (hj w₀ hw₀).1 w hw
  have e : cellCoord I K (E I w) = inv K.chart w := by
    unfold cellCoord
    rw [(hj w hw).2.2, (N78_Mub.coord_eq c1 (hj w hw).1).2]
    rfl
  have h4 : cellCorr p I A second B (E I w) = flowMean p.q (Classical.epsilon (ChamberWord p I A second K)) (cellPiece I K B) (inv K.chart w) -
      (Classical.epsilon (ChamberWord p I A second K)).mean p.q (inv K.chart w) := by
    rw [N78_Mub.corr_eq, same w hw]
    unfold N78_Mub.corrOf
    rw [dite_eq_left h, ← hK, e]
  rw [h3, h4]
  unfold form
  ring

end IGBlueprint.Lib.N78_Myh
