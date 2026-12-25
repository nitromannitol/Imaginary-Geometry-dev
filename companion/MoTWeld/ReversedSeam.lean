import MoTWeld.BeadReversal

/-!
# The statement of 76.2 passes from a curve to its reversal

`reversal`: every sequence of beads which resolves a curve gives one which resolves the reversed curve, with the two shores exchanged and the lengths
carried by the change of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Reversal

variable {A : Curve} {θ η : ℝ → ℝ} {B : QuantumBead} {γ : ℝ} {h : PlaneField}

theorem coord_flip (θ : ℝ → ℝ) (B : QuantumBead) : localCoord (flip θ B).strip = fun z => localCoord B.strip (π * Complex.I - z) := rfl

theorem pullsField_flip (T : Turn A θ η) (H : B.pullsField γ A h) : (flip θ B).pullsField γ A.rev h := by
  refine ⟨geometry_flip T H.1, fun φ => ?_⟩
  obtain ⟨φ', e, e'⟩ := shore_apply B.field φ
  obtain ⟨ψ, h1, h2, h3⟩ := H.2 φ'
  have hd : ∀ z, ‖deriv (localCoord (flip θ B).strip) z‖ = ‖deriv (localCoord B.strip) (turn z)‖ := fun z => by
    rw [coord_flip, deriv_comp_const_sub, norm_neg]; rfl
  refine ⟨ψ, fun w hw => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h1 hw
    refine ⟨turn z, turn_strip.2 hz, ?_⟩
    show localCoord B.strip (turn (turn z)) = _
    rw [turn_turn]
  · have := h2 (turn z) (turn_strip.2 hz)
    rw [hd, ← turn_turn z, ← e, ← this, turn_turn]
    rfl
  · show stripShore B.field .left φ = _
    rw [e', h3]
    congr 1
    rw [← measurePreserving_turn.integral_comp turnH.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hd, e, turn_turn]

theorem resolve_flip (T : Turn A θ η) (H : B.resolve γ A h) : (flip θ B).resolve γ A.rev h :=
  ⟨pullsField_flip T H.1, centered_turn H.2⟩

/-- The shores change places. -/
theorem shoreField_flip (θ : ℝ → ℝ) (B : QuantumBead) (s : Side) : (flip θ B).shoreField s = B.shoreField s.opp := by
  cases s
  · show stripShore (stripShore B.field .left) .left = stripShore B.field .right
    rw [shore_shore, stripShore_right]
  · show stripShore (stripShore B.field .left) .right = stripShore B.field .left
    rw [stripShore_right]

theorem length_flip (θ : ℝ → ℝ) (B : QuantumBead) (γ : ℝ) (s : Side) : (flip θ B).length γ s = B.length γ s.opp := by
  unfold QuantumBead.length
  rw [shoreField_flip]

/-- **Turning the curve.** The clock of `A.rev` is not `1 - t`, only some decreasing change of time `θ`. The beads of `A` give beads of `A.rev`
with exchanged shores, and the lengths on the time line are carried by `θ`. -/
theorem reversal :
    ∀ (γ : ℝ) (A : Curve) (h : PlaneField), S13C0.OnceDense A →
    ((A.start = pt 0 ∧ A.finish = pole) ∨ (A.start = pole ∧ A.finish = pt 0)) →
    S13C0.OnceDense A.rev ∧ ∃ θ : ℝ → ℝ, Measurable θ ∧ InjOn θ unitInterval ∧ MapsTo θ unitInterval unitInterval ∧
      (∀ t ∈ unitInterval, A.rev.run (θ t) = A.run t) ∧ θ ⁻¹' repeatedTimes A.rev ∩ unitInterval = repeatedTimes A ∧
      ∀ D, resolvesBeads γ A h D → ∃ D', resolvesBeads γ A.rev h D' ∧ (DiffuseLimits γ D → DiffuseLimits γ D') ∧
        ∀ s, alongShore γ D' s = (alongShore γ D s.opp).map θ := by
  intro γ A h hA _
  obtain ⟨θ, η, T⟩ := exists_turn hA
  refine ⟨T.onceDense hA, θ, T.contθ.measurable, T.inj, T.mapsθ, T.run, T.repeated, fun D hD => ⟨fun n => flip θ (D n), ⟨hD.1, fun n => resolve_flip T (hD.2.1 n), ?_⟩, fun H n s => ?_, fun s => ?_⟩⟩
  · rw [Lib.N14_1.trace_rev_eq]
    exact hD.2.2
  · rw [shoreField_flip, length_flip]
    exact H n s.opp
  · have hm : ∀ n, Measurable ((D n).bank s.opp) := fun n => measurable_bank (hD.2.1 n).1.1 _
    unfold alongShore
    rw [Measure.map_sum T.contθ.aemeasurable]
    congr 1
    funext n
    rw [length_flip, Measure.map_map T.contθ.measurable (hm n)]
    rfl

end MoT.Weld.Reversal
