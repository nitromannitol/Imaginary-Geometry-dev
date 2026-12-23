import IGBlueprint.Lib.N40_4FinHld

/-!
# Node 40.4: the held path in one fibre

`fib_runs_held`: in a fibre of the entry history and of the own record, the own state runs and its held path is the crossing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N42_4Fin (sta ins Fair)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i : ℕ} {T : ℕ → OwnTest} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}
  {D : ℚ → PlaneField → PlaneField} {κ : Measure PlaneField}

/-- **In one fibre the own state runs and its held path is the crossing.** -/
theorem fib_runs_held [IsProbabilityMeasure κ] (F : Fbo u p d l T n i b σ c D κ) (hu : u.valid) (hT : ∀ i, (T i).valid) (hp : p.good)
    (hk : flowing p.q) (hl : l.occupied p d) {a a' : PlaneRay} (Wd : Wl d a a') (hY : Measurable (l.field p 0 : PlaneField → HField)) :
    ∀ᵐ h ∂κ, l.field p 0 h ∈ Rns p.q (ins u T n) i ∧ Held u p l h T i := by
  have hrd : (c.turn p.q (u.angle (n + i))).ready := N5_2.ready_of_legal (F.own.legal hk (ins_ok hu hT n i).2)
  filter_upwards [fib_held F hu hT hp hk hl Wd hY, F.gp] with h ⟨G, B, W, Z', P, h1⟩ H
  have E := H.sta_eq
  have hr : (sta p.q (ins u T n) (l.field p 0 h) i).runs p.q (u.angle (n + i)) := ⟨H.sta_live, by rw [E.turn]; exact hrd⟩
  have hg := ((H.fair.sound H.sta_live).2 hr).ok
  have N := H.gd.nic
  refine ⟨hr, hold_done _ _ _, ?_⟩
  have h2 := held_of_curve hk (N.btw (n + i)) (H.gd.fine (n + i)) (Wd.lineP p) hl (N.crs (n + i)) E hr hg F.own.fit P (by
    rw [h1]
    unfold SwitchState.strand
    rw [E.turn])
  rw [own_sta, H.bf]
  exact h2

end IGBlueprint.Lib.N40_4Fin
