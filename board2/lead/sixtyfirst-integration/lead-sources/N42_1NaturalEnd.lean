import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Outward

/-! A finite natural threshold has an unready restarted word, and
holding the same instruction (adding only zero-weight labels) does not
remove that threshold. Thus the next unused instruction is a connector. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1NaturalEnd

open InteractingSLE N15_1M

/-- An actual finite terminal stage cannot remain ready at its lifetime. -/
theorem not_ready_terminal {q : ℝ} {a : Stage} {w : Word} {b : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)=a.life) : ¬ (a.reword w T).ready := by
  have hcont : Continuous (fun t => (a.W t,fun i => a.toDrive.left w i t,fun j => a.toDrive.right w j t)) :=
    hf.1.prodMk ((continuous_pi fun i => hf.2.1 _ _).prodMk (continuous_pi fun j => hf.2.1 _ _))
  have hlim : Tendsto (fun t => (a.W t,fun i => a.toDrive.left w i t,fun j => a.toDrive.right w j t))
      (𝓝[<] T) (𝓝 (a.W T,fun i => a.toDrive.left w i T,fun j => a.toDrive.right w j T)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hthr := hp.isForcePath.threshold_of_tendsto hT hTl hlim
  rw [ready_reword_iff,threshold_sub_iff]
  exact fun h => h.2 hthr

/-- Two zero-weight labels leave the existing threshold intact. -/
theorem not_ready_hold {w : Word} (hw : w.ordered) (h : ¬w.ready) :
    ¬ (⟨(0,0)::w.left,(0,0)::w.right⟩ : Word).ready := by
  have hbad : w.cum .left 0≤-2 ∨ w.cum .right 0≤-2 := by
    by_contra hn
    exact h ⟨hw,fun ht => hn ((N15_1.threshold_iff_cum w).1 ht)⟩
  intro he
  have hL : (⟨(0,0)::w.left,(0,0)::w.right⟩ : Word).cum .left 0 = w.cum .left 0 := by
    simpa using N42_1Angle.turn_cum w .left 0 0 le_rfl
  have hR : (⟨(0,0)::w.left,(0,0)::w.right⟩ : Word).cum .right 0 = w.cum .right 0 := by
    simpa using N42_1Angle.turn_cum w .right 0 0 le_rfl
  exact he.2 ((N15_1.threshold_iff_cum _).2 (by simpa [hL,hR] using hbad))

/-- A state at the original finite lifetime, with an unused instruction,
must take a real advance at the retained angle. -/
theorem not_runs_after_natural_end {q : ℝ} {a : Stage} {w : Word} {b : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)=a.life) {c : SwitchState}
    (hc : c.w = a.reword w T) : ¬ c.runs q c.last := by
  intro h
  have hord := (N4_1.terminal_force_order hf hp hT hTl.le).1
  have hn := not_ready_hold hord (not_ready_terminal hf hp hT hTl)
  apply hn
  simpa [SwitchState.turn,hc] using h.2

end IGBlueprint.Lib.N42_1NaturalEnd

#print axioms IGBlueprint.Lib.N42_1NaturalEnd.not_ready_terminal
#print axioms IGBlueprint.Lib.N42_1NaturalEnd.not_runs_after_natural_end
