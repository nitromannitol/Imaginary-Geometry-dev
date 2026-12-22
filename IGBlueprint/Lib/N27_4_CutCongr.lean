import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N20_2Hist

/-! The chart of a cut depends only on the stage up to the cut (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

private theorem forwardSol_congr {U V : ℝ → ℝ} {t : ℝ} (h : EqOn U V (Icc 0 t)) (z : ℂ) :
    (fun u => QuantumZipper.IsForwardSol U z t u) = fun u => QuantumZipper.IsForwardSol V z t u := by
  funext u
  refine propext ⟨fun hu => ⟨hu.1, fun s hs => ⟨(hu.2 s hs).1, ?_⟩⟩,
    fun hu => ⟨hu.1, fun s hs => ⟨(hu.2 s hs).1, ?_⟩⟩⟩
  · rw [← h hs]
    exact (hu.2 s hs).2
  · rw [h hs]
    exact (hu.2 s hs).2

private theorem choose_sol_congr {p q : (ℝ → ℂ) → Prop} (h : p = q) (t : ℝ) :
    (if h : ∃ u, p u then h.choose t else (0 : ℂ)) =
      if h : ∃ u, q u then h.choose t else (0 : ℂ) := by
  subst h
  rfl

private theorem choose_point_congr {p q : ℂ → Prop} (h : p = q) :
    (if h : ∃! u, p u then h.choose else (0 : ℂ)) =
      if h : ∃! u, q u then h.choose else (0 : ℂ) := by
  subst h
  rfl

theorem fwdMapInv_congr_Icc {U V : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V) {t : ℝ}
    (ht : 0 ≤ t) (h : EqOn U V (Icc 0 t)) :
    QuantumZipper.fwdMapInv U t = QuantumZipper.fwdMapInv V t := by
  have hhull : QuantumZipper.fwdHull U t = QuantumZipper.fwdHull V t :=
    Set.ext fun a => N20_2.mem_fwdHull_congr hU hV ht (fun r hr => h hr) a
  have hmap : ∀ z, QuantumZipper.fwdMap U t z = QuantumZipper.fwdMap V t z := fun z =>
    choose_sol_congr (forwardSol_congr h z) t
  funext w
  have hp : (fun z' => z' ∈ QuantumZipper.H \ QuantumZipper.fwdHull U t ∧
      QuantumZipper.fwdMap U t z' = w) = fun z' => z' ∈ QuantumZipper.H \ QuantumZipper.fwdHull V t ∧
      QuantumZipper.fwdMap V t z' = w := by
    funext z
    rw [hhull, hmap z]
  exact choose_point_congr hp

theorem zipChart_congr {Q Q' : Stage} (hW : Continuous Q.W) (hW' : Continuous Q'.W) {r : ℝ≥0}
    (h : ∀ s ≤ r, Q.W s = Q'.W s) : Q.zipChart r = Q'.zipChart r := by
  have hU : Q.unzip r = Q'.unzip r := by
    refine fwdMapInv_congr_Icc (hW.comp continuous_real_toNNReal)
      (hW'.comp continuous_real_toNNReal) r.2 fun s hs => h _ ?_
    exact Real.toNNReal_le_iff_le_coe.2 hs.2
  unfold Stage.zipChart
  rw [hU]

theorem cutMap_congr {p : Pocket} {Q Q' : Stage} (hW : Continuous Q.W) (hW' : Continuous Q'.W)
    {r : ℝ≥0} (h : ∀ s ≤ r, Q.W s = Q'.W s) (ℓ : ℝ) : cutMap p Q r ℓ = cutMap p Q' r ℓ := by
  unfold cutMap
  rw [zipChart_congr hW hW' h]

theorem cutScale_eq_cutPos (s : Side) (Q : Stage) (b : ℝ) (r : ℝ≥0) :
    cutScale s Q b r = s.sign * cutPos s b Q r := rfl

theorem sign_mul_cutScale (s : Side) (Q : Stage) (b : ℝ) (r : ℝ≥0) :
    s.sign * cutScale s Q b r = cutPos s b Q r := by
  rw [cutScale_eq_cutPos, ← mul_assoc]
  cases s <;> simp [Side.sign]

end IGBlueprint.Lib.N27_4
