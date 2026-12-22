import IGBlueprint.Lib.N40_2RepPartsC
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N28_1FinGood

/-!
# Node 40.2, repaired form: the logarithm of a nice transient ray is a line

A nice ray has a simple lifted strand from every time (`RayNice.injective`), hence an injective logarithm by the argument
of node 23.1 (`N23_1Fin.injective_logLift`). The rest is the general theory of the log line of node 29.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N20_0 (exteriorDriver)

variable {e : PlaneRay}

/-- The driver from every time is the driver of a nice pair, so its lifted tip never returns. -/
theorem exterior_injective (h : N40_2Cor.RayNice e) (c : ℝ) :
    Function.Injective (radialCoverTip (exteriorDriver e.U c)) := by
  obtain ⟨a, ha, hn⟩ := h c
  have h1 := hn.injective (c - a).toNNReal
  have h2 : shiftW (exteriorDriver e.U a) (c - a).toNNReal = exteriorDriver e.U c := by
    funext u
    simp only [shiftW, exteriorDriver, NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 ha)]
    ring_nf
  rwa [h2] at h1

theorem inward_simple (hg : e.generated) (h : N40_2Cor.RayNice e) (c : ℝ) :
    (e.inward c).W ∈ SimpleLiftEvent := by
  have hA := inward_allGen hg c
  obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U c)
  have hW : ∀ u, exteriorDriver e.U c u = (e.inward c).W u + 2 * π * (-n : ℤ) := by
    intro u
    show -e.U (c + u) = -fracTurn (e.U c) - (e.U (c + u) - e.U c) + 2 * π * (-n : ℤ)
    unfold fullTurn at hn
    push_cast; linarith
  refine mem_simpleLiftEvent (L := fun t => Complex.I * radialCoverTip (e.inward c).W t) hA.cont hA.gen0
    (continuous_const.mul (continuous_coverTip hA)) (fun t => radialCoverTip_exp hA.cont (hA.gen0 t)) fun s t hst => ?_
  refine exterior_injective h c ?_
  rw [coverTip_add_turn hW hA.cont (hA.gen0 s), coverTip_add_turn hW hA.cont (hA.gen0 t),
    mul_left_cancel₀ Complex.I_ne_zero hst]

theorem logProps (hg : e.generated) (h : N40_2Cor.RayNice e) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) : N29_1.LogProps e := by
  have hc := N24_5.continuous_η_of_generated hg
  obtain ⟨l, hl, hle⟩ := exists_logLift hc hne
  have hi := injective_logLift hg hne (fun s => inward_simple hg h s) hl hle
  exact ⟨⟨hc, (hg 0).1, ht⟩, fun t => ((hg t).2.2.2 t le_rfl).2.1, hne,
    fun T => ⟨l, hl.continuousOn, hi.injOn, fun t _ => hle t⟩⟩

/-- **The logarithm of a nice transient ray is a line.** -/
theorem linePart : LinePart := by
  intro p θ e hg h ht hne
  have hl := logProps hg h ht hne
  have h0 : e.addIndex 0 = e := by
    show (⟨fun s => e.U s + (0 : ℤ) * fullTurn, e.X, e.η⟩ : PlaneRay) = e
    simp
  constructor
  · have h1 := N29_1.isLine_logLine hl (N29_1.continuous_tipLog hg hne) 0 0 p θ
    rw [h0] at h1
    exact h1
  · intro t
    have h1 := N29_1.exp_logLine hl 0 0 p θ t
    rw [N29_1.atPoint_sequence hl.toTipProps, h0] at h1
    exact h1

end IGBlueprint.Lib.N40_2Rep
