import IGBlueprint.Lib.N61_1R
import IGBlueprint.Lib.FwdMeas
import IGBlueprint.Lib.N20_1T

/-!
# Node 61.1: the restart image is measurable in the past

`Wk t a` is the driver of the stage `a` frozen at time `t` and killed after the lifetime. Its
coordinates are measurable for the past σ-algebra `pσ w t` (`measurable_Wk`). Decoding it as a
continuous path (`N20_1T.toC`) and taking the boundary value `FwdMeas.bmapM` gives a
`pσ w t`-measurable function equal to `bmap a.realDriver t x` at every stage alive at `t`, with
continuous driver, for which `x` is alive at `t` (`exists_measurable_bmap_past`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N61_1

open IGBlueprint

/-- The driver frozen at `t` and killed after the lifetime. -/
def Wk (t : ℝ≥0) (a : Stage) : ℝ≥0 → ℝ :=
  fun s => if ((min s t : ℝ≥0) : ℝ≥0∞) < a.life then a.W (min s t) else 0

theorem measurable_Wk (w : Word) (t : ℝ≥0) : Measurable[pσ w t] (Wk t) := by
  letI : MeasurableSpace Stage := pσ w t
  refine measurable_pi_iff.2 fun s => ?_
  intro A hA
  set r : ℝ≥0 := min s t with hr
  have hgen : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet[pσ w t] {a : Stage | (r : ℝ≥0∞) < a.life ∧ a.W r ∈ B} := fun B hB =>
    MeasurableSpace.measurableSet_generateFrom ⟨r, min_le_right _ _, Prod.fst ⁻¹' B,
      measurable_fst hB, rfl⟩
  have hl : MeasurableSet[pσ w t] {a : Stage | (r : ℝ≥0∞) < a.life} := by
    have := hgen univ MeasurableSet.univ
    simpa only [mem_univ, and_true] using this
  have e : (fun a => Wk t a s) ⁻¹' A = {a : Stage | (r : ℝ≥0∞) < a.life ∧ a.W r ∈ A} ∪
      ({a : Stage | (r : ℝ≥0∞) < a.life}ᶜ ∩ {_a | (0 : ℝ) ∈ A}) := by
    ext a
    simp only [Wk, ← hr, mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [e]
  exact (hgen A hA).union (hl.compl.inter (MeasurableSet.const _))

/-- The frozen driver as a continuous path. -/
def gC (t : ℝ≥0) (a : Stage) : C(ℝ≥0, ℝ) := N20_1T.toC (Wk t a)

theorem measurable_gC (w : Word) (t : ℝ≥0) : Measurable[pσ w t] (gC t) :=
  N20_1T.measurable_toC.comp (measurable_Wk w t)

theorem wof_gC {t : ℝ≥0} {a : Stage} (hl : (t : ℝ≥0∞) < a.life) (hW : Continuous a.W) :
    EqOn (FwdMeas.wof (gC t a)) a.toDrive.realDriver (Icc 0 (t : ℝ)) := by
  have hWk : Wk t a = fun s => a.W (min s t) := by
    funext s
    have h : ((min s t : ℝ≥0) : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (by exact_mod_cast min_le_right s t) hl
    simp only [Wk]
    rw [if_pos h]
  have hc : Continuous (fun s : ℝ≥0 => a.W (min s t)) :=
    hW.comp (continuous_id.min continuous_const)
  intro r hr
  show (gC t a) r.toNNReal = a.W r.toNNReal
  unfold gC
  rw [hWk, N20_1T.toC_of_continuous hc]
  show a.W (min r.toNNReal t) = _
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]

/-- **The restart image of a fixed real point is measurable in the past.** -/
theorem exists_measurable_bmap_past (w : Word) (t : ℝ≥0) (x : ℝ) :
    ∃ f : Stage → ℝ, Measurable[pσ w t] f ∧ ∀ a : Stage, (t : ℝ≥0∞) < a.life →
      Continuous a.W → x ∈ alive a.toDrive.realDriver t →
        f a = bmap a.toDrive.realDriver t x := by
  refine ⟨fun a => FwdMeas.bmapM t x (gC t a),
    (FwdMeas.measurable_bmapM t.coe_nonneg x).comp (measurable_gC w t),
    fun a hl hW hx => ?_⟩
  have hEq := wof_gC hl hW
  have hx' : x ∈ alive (FwdMeas.wof (gC t a)) t := by
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, QuantumZipper.isForwardSol_congr_drive (fun r hr => (hEq hr).symm) hu⟩
  show FwdMeas.bmapM t x (gC t a) = _
  rw [FwdMeas.bmapM_eq t.coe_nonneg hx']
  show (QuantumZipper.fwdMap _ t x).re = (QuantumZipper.fwdMap _ t x).re
  rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn hEq]

end IGBlueprint.Lib.N61_1
