import IGBlueprint.Lib.N4_5ClosingMean
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Coupling.Assembly11Meas
import QuantumZipper.Proofs.Thm11.ExtMeasTamed

/-! A measurable version of the closing mean is built from the explicit harmonic formula and
successively tamed Loewner flows at countably many deterministic times. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5MeanObserve

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_5ClosingMean
open QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

local notation "QH" => QuantumZipper.H

private def Wreg (t : ℝ≥0) (a : Stage) : ℝ := StageLaw.reg a.W t

private theorem measurable_Wreg (t : ℝ≥0) : Measurable (Wreg t) :=
  (measurable_pi_apply t).comp
    (StageLaw.measurable_reg fun s => (measurable_drive_W_at s).comp measurable_toDrive)

private theorem continuous_Wreg (a : Stage) : Continuous fun t => Wreg t a :=
  StageLaw.continuous_reg a.W

private theorem drive_Wreg_eq {a : Stage} (hW : Continuous a.W) :
    drive 1 Wreg a = fun s : ℝ => a.W s.toNNReal := by
  funext s
  simp only [drive, Real.sqrt_one, one_mul, Wreg, StageLaw.reg_eq hW]

private def alive (t : ℝ≥0) : Set (ℂ × Stage) :=
  {p | (t : ℝ≥0∞) < p.2.life ∧ p.1 ∈ QH \ fwdHull (drive 1 Wreg p.2) t}

private theorem measurableSet_alive (t : ℝ≥0) : MeasurableSet (alive t) :=
  (measurableSet_lt measurable_const ((measurable_drive_life.comp measurable_toDrive).comp
    measurable_snd)).inter
    (Thm11Asm.MeasTamed.measurableSet_dom_prod_at measurable_Wreg continuous_Wreg 1 t.coe_nonneg)

/-- An observable time equal to the censored swallowing time on continuous stages at interior
points of the half-plane. -/
def closeObs (p : ℂ × Stage) : ℝ≥0∞ :=
  if p.1 ∈ QH then min p.2.life (swallowTime (drive 1 Wreg p.2) p.1) else 0

theorem measurable_closeObs : Measurable closeObs := by
  refine measurable_of_Iic fun s => ?_
  rcases eq_or_ne s ⊤ with rfl | hs
  · simp
  · have e : closeObs ⁻¹' Iic s = {p : ℂ × Stage | p.1 ∉ QH} ∪
        {p : ℂ × Stage | p.2.life ≤ s} ∪
        {p : ℂ × Stage | p.1 ∈ fwdHull (drive 1 Wreg p.2) (s.toNNReal : ℝ)} := by
      ext p
      by_cases hp : p.1 ∈ QH
      · simp only [closeObs, hp, if_true, mem_preimage, mem_Iic, mem_union,
          mem_ofPred_eq, not_true_eq_false, false_or, min_le_iff]
        simp only [fwdHull, mem_ofPred_eq, hp, true_and, ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hs]
      · simp [closeObs, hp]
    rw [e]
    refine ((QuantumZipper.isOpen_H.measurableSet.preimage measurable_fst).compl.union
      (measurableSet_le ((measurable_drive_life.comp measurable_toDrive).comp measurable_snd)
        measurable_const)).union ?_
    exact NonSwallow.measurableSet_fwdHull_prod measurable_Wreg continuous_Wreg 1 s.toNNReal.coe_nonneg

theorem closeObs_eq {a : Stage} (hW : Continuous a.W) {z : ℂ} (hz : z ∈ QH) :
    closeObs (z, a) = closing a z := by
  simp only [closeObs, hz, if_true, closing, drive_Wreg_eq hW]

@[irreducible] def stageMeanObs (k : ℝ) (w : Word) (t : ℝ≥0) (p : ℂ × Stage) : ℝ :=
  (alive t).indicator (fun p => meanHarmonic k w.ρL w.ρR
    (fun i => p.2.toDrive.left w i t - p.2.W t)
    (fun i => p.2.toDrive.right w i t - p.2.W t)
    (fwdMap (drive 1 Wreg p.2) t p.1) - chiC k * (logDerivFwd (drive 1 Wreg p.2) t p.1).im) p

theorem measurable_stageMeanObs (k : ℝ) (w : Word) (t : ℝ≥0) :
    Measurable (stageMeanObs k w t) := by
  let F (n : ℕ) : ℂ × Stage → ℝ := (alive t).indicator fun p =>
    meanHarmonic k w.ρL w.ρR (fun i => p.2.toDrive.left w i t - p.2.W t)
      (fun i => p.2.toDrive.right w i t - p.2.W t)
      (tamedZ (drive 1 Wreg p.2) (1 / ((n : ℝ) + 1)) p.1 t) -
        chiC k * tamedA (drive 1 Wreg p.2) (1 / ((n : ℝ) + 1)) p.1 t
  have hW : Measurable fun p : ℂ × Stage => p.2.W t :=
    ((measurable_drive_W_at t).comp measurable_toDrive).comp measurable_snd
  have hL : Measurable fun p : ℂ × Stage => fun i => p.2.toDrive.left w i t - p.2.W t :=
    measurable_pi_iff.2 fun i => (((measurable_drive_V_at .left i t).comp measurable_toDrive).comp
      measurable_snd).sub hW
  have hR : Measurable fun p : ℂ × Stage => fun i => p.2.toDrive.right w i t - p.2.W t :=
    measurable_pi_iff.2 fun i => (((measurable_drive_V_at .right i t).comp measurable_toDrive).comp
      measurable_snd).sub hW
  refine measurable_of_tendsto_metrizable (f := F) (fun n => ?_) ?_
  · obtain ⟨hZ, hA⟩ := QuantumZipper.measurable_tamed_drive 1 (c := 1 / ((n : ℝ) + 1))
      (by positivity) Wreg continuous_Wreg t.coe_nonneg (fun r _ => measurable_Wreg r)
    exact (((measurable_meanHarmonic_prod k w.ρL w.ρR).comp (hL.prodMk (hR.prodMk hZ))).sub
      (hA.const_mul _)).indicator (measurableSet_alive t)
  · rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p ∈ alive t
    · simp only [F, stageMeanObs, indicator_of_mem hp]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Thm11Asm.MeasTamed.eventually_tamed_eq_at
        (NonSwallow.continuous_drive_ns continuous_Wreg 1 p.2) hp.2.1 t.coe_nonneg hp.2.2]
        with n hn
      rw [hn.1, hn.2]
    · simp only [F, stageMeanObs, indicator_of_notMem hp]
      exact tendsto_const_nhds

/-- Fixed-time observations agree with the analytic mean on live unswallowed points and
ordered marks. -/
theorem stageMeanObs_eq {k : ℝ} {w : Word} {a : Stage} (hW : Continuous a.W)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {z : ℂ}
    (hz : z ∈ QH \ fwdHull (fun s : ℝ => a.W s.toNNReal) t)
    (hL : ∀ i, a.toDrive.left w i t ≤ a.W t) (hR : ∀ i, a.W t ≤ a.toDrive.right w i t) :
    stageMeanObs k w t (z, a) = N4_5W.stageMean k w a t z := by
  have hA : (z, a) ∈ alive t := ⟨ht, by rw [drive_Wreg_eq hW]; exact hz⟩
  rw [stageMeanObs, indicator_of_mem hA, drive_Wreg_eq hW]
  have hg := InteractingSLE.Ito.im_fwdMap_pos (hW.comp continuous_real_toNNReal) t.coe_nonneg hz
    ⟨t.coe_nonneg, le_rfl⟩
  exact (InteractingSLE.Ito.couplingMean_eq_meanHarmonic (fun i => sub_nonpos.2 (hL i))
    (fun i => sub_nonneg.2 (hR i))
    (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t) hg).symm

private def gridIndex (n : ℕ) (T : ℝ≥0∞) : ℕ :=
  if T = ⊤ then n * 2 ^ n else StageLaw.dIdx n T.toNNReal

private theorem measurable_gridIndex (n : ℕ) : Measurable (gridIndex n) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    ((StageLaw.measurable_dIdx n).comp ENNReal.measurable_toNNReal)

private theorem approach_eq_grid (n : ℕ) (T : ℝ≥0∞) :
    approach T n = (gridIndex n T : ℝ≥0) / 2 ^ n := by
  by_cases h : T = ⊤
  · simp only [approach, gridIndex, h, if_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)).symm
  · simp [approach, gridIndex, h, StageLaw.dB]

/-- The observable mean at a single dyadic approximation to the closing time. -/
@[irreducible] def meanStep (k : ℝ) (w : Word) (n : ℕ) (p : ℂ × Stage) : ℝ :=
  stageMeanObs k w ((gridIndex n (closeObs p) : ℝ≥0) / 2 ^ n) p

theorem meanStep_eq (k : ℝ) (w : Word) (n : ℕ) (p : ℂ × Stage) :
    meanStep k w n p = stageMeanObs k w (approach (closeObs p) n) p := by
  rw [meanStep, approach_eq_grid]

theorem measurable_meanStep (k : ℝ) (w : Word) (n : ℕ) : Measurable (meanStep k w n) := by
  have hm (j : ℕ) : Measurable (stageMeanObs k w ((j : ℝ≥0) / 2 ^ n)) :=
    measurable_stageMeanObs k w _
  have hi := (measurable_gridIndex n).comp measurable_closeObs
  have h : Measurable (fun p : (ℂ × Stage) × ℕ =>
      stageMeanObs k w ((p.2 : ℝ≥0) / 2 ^ n) p.1) :=
    measurable_from_prod_countable_left (f := fun p : (ℂ × Stage) × ℕ =>
      stageMeanObs k w ((p.2 : ℝ≥0) / 2 ^ n) p.1) hm
  unfold meanStep
  exact h.comp (measurable_id.prodMk hi)

/-- A jointly measurable mean from the countable closing-time grid for all stages and points. -/
@[irreducible] def meanObs (k : ℝ) (w : Word) (p : ℂ × Stage) : ℝ :=
  limsup (fun n => meanStep k w n p) atTop

theorem measurable_meanObs (k : ℝ) (w : Word) : Measurable (meanObs k w) := by
  unfold meanObs
  exact Measurable.limsup (f := fun n => meanStep k w n) (measurable_meanStep k w)

end IGBlueprint.Lib.N4_5MeanObserve
