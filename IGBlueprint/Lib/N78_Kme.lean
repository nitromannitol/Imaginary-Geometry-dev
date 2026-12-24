import IGBlueprint.Lib.N78_KmeGph
import IGBlueprint.Lib.N78_KmeVal
import IGBlueprint.Lib.N78_KmeLim

/-!
# Node 78.1: `flowMean q w c z` is jointly measurable (`FlowMeasStmt`)

On the Borel set of pairs (word, curve) with a run, the run is read by a Borel map (`exists_reader`), the mean at one time is explicit
(`runMeanAt_eq`) and its limit is taken over the rational parameters (`limUnder_eq`). Elsewhere the value is the explicit mean of the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5ClosingMean

local notation "QH" => QuantumZipper.H

/-- The closing time of the point. -/
def tau (p : ℂ × Cod) : ℝ≥0∞ := closeObs (p.1, dcd p.2)

theorem tau_meas : Measurable tau := measurable_closeObs.comp (measurable_fst.prodMk (meas_dcd.comp measurable_snd))

theorem lt_swallow {W : ℝ → ℝ} {z : ℂ} (hz : z ∈ QH) (t : ℝ≥0) : z ∉ QuantumZipper.fwdHull W t ↔ (t : ℝ≥0∞) < QuantumZipper.swallowTime W z := by
  rw [← not_le]
  refine not_congr ⟨fun h => ?_, fun h => ⟨hz, ?_⟩⟩
  · have h2 := h.2; rwa [ENNReal.ofReal_coe_nnreal] at h2
  · rwa [ENNReal.ofReal_coe_nnreal]

theorem aliveTimes_eq {z : ℂ} (hz : z ∈ QH) (c : Cod) : E3.aliveTimes (dcd c) z = before (tau (z, c)) := by
  unfold E3.aliveTimes before tau
  rw [closeObs_eq (cont_W c) hz]
  ext t
  refine or_congr Iff.rfl ?_
  rw [lt_swallow hz]
  exact lt_min_iff.symm

theorem alive_of {z : ℂ} (hz : z ∈ QH) {c : Cod} {t : ℝ≥0} (ht : t ∈ before (tau (z, c))) : (z, c) ∈ alive t := by
  refine ⟨hz, ?_⟩
  show z ∉ QuantumZipper.fwdHull (drv c) t
  rcases ht with rfl | ht
  · exact (lt_swallow hz 0).2 (by rw [ENNReal.coe_zero]; exact QuantumZipper.swallowTime_pos (drv_cont c) hz)
  · unfold tau at ht
    rw [closeObs_eq (cont_W c) hz] at ht
    exact (lt_swallow hz t).2 (ht.trans_le (min_le_right _ _))

theorem mean_cont (q : ℝ) (w : Word) (c : Cod) {z : ℂ} (hz : z ∈ QH) :
    ContinuousOn (fun s => E3.runMeanAt q w (dcd c) s z) (before (tau (z, c))) := by
  intro t ht
  by_cases h0 : tau (z, c) = 0
  · have e : before (tau (z, c)) = {0} := by
      ext s
      unfold before
      rw [h0]
      simp
    rw [e] at ht ⊢
    exact continuousOn_singleton _ _ t ht
  have ht' : (t : ℝ≥0∞) < tau (z, c) := by
    rcases ht with rfl | ht
    · exact pos_iff_ne_zero.2 h0
    · exact ht
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht'
  have h1' : t < r := ENNReal.coe_lt_coe.1 h1
  exact ((runMeanAt_cont q w c (alive_of hz (Or.inr h2))).continuousAt (Iic_mem_nhds h1')).continuousWithinAt

/-- The time at the parameter `u`. -/
@[irreducible] def tim (u : ℝ) (x : Word × ℂ × Cod) : ℝ≥0 := rho (tau x.2) u

theorem tim_eq (u : ℝ) (x : Word × ℂ × Cod) : tim u x = rho (tau x.2) u := by unfold tim; rfl

theorem tim_meas (u : ℝ) : Measurable (tim u) := by
  unfold tim; exact (meas_rho u).comp (tau_meas.comp measurable_snd)

/-- A centred mark at that time. -/
@[irreducible] def mrk (u : ℝ) (s : Side) (x : Word × ℂ × Cod) (i : ℕ) : ℝ := (dcd x.2.2).V s i (tim u x) - (dcd x.2.2).W (tim u x)

theorem mrk_eq (u : ℝ) (s : Side) (x : Word × ℂ × Cod) (i : ℕ) : mrk u s x i = (dcd x.2.2).V s i (tim u x) - (dcd x.2.2).W (tim u x) := by
  unfold mrk; rfl

theorem read_at {α : Type} [MeasurableSpace α] {f : Cod → ℝ≥0 → ℝ} (hf : Measurable fun p : Cod × ℝ≥0 => f p.1 p.2) {c : α → Cod} (hc : Measurable c)
    {τ : α → ℝ≥0} (hτ : Measurable τ) : Measurable fun a => f (c a) (τ a) :=
  Measurable.comp (g := fun p : Cod × ℝ≥0 => f p.1 p.2) (f := fun a => (c a, τ a)) hf (hc.prodMk hτ)

theorem joint_W : Measurable fun p : Cod × ℝ≥0 => (dcd p.1).W p.2 := meas_joint (V := fun c => (dcd c).W) cont_W meas_W

theorem joint_V (s : Side) (i : ℕ) : Measurable fun p : Cod × ℝ≥0 => (dcd p.1).V s i p.2 :=
  meas_joint (V := fun c => (dcd c).V s i) (fun c => cont_V c s i) (meas_V s i)

theorem code_meas : Measurable fun x : Word × ℂ × Cod => x.2.2 := measurable_snd.comp measurable_snd

theorem mrk_meas (u : ℝ) (s : Side) (i : ℕ) : Measurable fun x => mrk u s x i := by
  have hW : Measurable fun x : Word × ℂ × Cod => (dcd x.2.2).W (tim u x) :=
    read_at (f := fun c => (dcd c).W) joint_W (c := fun x : Word × ℂ × Cod => x.2.2) code_meas (tim_meas u)
  have hV : Measurable fun x : Word × ℂ × Cod => (dcd x.2.2).V s i (tim u x) :=
    read_at (f := fun c => (dcd c).V s i) (joint_V s i) (c := fun x : Word × ℂ × Cod => x.2.2) code_meas (tim_meas u)
  have e : (fun x => mrk u s x i) = fun x => (dcd x.2.2).V s i (tim u x) - (dcd x.2.2).W (tim u x) := funext fun x => mrk_eq u s x i
  rw [e]
  exact Measurable.sub hV hW

/-- The flow at that time. -/
@[irreducible] def flw (u : ℝ) (x : Word × ℂ × Cod) : ℂ × ℝ := floAt (fun x : Word × ℂ × Cod => x.2) (tim u) x

theorem flw_meas (u : ℝ) : Measurable (flw u) := by
  unfold flw; exact floAt_meas measurable_snd (tim_meas u)

/-- The mean of the run at the parameter `u`. -/
def val (q : ℝ) (u : ℝ) (x : Word × ℂ × Cod) : ℝ := expl q x.1 (mrk u .left x) (mrk u .right x) (flw u x).1 - chi q * (flw u x).2

theorem val_meas (q u : ℝ) : Measurable (val q u) := by
  have hf := flw_meas u
  have h1 : Measurable fun x : Word × ℂ × Cod => expl q x.1 (mrk u .left x) (mrk u .right x) (flw u x).1 :=
    meas_expl q (w := fun x : Word × ℂ × Cod => x.1) measurable_fst (x := mrk u .left) (y := mrk u .right) (mrk_meas u .left) (mrk_meas u .right)
      (v := fun x => (flw u x).1) (measurable_fst.comp hf)
  have h2 : Measurable fun x : Word × ℂ × Cod => chi q * (flw u x).2 := measurable_const.mul (measurable_snd.comp hf)
  exact h1.sub h2

theorem val_eq (q : ℝ) (w : Word) (c : Cod) {z : ℂ} (hz : z ∈ QH) (u : Par) :
    val q ((u : ℚ) : ℝ) (w, z, c) = E3.runMeanAt q w (dcd c) (rho (tau (z, c)) ((u : ℚ) : ℝ)) z := by
  have h := alive_of hz (rho_mem (tau (z, c)) u.2)
  have e : tim ((u : ℚ) : ℝ) (w, z, c) = rho (tau (z, c)) ((u : ℚ) : ℝ) := tim_eq _ _
  have h' : (fun x : Word × ℂ × Cod => x.2) (w, z, c) ∈ alive (tim ((u : ℚ) : ℝ) (w, z, c)) := by rw [e]; exact h
  have hf : flw ((u : ℚ) : ℝ) (w, z, c) = (QuantumZipper.fwdMap (drv c) (rho (tau (z, c)) ((u : ℚ) : ℝ)) z,
      (QuantumZipper.logDerivFwd (drv c) (rho (tau (z, c)) ((u : ℚ) : ℝ)) z).im) := by
    unfold flw
    rw [floAt_eq h', e]
  have hm : ∀ s, mrk ((u : ℚ) : ℝ) s (w, z, c) = fun i => (dcd c).V s i (rho (tau (z, c)) ((u : ℚ) : ℝ)) - (dcd c).W (rho (tau (z, c)) ((u : ℚ) : ℝ)) :=
    fun s => funext fun i => by rw [mrk_eq, e]
  rw [runMeanAt_eq q w c h]
  unfold val
  rw [hf, hm, hm]

theorem runMean_eq (q : ℝ) (w : Word) (c : Cod) {z : ℂ} (hz : z ∈ QH) :
    E3.runMean q w (dcd c) z = limUnder (atTop : Filter Par) fun u => val q ((u : ℚ) : ℝ) (w, z, c) := by
  unfold E3.runMean
  rw [aliveTimes_eq hz c, limUnder_eq (mean_cont q w c hz)]
  congr 1
  funext u
  exact (val_eq q w c hz u).symm

/-- **`flowMean` is jointly measurable.** -/
theorem flowMeas : E3.FlowMeasStmt := by
  intro q _ _
  obtain ⟨G, R, hG, hR, hGi, hGR⟩ := exists_reader
  let x : Word × Curve × ℂ → Word × ℂ × Cod := fun y => (y.1, y.2.2, R (y.1, y.2.1))
  have hp : Measurable fun y : Word × Curve × ℂ => (y.1, y.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hz : Measurable fun y : Word × Curve × ℂ => y.2.2 := measurable_snd.comp measurable_snd
  have hx : Measurable x := measurable_fst.prodMk (hz.prodMk (hR.comp hp))
  have h1 : Measurable fun y => limUnder (atTop : Filter Par) fun u => val q ((u : ℚ) : ℝ) (x y) :=
    (StronglyMeasurable.limUnder fun u : Par => ((val_meas q _).comp hx).stronglyMeasurable).measurable
  have hm : ∀ s i, Measurable fun y : Word × Curve × ℂ => ((y.1.atSide s).getD i (0, 0)).1 := fun s i =>
    measurable_fst.comp ((N42_1WordReads.measurable_getD s i).comp measurable_fst)
  have h2 := meas_expl q (measurable_fst : Measurable fun y : Word × Curve × ℂ => y.1) (hm .left) (hm .right) hz
  have e : (fun y : Word × Curve × ℂ => E3.flowMean q y.1 y.2.1 y.2.2) = fun y => if y.2.2 ∈ QH then
      (if (y.1, y.2.1) ∈ G then limUnder (atTop : Filter Par) (fun u => val q ((u : ℚ) : ℝ) (x y)) else
        expl q y.1 (fun i => ((y.1.atSide .left).getD i (0, 0)).1) (fun i => ((y.1.atSide .right).getD i (0, 0)).1) y.2.2) else 0 := by
    funext y
    by_cases hy : y.2.2 ∈ QH
    · rw [ite_eq_left hy]
      by_cases hg : (y.1, y.2.1) ∈ G
      · rw [ite_eq_left hg, E3.flowMean_eq_runMean q _ _ _ (hGR _ hg) _ hy]
        exact runMean_eq q _ _ hy
      · rw [ite_eq_right hg, ← mean_eq q y.1 hy]
        unfold E3.flowMean
        rw [ite_eq_left hy, dite_eq_right fun h => hg ((hGi _).2 h)]
    · rw [ite_eq_right hy]
      unfold E3.flowMean
      rw [ite_eq_right hy]
  rw [e]
  exact Measurable.ite (QuantumZipper.isOpen_H.measurableSet.preimage hz) (Measurable.ite (hG.preimage hp) h1 h2) measurable_const

end IGBlueprint.Lib.N78_Kme
