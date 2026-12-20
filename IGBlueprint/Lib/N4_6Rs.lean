import IGBlueprint.Lib.N4_6Stop
import IGBlueprint.Lib.N21_3Char
import InteractingSLE.Spec.Sec7.LocalExtERestart

/-! # Node 4.6, R2: the restart record at a stopping time

* `rwData`, `measurable_wordOf`: the restarted word read from a driving state, measurably.
* `reword_eq_of_good`: on a good sample it is the stage's restarted word `a.reword w t`.
* `restart_of_stop`: at a stopping time `T` of the driving filtration, the restart of the coupling
  is a `Restart` record for the past at `T` (word read from the stopped history, event `{T < ζ}`),
  given a measurable version `Y` of the restarted path and field (almost surely under the
  conditional kernel).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK

/-- The list of a finite family is measurable. -/
theorem measurable_ofFn {α : Type} [MeasurableSpace α] {n : ℕ} {f : α → Fin n → ℝ × ℝ}
    (hf : ∀ i, Measurable fun a => f a i) : Measurable fun a => List.ofFn (f a) := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
  show Measurable fun a => (List.ofFn (f a))[i]?
  by_cases hi : i < n
  · have e : (fun a => (List.ofFn (f a))[i]?) = fun a => some (f a ⟨i, hi⟩) := by
      funext a; simp [hi]
    rw [e]
    exact Lib.N21_3.measurable_some_comp (hf _)
  · have e : (fun a => (List.ofFn (f a))[i]?) = fun _ => none := by
      funext a; simp [hi]
    rw [e]
    exact measurable_const

/-- `wordOf` is measurable. -/
theorem measurable_wordOf {nL nR : ℕ} : Measurable (wordOf (nL := nL) (nR := nR)) :=
  StageLaw.measurable_of_comap (F := fun w : Word => (w.left, w.right))
    ((measurable_ofFn fun i => ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_ofFn fun j => ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

/-- The word data of the word restarted at a driving state. -/
def rwData (w : Word) (x : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)) :
    InteractingSLE.Exist.Staged.WordData w.left.length w.right.length :=
  ((fun i => x.2.1 i - x.1, fun j => x.2.2 j - x.1), (w.ρL, w.ρR))

theorem measurable_rwData (w : Word) : Measurable (rwData w) := by
  unfold rwData
  refine ((measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)).sub measurable_fst).prodMk
    (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_snd)).sub measurable_fst)).prodMk measurable_const

section

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- On a good sample, before the lifetime, the stage's restarted word is read from the driving
state. -/
theorem reword_eq_of_good {ω : Ω}
    (hg : StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    (stageOfC w W VL VR ζ ω).reword w t =
      wordOf (rwData w (Sec7.drivingState W VL VR t ω)) := by
  obtain ⟨hW, hL, hR⟩ := hg.2.2 t ht
  simp only [Stage.reword, wordOf, rwData, Sec7.drivingState]
  congr 1
  · congr 1; funext i
    exact Prod.ext (congrArg₂ (fun a b => a - b) (hL i) hW) rfl
  · congr 1; funext j
    exact Prod.ext (congrArg₂ (fun a b => a - b) (hR j) hW) rfl

variable [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {h : Ω → HField}

open Sec5.Markov Sec7 LocalExt in
/-- **The restart record at a stopping time** (R2): the word is read from the stopped history,
the event is `{T < ζ}`, and `Y` is any measurable version of the restarted path and field. -/
theorem restart_of_stop (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω)
    (Y : Ω → Curve × HField) (hYm : Measurable Y)
    (hY : ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞) < ζ ω₀ →
      (wordOf (rwData w (drivingState W VL VR (T ω₀) ω₀))).ordered →
      ∀ᵐ ω ∂(condExpKernel P hT.measurableSpace ω₀),
        Y ω = ((stageOfC w (restartDrv W T) (fun i => restartMark (VL i) W T)
          (fun j => restartMark (VR j) W T) (restartLife ζ T) ω).path, restartField κ (h ω, K ω))) :
    ∃ R : Restart κ w.left.length w.right.length hT.measurableSpace P,
      R.F = {ω | (T ω : ℝ≥0∞) < ζ ω} ∧ R.Y = Y ∧
      ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
        R.u ω = wordOf (rwData w (drivingState W VL VR (T ω) ω)) := by
  set v : Ω → Word := fun ω => wordOf (rwData w (drivingState W VL VR (T ω) ω)) with hv
  have hvL : ∀ ω, (v ω).left.length = w.left.length := fun _ => List.length_ofFn
  have hvR : ∀ ω, (v ω).right.length = w.right.length := fun _ => List.length_ofFn
  have hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω := fun ω i =>
    congrArg Prod.fst (List.get_ofFn _ i)
  have hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω := fun ω j =>
    congrArg Prod.fst (List.get_ofFn _ j)
  have hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i) := fun ω i => by
    show ((v ω).left.get i).2 = (w.left.get (Fin.cast (hvL ω) i)).2
    rw [show (v ω).left.get i = _ from List.get_ofFn _ i]
    rfl
  have hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j) := fun ω j => by
    show ((v ω).right.get j).2 = (w.right.get (Fin.cast (hvR ω) j)).2
    rw [show (v ω).right.get j = _ from List.get_ofFn _ j]
    rfl
  have hP := ae_paired_restart hκ hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR
  have huv : ∀ ω, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω →
      wordOf (rwData w (histState (K ω))) = v ω := fun ω hlt hk => by
    rw [hk, histState_stoppedHistory_of_lt (τ := fun ω => (T ω : WithTop ℝ≥0)) rfl hlt]
  refine ⟨{ le := hT.measurableSpace_le
            u := fun ω => wordOf (rwData w (histState (K ω)))
            mu := measurable_wordOf.comp ((measurable_rwData w).comp (measurable_histState.comp hKm))
            lenL := fun _ => List.length_ofFn
            lenR := fun _ => List.length_ofFn
            F := {ω | (T ω : ℝ≥0∞) < ζ ω}
            mF := measurableSet_lt_life hX hT
            Y := Y
            mY := hYm
            law := ?_ }, rfl, rfl, ?_⟩
  · filter_upwards [hP, hY, hK] with ω₀ hp hy hk hF hord
    have hlt : (T ω₀ : ℝ≥0∞) < ζ ω₀ := hF
    have hu := huv ω₀ hlt (hk hlt)
    rw [hu] at hord ⊢
    rw [← hp hlt hord]
    refine Measure.map_congr ((hy hlt hord).mono fun ω hω => ?_)
    rw [hω]
    rfl
  · filter_upwards [hK] with ω hk hlt
    exact huv ω hlt (hk hlt)

end

end IGBlueprint.Lib.N4_6
