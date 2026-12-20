import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Sec2.RestartEvolution
import InteractingSLE.Spec.Sec7.Aux122Disint

/-! # Node 4.6, R2: a measurable version of the restarted path

The stage of a coupling restarted at a stopping time `T` reads the driving processes at the
random times `T + t`, so it need not be measurable. Its version built from Leo's progressive
versions `progVersion` is measurable, agrees with it almost surely, and its path equals the
measurable raw path wherever the stage is good, which holds almost surely under the restart kernel.

* `ae_good_of_coupled`: coupled laws charge only good stages.
* `measurable_stageOfC_of`: the frozen stage of processes adapted before the lifetime is measurable.
* `restart_at`: the `Restart` record at a stopping time, with the measurable raw path of the
  progressive version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
  IGBlueprint.Lib.PathMeasurable

/-- Coupled laws charge only good stages. -/
theorem ae_good_of_coupled {q : ℝ} {w : Word} {μ : Measure (Stage × HField)}
    (hμ : IsCoupledLaw q w μ) : ∀ᵐ p ∂μ, p.1 ∈ good := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hm, hmap⟩ := hμ
  rw [← hmap, ae_map_iff hm (PathMeasurable.measurableSet_good.preimage measurable_fst)]
  filter_upwards [hae] with ω hω
  exact good_of_generated hω.2

section

variable {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The frozen stage of processes adapted before the lifetime is measurable. -/
theorem measurable_stageOfC_of {𝓖 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hW : AdaptedBefore 𝓖 ζ W) (hL : ∀ i, AdaptedBefore 𝓖 ζ (VL i))
    (hR : ∀ j, AdaptedBefore 𝓖 ζ (VR j)) : Measurable (stageOfC w W VL VR ζ) := by
  have hDm : Measurable (StageLaw.driveOf w W VL VR ζ) := StageLaw.measurable_driveOf hW hL hR
  have hηm : Measurable fun ω => (stageOfC w W VL VR ζ ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine hDm.prodMk (hηm.prodMk ?_)
  classical
  convert measurable_const (a := true) using 1
  funext ω
  exact decide_eq_true (StageLaw.continuous_creg _)

/-- The progressive version of the coupling restarted at `T`. -/
def pvW (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Sec2.Restart.progVersion ζ X (T ω + t) ω - Sec2.Restart.progVersion ζ W (T ω) ω

/-- The progressive version of the restarted stage. -/
def pvStage (w : Word) (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : Ω → ℝ≥0) : Ω → Stage :=
  stageOfC w (pvW W ζ T W) (fun i => pvW W ζ T (VL i)) (fun j => pvW W ζ T (VR j))
    (fun ω => ζ ω - T ω)

variable {κ : ℝ} [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

omit [StandardBorelSpace Ω] in
/-- The progressive version of a restarted stage is measurable. -/
theorem measurable_pvStage_of (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) (u : Word)
    {VL' : Fin u.left.length → ℝ≥0 → Ω → ℝ} {VR' : Fin u.right.length → ℝ≥0 → Ω → ℝ}
    (hL : ∀ i, AdaptedBefore (drivingFiltration P hX) ζ (VL' i))
    (hR : ∀ j, AdaptedBefore (drivingFiltration P hX) ζ (VR' j)) :
    Measurable (stageOfC u (pvW W ζ T W) (fun i => pvW W ζ T (VL' i))
      (fun j => pvW W ζ T (VR' j)) fun ω => ζ ω - T ω) := by
  have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
  have hWd : AdaptedBefore (drivingFiltration P hX) ζ W :=
    Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_W hX)
  have hζ := isStoppingTime_life (P := P) hX
  have hpW := Sec2.Restart.isStronglyProgressive_progVersion hWd
  exact measurable_stageOfC_of (𝓖 := Sec2.Restart.restartFiltration _ T hT)
    (Sec2.Restart.adaptedBefore_restart hT hζ hpW hpW)
    (fun i => Sec2.Restart.adaptedBefore_restart hT hζ
      (Sec2.Restart.isStronglyProgressive_progVersion (hL i)) hpW)
    (fun j => Sec2.Restart.adaptedBefore_restart hT hζ
      (Sec2.Restart.isStronglyProgressive_progVersion (hR j)) hpW)

omit [StandardBorelSpace Ω] in
theorem measurable_pvStage (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    Measurable (pvStage w W VL VR ζ T) :=
  measurable_pvStage_of hX T hT w
    (fun i => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ P)
      (Coupling.adaptedBefore_killedDriving_VL hX i))
    (fun j => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ P)
      (Coupling.adaptedBefore_killedDriving_VR hX j))

omit [StandardBorelSpace Ω] in
open Sec5.Markov in
/-- On a sample with continuous driving processes before the lifetime, the progressive version
is the restarted stage. -/
theorem pvStage_eq_of (T : Ω → ℝ≥0) (u : Word) {VL' : Fin u.left.length → ℝ≥0 → Ω → ℝ}
    {VR' : Fin u.right.length → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω})
    (hL : ∀ i, ContinuousOn (fun t => VL' i t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω})
    (hR : ∀ j, ContinuousOn (fun t => VR' j t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) :
    stageOfC u (pvW W ζ T W) (fun i => pvW W ζ T (VL' i)) (fun j => pvW W ζ T (VR' j))
        (fun ω => ζ ω - T ω) ω =
      stageOfC u (restartDrv W T) (fun i => restartMark (VL' i) W T)
        (fun j => restartMark (VR' j) W T) (restartLife ζ T) ω := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω - T ω → ((T ω + t : ℝ≥0) : ℝ≥0∞) < ζ ω :=
    fun t ht => (Sec2.Restart.coe_lt_sub_iff (T ω) t).1 ht
  have hT : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω - T ω → ((T ω : ℝ≥0) : ℝ≥0∞) < ζ ω := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) (hlt t ht)
  have eW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → Sec2.Restart.progVersion ζ W t ω = W t ω :=
    fun t ht => Sec2.Restart.progVersion_eq hW ht
  refine stageOfC_congr u rfl (fun t ht => ?_) (fun i t ht => ?_) (fun j t ht => ?_)
  · simp only [pvW, restartDrv, eW _ (hlt t ht), eW _ (hT t ht)]
  · simp only [pvW, restartMark, eW _ (hT t ht), Sec2.Restart.progVersion_eq (hL i) (hlt t ht)]
  · simp only [pvW, restartMark, eW _ (hT t ht), Sec2.Restart.progVersion_eq (hR j) (hlt t ht)]

open Sec5.Markov Sec7 LocalExt in
/-- **The restart record at a stopping time** (R2), with the measurable raw path of the
progressive version and a `𝓓_T`-measurable version `K` of the stopped history. -/
theorem restart_at (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∃ K : Ω → DrivingHist w.left.length w.right.length, Measurable[hT.measurableSpace] K ∧
      (∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) ∧
      ∃ R : Restart κ w.left.length w.right.length hT.measurableSpace P,
        R.F = {ω | (T ω : ℝ≥0∞) < ζ ω} ∧
        R.Y = (fun ω => (Curve.ofRaw (raw (pvStage w W VL VR ζ T ω)),
          restartField κ (h ω, K ω))) ∧
        ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
          R.u ω = wordOf (rwData w (drivingState W VL VR (T ω) ω)) := by
  obtain ⟨K, hKm, hKe⟩ := exists_measurable_stoppedHistory_version (κ := κ) (xL := w.xL)
    (xR := w.xR) (ρL := w.ρL) (ρR := w.ρR) (B := B) hX hT
  have hpath := hC.1.2.2.2.2
  have hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω :=
    hpath.mono fun ω hp => hKe ω hp
  have hfm : Measurable fun ω => restartField κ (h ω, K ω) :=
    (measurable_restartField κ).comp (hC.2.1.prodMk (hKm.mono hT.measurableSpace_le le_rfl))
  refine ⟨K, hKm, hK, restart_of_stop hκ hC hX T hT K hKm hK _
    ((measurable_path'.comp (measurable_pvStage hX T hT)).prodMk hfm) ?_⟩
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
  filter_upwards [ae_isCoupledLaw_restart hκ hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR,
    Sec7.Aux122Disint.ae_ae_condExpKernel (P := P) hT.measurableSpace_le hpath]
    with ω₀ hc hcont hlt hord
  have hμ := hc hlt hord
  have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
  have hGm := (measurable_pvStage_of hX T hT (v ω₀)
    (VL' := fun i => VL (Fin.cast (hvL ω₀) i)) (VR' := fun j => VR (Fin.cast (hvR ω₀) j))
    (fun i => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VL hX _))
    (fun j => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VR hX _))).prodMk hfm
  have hFm : AEMeasurable (fun ω => (stageOfC (v ω₀) (restartDrv W T)
      (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
      (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
      restartField κ (h ω, K ω))) (condExpKernel P hT.measurableSpace ω₀) :=
    hGm.aemeasurable.congr (hcont.mono fun ω hp => Prod.ext
    (pvStage_eq_of T (v ω₀) (VL' := fun i => VL (Fin.cast (hvL ω₀) i))
      (VR' := fun j => VR (Fin.cast (hvR ω₀) j)) hp.2.2.2.1 (fun i => hp.2.2.2.2.1 _)
      (fun j => hp.2.2.2.2.2.1 _)) rfl)
  have hgood := ae_of_ae_map hFm (ae_good_of_coupled hμ)
  filter_upwards [hgood, hcont] with ω hg hp
  have e1 : pvStage w W VL VR ζ T ω = stageOfC w (restartDrv W T)
      (fun i => restartMark (VL i) W T) (fun j => restartMark (VR j) W T) (restartLife ζ T) ω :=
    pvStage_eq_of T w hp.2.2.2.1 (fun i => hp.2.2.2.2.1 i) (fun j => hp.2.2.2.2.2.1 j)
  have hg' : stageOfC w (restartDrv W T) (fun i => restartMark (VL i) W T)
      (fun j => restartMark (VR j) W T) (restartLife ζ T) ω ∈ good := hg
  rw [e1, path_eq_raw hg']

end

end IGBlueprint.Lib.N4_6
