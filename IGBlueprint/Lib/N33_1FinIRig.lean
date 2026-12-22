import IGBlueprint.Lib.N33_1FinIMean
import IGBlueprint.Lib.N33_1FinICrv
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import InteractingSLE.Spec.ZhanGT4.DualSeedInstMeas
import InteractingSLE.Foundations.SLE.SpaceFilling

/-!
# Node 33.1: the experiment, the clock as a family of stopping times, and the adapted values

`Rig` collects a chord coupled with its field, on a space where all path properties hold at every sample.
`sg t` is the chordal time at the radial time `t`; it is a stopping time (`sg_stop`), `Fil` is the stopped filtration and
`rad_adapted` says that the radial driver and its marks are adapted to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open QuantumZipper.FwdClock (fwdLogCR)
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- A driver which visits `u`, good at every sample and adapted. -/
structure Rig0 (u : ℂ) {Ω : Type} [mΩ : MeasurableSpace Ω] (G : Filtration ℝ≥0 mΩ) (a : Ω → Stage) (τ : Ω → ℝ) : Prop where
  imu : 0 < u.im
  nice : ∀ ω, N16_1Fin.Nice (a ω)
  blow : ∀ ω, Blow (a ω).realDriver u (τ ω)
  adW : ∀ t, Measurable[G t] fun ω => (a ω).W t

/-- A chord with its field, good at every sample. -/
structure Rig (K : ℝ) (w : Word) (u : ℂ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (G : Filtration ℝ≥0 mΩ) (a : Ω → Stage) (b : Ω → ℝ≥0 → ℝ) (τ : Ω → ℝ) (h : Ω → HField) : Prop extends
    Rig0 u G a τ where
  prob : IsProbabilityMeasure P
  ord : w.ordered
  null : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[G 0] A
  chord : ∀ ω, Chord K w (a ω).toDrive (b ω)
  tip : ∀ ω, (a ω).η (τ ω).toNNReal = u
  adV : ∀ s i t, Measurable[G t] fun ω => (a ω).V s i t
  meas : Measurable h
  char : ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime G fun ω => (σ ω : WithTop ℝ≥0)) (φ : HTest), ∀ᵐ ω ∂P,
    Disjoint (tsupport φ) (fwdHull (a ω).realDriver (σ ω)) →
      P[fun ω => cis (h ω φ) | hσ.measurableSpace] ω =
        charGaussian (∫ z, chMean K w (a ω).toDrive (σ ω) z * φ z)
          (greenCov (H \ fwdHull (a ω).realDriver (σ ω)) φ φ)
  loc : ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime G fun ω => (σ ω : WithTop ℝ≥0)),
    ∃ h₁ : Ω → HField, Measurable h₁ ∧
      (∀ᵐ ω ∂P, IsHarmonicDistOn (h₁ ω) (H \ fwdHull (a ω).realDriver (σ ω))) ∧
      IsCondZeroBoundaryGFF P (hσ.measurableSpace ⊔ observed h₁)
        (fun ω => H \ fwdHull (a ω).realDriver (σ ω)) (fun ω => h ω - h₁ ω)

variable {K : ℝ} {w : Word} {u : ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

/-- The chordal time at the radial time `t`. -/
def sg (a : Ω → Stage) (u : ℂ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 := (tm (a ω).realDriver u t).toNNReal

/-- The value of a function of the driver, killed when `u` is swallowed. -/
def kill (a : Ω → Stage) (u : ℂ) (f : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if u ∈ fwdHull (a ω).realDriver s then 0 else f (a ω).realDriver s

theorem past_meas {Ω : Type} {m : MeasurableSpace Ω} (t : ℝ≥0) (r : Ω → Radial)
    (hW : ∀ s, Measurable fun ω => (r ω).W (min t s)) (hV : ∀ i s, Measurable fun ω => (r ω).V i (min t s))
    (hl : ∀ ω, (r ω).life = ⊤) : Measurable fun ω => (r ω).past t := by
  refine (Measurable.of_eval hW).prodMk ((Measurable.of_eval fun i => Measurable.of_eval (hV i)).prodMk ?_)
  simp only [hl]
  exact measurable_const

namespace Rig0

variable (R : Rig0 u G a τ)
include R

theorem sg_coe (t : ℝ≥0) (ω : Ω) : (sg a u t ω : ℝ) = tm (a ω).realDriver u t :=
  Real.coe_toNNReal _ ((R.blow ω).tm_nonneg t.coe_nonneg)

theorem sg_lt (t : ℝ≥0) (ω : Ω) : (sg a u t ω : ℝ) < τ ω := by
  rw [R.sg_coe]; exact (R.blow ω).tm_lt t.coe_nonneg

theorem sg_mono (ω : Ω) : Monotone fun t => sg a u t ω := fun s t hst => by
  rw [← NNReal.coe_le_coe, R.sg_coe, R.sg_coe]
  exact (R.blow ω).tm_strict.monotoneOn s.coe_nonneg t.coe_nonneg (by exact_mod_cast hst)

theorem cW (ω : Ω) : Continuous fun t => (a ω).W t := (R.nice ω).2.2.1

theorem hull_meas (z : ℂ) (s : ℝ≥0) : MeasurableSet[G s] {ω | z ∈ fwdHull (a ω).realDriver s} := by
  have h1 := measurableSet_mem_fwdHull_drive (m := G s) (B := fun t ω => (a ω).W t) R.cW 1 s.coe_nonneg
    (fun r hr => (R.adW r).mono (G.mono (by exact_mod_cast hr)) le_rfl) z
  have e : ∀ ω, QuantumZipper.drive 1 (fun t ω => (a ω).W t) ω = (a ω).realDriver := fun ω => by
    funext r
    simp [QuantumZipper.drive, Drive.realDriver]
  simp only [e] at h1
  exact h1

theorem map_meas (s : ℝ≥0) : Measurable[G s] fun ω => fwdMap (a ω).realDriver s u :=
  ZhanGT4.measurable_fwdMap_of_adapted (X := fun t ω => (a ω).W t) R.adW R.cW s R.imu

theorem log_meas (s : ℝ≥0) : Measurable[G s] fun ω =>
    if u ∈ fwdHull (a ω).realDriver s then 0 else logDerivFwd (a ω).realDriver s u := by
  have hAd : AdaptedBefore G (fun _ => (⊤ : ℝ≥0∞)) fun t ω => (a ω).W t := by
    intro r A hA
    have he : {ω | (r : ℝ≥0∞) < ⊤ ∧ (a ω).W r ∈ A} = (fun ω => (a ω).W r) ⁻¹' A := by
      ext ω; simp only [mem_ofPred_eq, ENNReal.coe_lt_top, true_and, mem_preimage]
    rw [he]; exact R.adW r hA
  have hm := Ito.measurable_logDerivFwd_alive hAd (fun ω _ => (R.cW ω).continuousOn) MeasurableSet.univ R.imu s
  have e : (fun ω => if u ∈ fwdHull (a ω).realDriver s then 0 else logDerivFwd (a ω).realDriver s u) =
      fun ω => if u ∈ fwdHull (a ω).realDriver s then 0 else
        if ω ∈ Ito.aliveSet (fun t ω => (a ω).W t) (fun _ => ⊤) univ u s then
          logDerivFwd (Ito.rpath fun t => (a ω).W t) s u else 0 := by
    funext ω
    by_cases h1 : u ∈ fwdHull (a ω).realDriver s
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left]
      · rfl
      · exact ⟨mem_univ _, ENNReal.coe_lt_top, Ito.exists_isForwardSol_of_mem s.coe_nonneg ⟨R.imu, h1⟩⟩
  rw [e]
  exact Measurable.ite (R.hull_meas u s) measurable_const hm

theorem ck_meas (s : ℝ≥0) : Measurable[G s] (kill a u (fun W s => ck W u s) s) := by
  have e : kill a u (fun W s => ck W u s) s = fun ω => if u ∈ fwdHull (a ω).realDriver s then 0 else
      Real.log u.im - (Real.log (fwdMap (a ω).realDriver s u).im -
        (if u ∈ fwdHull (a ω).realDriver s then 0 else logDerivFwd (a ω).realDriver s u).re) := by
    funext ω
    unfold kill
    by_cases h1 : u ∈ fwdHull (a ω).realDriver s
    · rw [ite_eq_left h1, ite_eq_left h1]
    · simp only [ite_eq_right h1]; rfl
  rw [e]
  exact Measurable.ite (R.hull_meas u s) measurable_const (measurable_const.sub
    ((Real.measurable_log.comp (Complex.measurable_im.comp (R.map_meas s))).sub (Complex.measurable_re.comp (R.log_meas s))))

/-- **The clock is a stopping time.** -/
theorem sg_stop (t : ℝ≥0) : IsStoppingTime G fun ω => (sg a u t ω : WithTop ℝ≥0) := fun s => by
  have e : {ω | (sg a u t ω : WithTop ℝ≥0) ≤ s} = {ω | u ∈ fwdHull (a ω).realDriver s} ∪
      ({ω | u ∈ fwdHull (a ω).realDriver s}ᶜ ∩ {ω | (t : ℝ) ≤ kill a u (fun W s => ck W u s) s ω}) := by
    ext ω
    have h1 : (sg a u t ω : WithTop ℝ≥0) ≤ s ↔ tm (a ω).realDriver u t ≤ s := by
      rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, R.sg_coe]
    show (sg a u t ω : WithTop ℝ≥0) ≤ s ↔ _
    rw [h1, (R.blow ω).tm_le_iff t.coe_nonneg s.coe_nonneg]
    by_cases h2 : u ∈ fwdHull (a ω).realDriver s
    · simp [h2]
    · simp [h2, kill]
  rw [e]
  exact (R.hull_meas u s).union ((R.hull_meas u s).compl.inter (measurableSet_le measurable_const (R.ck_meas s)))

/-- **A killed function of the driver at the clock.** -/
theorem kill_at {f : (ℝ → ℝ) → ℝ → ℝ} (hm : ∀ s : ℝ≥0, Measurable[G s] (kill a u f s))
    (hc : ∀ ω, ∀ T, 0 ≤ T → T < τ ω → ContinuousOn (f (a ω).realDriver) (Icc 0 T)) (t : ℝ≥0) :
    Measurable[(R.sg_stop t).measurableSpace] fun ω => f (a ω).realDriver (tm (a ω).realDriver u t) := by
  have hrc : ∀ ω s, ContinuousWithinAt (kill a u f · ω) (Ici s) s := fun ω s => by
    rcases lt_or_ge (s : ℝ) (τ ω) with h1 | h1
    · obtain ⟨T, h2, h3⟩ := exists_between h1
      have h0 : (0 : ℝ) ≤ T := s.coe_nonneg.trans h2.le
      have h5 : ContinuousWithinAt (fun r : ℝ≥0 => f (a ω).realDriver r) {r | (r : ℝ) < T} s :=
        (hc ω T h0 h3 s ⟨s.coe_nonneg, h2.le⟩).comp NNReal.continuous_coe.continuousWithinAt
          fun r hr => ⟨r.coe_nonneg, le_of_lt hr⟩
      have h6 : {r : ℝ≥0 | (r : ℝ) < T} ∈ 𝓝 s := (isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds h2
      refine ((h5.continuousAt h6).congr ?_).continuousWithinAt
      filter_upwards [h6] with r hr
      exact (ite_eq_right ((R.blow ω).live r r.coe_nonneg (lt_trans hr h3)).2).symm
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun r (hr : s ≤ r) => ?_) ?_
      · exact ite_eq_left ((R.blow ω).dead r (h1.trans (by exact_mod_cast hr)))
      · exact ite_eq_left ((R.blow ω).dead s h1)
  have h1 := measurable_stoppedValue (isStronglyProgressive_of_rightContinuous
    (fun s => (hm s).stronglyMeasurable) hrc) (R.sg_stop t)
  convert h1 using 1
  funext ω
  show _ = kill a u f (sg a u t ω) ω
  unfold kill
  rw [R.sg_coe, ite_eq_right ((R.blow ω).alive t.coe_nonneg).2]

/-- The value of a continuous adapted process at the clock. -/
theorem cont_at {X : ℝ≥0 → Ω → ℝ} (hm : ∀ s, Measurable[G s] (X s)) (hc : ∀ ω, Continuous (X · ω)) (t : ℝ≥0) :
    Measurable[(R.sg_stop t).measurableSpace] fun ω => X (sg a u t ω) ω :=
  measurable_stoppedValue (isStronglyProgressive_of_rightContinuous (fun s => (hm s).stronglyMeasurable)
    fun ω _ => (hc ω).continuousWithinAt) (R.sg_stop t)

theorem z_at (t : ℝ≥0) : Measurable[(R.sg_stop t).measurableSpace] fun ω =>
    fwdMap (a ω).realDriver (tm (a ω).realDriver u t) u := by
  have hc := fun ω (T : ℝ) (h0 : 0 ≤ T) (h1 : T < τ ω) =>
    Ito.continuousOn_fwdMap_time' (R.blow ω).cont h0 ((R.blow ω).live T h0 h1)
  have h1 := R.kill_at (f := fun W s => (fwdMap W s u).re) (fun s => Measurable.ite (R.hull_meas u s) measurable_const
    (Complex.measurable_re.comp (R.map_meas s))) (fun ω T h0 h1 => Complex.continuous_re.comp_continuousOn (hc ω T h0 h1)) t
  have h2 := R.kill_at (f := fun W s => (fwdMap W s u).im) (fun s => Measurable.ite (R.hull_meas u s) measurable_const
    (Complex.measurable_im.comp (R.map_meas s))) (fun ω T h0 h1 => Complex.continuous_im.comp_continuousOn (hc ω T h0 h1)) t
  convert Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2) using 1
  funext ω
  exact (Complex.eta _).symm

theorem dl_at (t : ℝ≥0) : Measurable[(R.sg_stop t).measurableSpace] fun ω =>
    dl (a ω).realDriver u (tm (a ω).realDriver u t) := by
  refine R.kill_at (f := fun W s => dl W u s) (fun s => ?_) (fun ω T h0 h1 t ht =>
    ((R.blow ω).dl_deriv' h0 h1 ht).continuousWithinAt) t
  have := Complex.measurable_im.comp (R.log_meas s)
  convert this using 1
  funext ω
  simp only [kill, dl, Function.comp_apply]
  split_ifs <;> simp

theorem rW_at (t : ℝ≥0) : Measurable[(R.sg_stop t).measurableSpace] fun ω => rW (a ω).realDriver u t :=
  ((Complex.measurable_arg.comp (R.z_at t)).const_mul 2).sub (R.dl_at t)

/-- **The stopped filtration.** -/
def Fil : Filtration ℝ≥0 mΩ where
  seq t := (R.sg_stop t).measurableSpace
  mono' s t hst := (R.sg_stop s).measurableSpace_mono (R.sg_stop t) fun ω => WithTop.coe_le_coe.2 (R.sg_mono ω hst)
  le' t := (R.sg_stop t).measurableSpace_le

end Rig0

namespace Rig

variable (R : Rig K w u P G a b τ h)
include R

theorem an_at (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable[(R.sg_stop t).measurableSpace] fun ω =>
    an (a ω).realDriver (mrk (a ω).toDrive s i) u (tm (a ω).realDriver u t) := by
  have h1 := R.cont_at (X := fun t ω => (a ω).V s i t) (R.adV s i) (fun ω => (R.chord ω).cont s i) t
  have h2 := R.cont_at (X := fun t ω => (a ω).W t) R.adW R.cW t
  exact ((Complex.measurable_arg.comp ((R.z_at t).sub (Complex.measurable_ofReal.comp (h1.sub h2)))).const_mul 2).sub
    (R.dl_at t)

theorem rV_at (nR nL i : ℕ) (t : ℝ≥0) : Measurable[(R.sg_stop t).measurableSpace] fun ω =>
    radV (a ω).toDrive nR nL u i t := by
  unfold radV
  split_ifs
  · exact R.an_at _ _ t
  · exact measurable_const.sub (R.dl_at t)
  · exact (R.an_at _ _ t).add_const _
  · exact measurable_const

/-- The radial path. -/
theorem rad_adapted (t : ℝ≥0) : Measurable[R.Fil t] fun ω => (rad (a ω).toDrive w u).past t := by
  have hm : ∀ s : ℝ≥0, (R.sg_stop (min t s)).measurableSpace ≤ (R.Fil t) := fun s => R.Fil.mono (min_le_left t s)
  exact past_meas (m := R.Fil t) t _ (fun s => (R.rW_at (min t s)).mono (hm s) le_rfl)
    (fun i s => (R.rV_at _ _ i (min t s)).mono (hm s) le_rfl) fun _ => rfl

end Rig

end IGBlueprint.Lib.N33_1Fin
