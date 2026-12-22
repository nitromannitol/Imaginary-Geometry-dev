import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N40_2RepTurnA
import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N20_1Rotate

/-!
# Node 36.2, `RadStep`: the image of a disk kernel under a turn by any angle

`rot c d`: the field in the disk turned by the angle `-c`, plus the constant `d`. `kernel_image`: if a map `ψ` of radial paths takes the
radial law of the word `a` to the law of the word `b`, turns the driver by `θ`, and keeps the innovation and the life, and if the mean of
`b` is the turned mean of `a` plus `d`, then the disk kernel at `b` is the image of the disk kernel at `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Parts (DiskTerminal TerminalRead radSum termCov termRead)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem points_dWin : points dWin = D := N21_1Pair.points_diskWin

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_zero : cis 0 = 1 := by unfold cis; simp

theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by rw [← cis_add, add_neg_cancel, cis_zero]
theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by rw [mul_comm, cis_mul_neg]

theorem turn_mem (c : ℝ) {w : ℂ} (hw : w ∈ D) : cis c * w ∈ D := N20_1.mem_D_rotate c hw

theorem bij_turn (c : ℝ) : IsConformalBijection (fun w => cis c * w) (points dWin) (points dWin) := by
  rw [points_dWin]
  refine ⟨by fun_prop, fun w hw => turn_mem c hw, fun w _ w' _ h => ?_, fun z hz => ⟨cis (-c) * z, turn_mem _ hz, ?_⟩⟩
  · exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (cis_mul_neg c)) h
  · show cis c * (cis (-c) * z) = z
    rw [← mul_assoc, cis_mul_neg, one_mul]

/-- The turned field plus a constant. -/
def rot (c d : ℝ) (h : DiskField) : DiskField := pullAdd dWin (fun w => cis c * w) (fun _ => d) h

/-- The turned test. -/
def rt (c : ℝ) (φ : DiskTest) : DiskTest := confPushTest (bij_turn c) φ

theorem rot_apply (c d : ℝ) (h : DiskField) (φ : DiskTest) : rot c d h φ = h (rt c φ) + d * ∫ z, φ z := by
  unfold rot rt
  rw [N9_5Fin.pull_eq (bij_turn c) continuousOn_const, integral_const_mul]

theorem meas_rot (c d : ℝ) : Measurable (rot c d) := N9_5Fin.meas_pull (bij_turn c) continuousOn_const

theorem against_rt (c : ℝ) (f : ℂ → ℝ) (φ : DiskTest) : against f (rt c φ) = against (fun w => f (cis c * w)) φ :=
  SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (bij_turn c) φ f

theorem against_congr {f g : ℂ → ℝ} (h : ∀ w ∈ D, f w = g w) (φ : DiskTest) : against f φ = against g φ := by
  unfold against
  congr 1; funext w
  by_cases hw : w ∈ D
  · rw [h w hw]
  · have : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (points_dWin ▸ φ.tsupport_subset h')
    rw [this, mul_zero, mul_zero]

theorem green_rt (c : ℝ) (φ : DiskTest) : greenCov D (rt c φ) (rt c φ) = greenCov D φ φ := by
  have h := N21_1Pair.covariance_conformal_subdomain (O := dWin) (Q := dWin) (bij_turn c) subset_rfl (bij_turn c) φ φ
  rw [points_dWin] at h
  exact h

variable {q β C C' θ d : ℝ} {a b : CircleWord} {ψ : Radial → Radial}

/-- What a map of radial paths must keep. -/
structure Turns (q β θ : ℝ) (a b : CircleWord) (ψ : Radial → Radial) : Prop where
  meas : Measurable ψ
  law : radial q (β / Real.sqrt q) b = (radial q (β / Real.sqrt q) a).map ψ
  inn : ∀ r ∈ N21_3.Cset, ∀ t, (ψ r).innovation b q β t = r.innovation a q β t
  poi : ∀ r ∈ N21_3.Cset, ∀ t w, (ψ r).poisson t w = r.poisson t (cis (-θ) * w)
  life : ∀ r ∈ N21_3.Cset, (ψ r).life = r.life

theorem Turns.against (T : Turns q β θ a b ψ) {r : Radial} (hr : r ∈ N21_3.Cset) (t : ℝ≥0) (φ : DiskTest) :
    against ((ψ r).poisson t) φ = IGBlueprint.against (r.poisson t) (rt (-θ) φ) := by
  rw [against_rt]
  congr 1; funext w; exact T.poi r hr t w

theorem Turns.cov (T : Turns q β θ a b ψ) {r : Radial} (hr : r ∈ N21_3.Cset) (φ : DiskTest) : termCov (ψ r) φ = termCov r (rt (-θ) φ) := by
  unfold termCov
  simp only [T.against hr, T.life r hr, green_rt]

theorem Turns.sum (T : Turns q β θ a b ψ) {r : Radial} (hr : r ∈ N21_3.Cset) (φ : DiskTest) (n : ℕ) :
    radSum q β b Radial.life φ n (ψ r) = radSum q β a Radial.life (rt (-θ) φ) n r := by
  unfold radSum predictableSum
  simp only [T.against hr, T.life r hr, T.inn r hr]

/-- **The image of the disk kernel.** -/
theorem kernel_image (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hb : b.ordered) (hk' : ¬b.killed) (T : Turns q β θ a b ψ)
    (hh : ∀ w ∈ D, b.harmonic q C' w = a.harmonic q C (cis (-θ) * w) + d) :
    diskK q β C' b = (diskK q β C a).map fun x => (ψ x.1, rot (-θ) d x.2) := by
  obtain ⟨P, hP⟩ := N21_1Parts.exists_diskTerminal (b := β) (C := C) hq ha hk
  obtain ⟨Q, hQ⟩ := N21_1Parts.exists_diskTerminal (b := β) (C := C') hq hb hk'
  rw [RepDisk.diskK_eq_terminal hq ha hk hP]
  have hΦ : Measurable fun x : DiskPair => (ψ x.1, rot (-θ) d x.2) :=
    (T.meas.comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  refine RepDisk.diskK_eq_terminal hq hb hk' ⟨?_, fun φ => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, T.law, ← hP.1, Measure.map_map T.meas measurable_fst]; rfl
  obtain ⟨J, hJ, hJc⟩ := hP.2 (rt (-θ) φ)
  obtain ⟨J', hJ', -⟩ := hQ.2 φ
  have hc : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, r ∈ N21_3.Cset := RepDisk.ae_cont hq ha
  have hJJ : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, J' (ψ r) = J r := by
    have h3 : TendstoInMeasure (radial q (β / Real.sqrt q) a) (radSum q β a Radial.life (rt (-θ) φ)) atTop fun r => J' (ψ r) := by
      intro e he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ'.2 e he) (fun _ => zero_le) fun n => ?_
      rw [T.law]
      refine (measure_mono_ae ?_).trans (Measure.le_map_apply T.meas.aemeasurable _)
      filter_upwards [hc] with r hrc hr
      show _ ≤ edist (radSum q β b Radial.life φ n (ψ r)) _
      rw [T.sum hrc]; exact hr
    exact tendstoInMeasure_ae_unique h3 hJ.2
  have hm : against (b.harmonic q C') φ = against (a.harmonic q C) (rt (-θ) φ) + d * ∫ z, φ z := by
    rw [against_rt, against_congr hh]
    have h1 : Integrable fun z => a.harmonic q C (cis (-θ) * z) * φ z := by
      refine N21_2Fin.integrable_mul_test ?_ φ
      exact (N40_2Rep.contOn_harmonic a q C).comp (by fun_prop) fun w hw => (bij_turn (-θ)).2.mapsTo hw
    unfold against
    simp only [add_mul]
    rw [integral_add h1 ((N21_2Fin.integrable_test φ).const_mul _), integral_const_mul]
  refine ⟨J', hJ', fun A hA => ?_⟩
  rw [setIntegral_map (f := fun x : DiskPair => cis (x.2 φ)) (measurable_fst hA)
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable]
  have e1 : ∀ x : DiskPair, cis ((rot (-θ) d x.2) φ) = cis (x.2 (rt (-θ) φ)) * cis (d * ∫ z, φ z) := fun x => by
    rw [rot_apply, cis_add]
  simp only [e1]
  rw [integral_mul_const]
  have h1 := hJc (ψ ⁻¹' A) (T.meas hA)
  rw [show (fun x : DiskPair => (ψ x.1, rot (-θ) d x.2)) ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' (ψ ⁻¹' A) from rfl, h1,
    ← integral_mul_const]
  have h2 := N21_1Parts.ae_termRead (μ := β / Real.sqrt q) hq hb φ
  have hmr : Measurable fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r) := by
    have h4 := hJ'.1
    have h5 := N21_1Parts.measurable_termRead φ
    unfold charGaussian
    fun_prop
  rw [setIntegral_congr_ae (g := fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r)) hA
    (h2.mono fun r hr _ => by rw [hr.1])]
  rw [T.law, setIntegral_map hA hmr.aestronglyMeasurable T.meas.aemeasurable]
  refine setIntegral_congr_ae (T.meas hA) ?_
  rw [T.law] at h2
  filter_upwards [hJJ, ae_of_ae_map T.meas.aemeasurable h2, hc] with r hr hr2 hr3 _
  rw [hr2.1, hr, T.cov hr3, hm]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N36_2Fin.Rad
