import IGBlueprint.Lib.N64_2FinSlG
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N51_1FinTreLim
import IGBlueprint.Lib.N50_2FinRad

/-!
# Node 64.2, the step `MeasStep`: the radial path is measurable in the word, the target and the field

`meas_circ`, `meas_dc`: the word and the constant of the target. `radj`, `meas_radj`, `radj_eq`: the path as one function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (wm measurable_wm mean_eq_wm measurable_cons measurable_append measurable_map measurable_reverse measurable_sum_map measurable_atSide)

variable {Ω : Type} [MeasurableSpace Ω] {K : ℝ}

theorem meas_circleWord {w : Ω → ℝ} {l : Ω → List (ℝ × ℝ × ℤ)} (hw : Measurable w) (hl : Measurable l) :
    Measurable fun ω => (⟨w ω, l ω⟩ : CircleWord) := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (hw.prodMk hl)

theorem meas_circ_pair : Measurable fun a : CircleWord => (a.w, a.data) := Measurable.of_comap_le le_rfl

theorem meas_total (s : Side) : Measurable fun w : Word => w.total s := by
  have h1 : ∀ w : Word, w.total s = ((w.atSide s).map fun m => m.2).sum := fun w => Fin.sum_univ_fun_getElem (w.atSide s) fun m => m.2
  simp only [h1]
  exact measurable_sum_map (f := fun (_ : Word) (m : ℝ × ℝ) => m.2) (measurable_atSide measurable_id s) measurable_snd.snd

theorem meas_balance (K : ℝ) : Measurable fun w : Word => w.balance K :=
  ((measurable_const.sub (meas_total .left)).sub (meas_total .right))

/-- **The word of the target is measurable.** -/
theorem meas_circ (K : ℝ) : Measurable fun p : Word × ℂ => p.1.circular K p.2 := by
  have h0 : ∀ s : Side, Measurable fun p : Word × ℂ => ((0, 0) :: p.1.atSide s : Marks) := fun s =>
    measurable_cons measurable_const (measurable_atSide measurable_fst s)
  have hloc : Measurable fun q : (Word × ℂ) × (ℝ × ℝ) => 2 * (q.1.2 - (q.2.1 : ℂ)).arg :=
    (Complex.measurable_arg.comp (measurable_fst.snd.sub (Complex.measurable_ofReal.comp measurable_snd.fst))).const_mul 2
  have hr := measurable_map (f := fun (p : Word × ℂ) (m : ℝ × ℝ) => (2 * (p.2 - (m.1 : ℂ)).arg, m.2, (0 : ℤ))) (h0 .right)
    (hloc.prodMk (measurable_snd.snd.prodMk measurable_const))
  have hl := measurable_map (f := fun (p : Word × ℂ) (m : ℝ × ℝ) => (2 * (p.2 - (m.1 : ℂ)).arg + fullTurn, m.2, (0 : ℤ)))
    (measurable_reverse (h0 .left)) ((hloc.add_const _).prodMk (measurable_snd.snd.prodMk measurable_const))
  have hb : Measurable fun p : Word × ℂ => ([(fullTurn, p.1.balance K, 0)] : List (ℝ × ℝ × ℤ)) :=
    measurable_cons (measurable_const.prodMk (((meas_balance K).comp measurable_fst).prodMk measurable_const)) measurable_const
  have hw : Measurable fun p : Word × ℂ => 2 * (p.2 - ((0 : ℝ) : ℂ)).arg :=
    (Complex.measurable_arg.comp (measurable_snd.sub_const _)).const_mul 2
  exact meas_circleWord hw (measurable_append (measurable_append hr hb) hl)

/-- The constant of the disc at `0`. -/
theorem meas_harm (K : ℝ) : Measurable fun a : CircleWord => a.harmonic K 0 0 := by
  have h1 : ∀ (a : CircleWord) (f : ℝ × ℝ × ℤ → ℝ), ∑ i : a.Idx, f (a.data.get i) = (a.data.map f).sum := fun a f =>
    Fin.sum_univ_fun_getElem a.data f
  have hd : Measurable fun a : CircleWord => a.data := measurable_snd.comp meas_circ_pair
  have hw : Measurable fun a : CircleWord => a.w := measurable_fst.comp meas_circ_pair
  have e : (fun a : CircleWord => a.harmonic K 0 0) = fun a => 0 - (a.w + (a.data.map fun m => m.2.1 * m.1).sum / 2) / Real.sqrt K := by
    funext a
    rw [← h1 a fun m => m.2.1 * m.1]
    unfold CircleWord.harmonic
    simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero, Finset.sum_const_zero]
    rfl
  rw [e]
  have hs := measurable_sum_map (f := fun (_ : CircleWord) (m : ℝ × ℝ × ℤ) => m.2.1 * m.1) hd
    (measurable_snd.snd.fst.mul measurable_snd.fst)
  exact measurable_const.sub ((hw.add (hs.div_const 2)).div_const _)

/-- The constant of the target, by the formula of the mean. -/
def dcm (K : ℝ) (p : Word × ℂ) : ℝ := wm K p.1 p.2 - chi K * (π / 2) - (p.1.circular K p.2).harmonic K 0 0

theorem meas_dcm (K : ℝ) : Measurable (dcm K) := ((measurable_wm K).sub_const _).sub ((meas_harm K).comp (meas_circ K))

theorem dcm_eq {w : Word} {q : ℂ} (hq : q ∈ H) : dcm K (w, q) = w.diskConstant K q := by
  unfold dcm Word.diskConstant
  rw [mean_eq_wm K w hq]

/-- The radial path as one function. -/
def radj (K : ℝ) (p : (Word × ℂ) × HField) : Radial := IGBlueprint.jointDisk K 0 ((dcm K p.1, p.1.1.circular K p.1.2), N49_1Fin.dtf K (p.2, p.1.2))

theorem meas_radj (hK : 0 < K) : Measurable (radj K) :=
  (Lib.jointDisk_spec (K := K) (b := 0) hK).1.comp ((((meas_dcm K).comp measurable_fst).prodMk ((meas_circ K).comp measurable_fst)).prodMk
    ((N49_1Fin.meas_dtf K).comp (measurable_snd.prodMk measurable_fst.snd)))

theorem radj_eq {w : Word} {q : ℂ} (hq : q ∈ H) (g : HField) : radj K ((w, q), g) = radialTarget K w q g := by
  show IGBlueprint.jointDisk K 0 ((dcm K (w, q), w.circular K q), diskTargetField K (N49_1Fin.sn q) g) = _
  rw [dcm_eq hq, N49_1Fin.sn_eq hq]; rfl

end IGBlueprint.Lib.N64_2Fin
