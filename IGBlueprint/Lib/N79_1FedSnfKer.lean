import IGBlueprint.Lib.RepDiskGrid
import IGBlueprint.Lib.N21_1PartsLive
import IGBlueprint.Lib.N24_1FinThr
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N79_1FedSnfTop
import IGBlueprint.Lib.N79_1FedSndAsm
import IGBlueprint.Lib.N79_1FedSndRdy

/-!
# Second line of node 79.1: the kernels of two constants, and the start and the fresh contacts

`kernel_shift`: the coupling with the constant `C + u` is the coupling with the constant `C`, the field moved by `u`. `zeroAt_true`, `freshAt_true`: the parts `ZeroAt true`,
`FreshAt true` from `fore_small`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (RefLineAt EdgeAtS ZeroAt FreshAt refWordAt)
open IGBlueprint.Lib.N21_1Parts (DiskTerminal DiskKernelsBody termCov)

/-- The field of a disk pair moved by a constant. -/
def moveSnd (u : ℝ) (y : DiskPair) : DiskPair := (y.1, shift y.2 u)

theorem measurable_moveSnd (u : ℝ) : Measurable (moveSnd u) := measurable_fst.prodMk ((meas_shift u).comp measurable_snd)

theorem against_shift (a : CircleWord) (q C u : ℝ) (φ : DiskTest) : against (a.harmonic q (C + u)) φ = against (a.harmonic q C) φ + u * mass φ := by
  have h1 : Integrable fun z => a.harmonic q C z * φ z := by
    have hm : LocallyIntegrableOn (a.harmonic q C) (points dWin) := by
      rw [show points dWin = D by simp [points, dWin, win, RadGen.isOpen_D.interior_eq]]
      exact (N24_2Fin.harmonic_word a q C).continuousOn.locallyIntegrableOn RadGen.isOpen_D.measurableSet
    exact N4_1.integrable_mul_test_locW hm φ
  have h2 : Integrable fun z => u * φ z := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul u
  have e : (fun z => a.harmonic q (C + u) z * φ z) = fun z => a.harmonic q C z * φ z + u * φ z := funext fun z => by unfold CircleWord.harmonic; ring
  unfold against mass
  rw [e, integral_add h1 h2, integral_const_mul]

/-- The terminal law of a word, the field moved. -/
theorem terminal_shift {q b C : ℝ} {a : CircleWord} {P : Measure DiskPair} (hP : DiskTerminal q b C a P) (u : ℝ) : DiskTerminal q b (C + u) a (P.map (moveSnd u)) := by
  refine ⟨?_, fun φ => ?_⟩
  · rw [Measure.map_map measurable_fst (measurable_moveSnd u)]; exact hP.1
  · obtain ⟨J, hJ, h⟩ := hP.2 φ
    refine ⟨J, hJ, fun A hA => ?_⟩
    have hm : Measurable fun x : DiskPair => cis (x.2 φ) := by
      have : Continuous cis := by unfold cis; fun_prop
      exact this.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    rw [setIntegral_map (measurable_fst hA) hm.aestronglyMeasurable (measurable_moveSnd u).aemeasurable]
    have e1 : (fun x : DiskPair => cis ((moveSnd u x).2 φ)) = fun x => cis (u * mass φ) * cis (x.2 φ) := funext fun x => by
      show cis (shift x.2 u φ) = _
      rw [N25_2Pin.shift_apply]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : ∀ r : Radial, charGaussian (against (a.harmonic q (C + u)) φ - J r) (termCov r φ) =
        cis (u * mass φ) * charGaussian (against (a.harmonic q C) φ - J r) (termCov r φ) := fun r => by
      rw [against_shift]; unfold charGaussian cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [e2]
    rw [e1, integral_const_mul, integral_const_mul]
    exact congrArg _ (h A hA)

/-- **The kernels of two constants.** -/
theorem kernel_shift {q b C u : ℝ} (hq : 0 < q) {L L' : CircleWord → Measure DiskPair} (hL : DiskKernelsBody q b C L) (hL' : DiskKernelsBody q b (C + u) L')
    {a : CircleWord} (ha : a.legal) : L' a = (L a).map (moveSnd u) := by
  have hk := N24_1Fin.not_killed_of_legal ha
  obtain ⟨P, hP⟩ := N21_1Parts.exists_diskTerminal (b := b) (C := C) hq ha.1 hk
  have e1 : L a = P := RepDisk.data_unique hq ha.1 hk (RepDisk.data_of_kernels hL ha.1) (RepDisk.data_of_terminal hq ha.1 hk hP)
  rw [e1]
  exact RepDisk.data_unique hq ha.1 hk (RepDisk.data_of_kernels hL' ha.1) (RepDisk.data_of_terminal hq ha.1 hk (terminal_shift hP u))

/-- A kernel for every constant. -/
theorem exists_kernel {q : ℝ} (hq : 0 < q) (b C : ℝ) : ∃ L, DiskKernelsBody q b C L := N21_1Pair.exists_diskKernels_all q b C hq

/-- **An almost sure property of the coupling with the constant `C + u`, read in the coupling with the constant `C`.** -/
theorem ae_shift {q b C u : ℝ} (hq : 0 < q) {L : CircleWord → Measure DiskPair} (hL : DiskKernelsBody q b C L) {a : CircleWord} (ha : a.legal) {P : DiskPair → Prop}
    (h : ∀ L', DiskKernelsBody q b (C + u) L' → ∀ᵐ y ∂L' a, P y) : ∀ᵐ y ∂L a, P (y.1, shift y.2 u) := by
  obtain ⟨L', hL'⟩ := exists_kernel hq b (C + u)
  have h1 := h L' hL'
  rw [kernel_shift hq hL hL' ha] at h1
  exact ae_of_ae_map (measurable_moveSnd u).aemeasurable h1

/-- `fore_small` in the frame `InRefsAt true`. -/
theorem small_refs (ρ : ℝ) (hρ : 0 < ρ) : N79_1FedSnd.InRefsAt true fun p I _ h A => ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → (t = 0 ∨ Fresh A t) → EdgeAtS true p I h A t ρ := by
  intro p I hp hI hs ht x hx L hL
  have hmid : x < mid I x ∧ mid I x < I.modulus := by unfold mid; constructor <;> linarith [hx.2]
  have h1 := ae_shift (u := p.d) hp.1.1 hL (fore_legal hp hI hs ht) fun L' hL' => fore_small p I hp hI hs ht hx hmid.1 hmid.2 hρ L' hL'
  filter_upwards [h1] with y hy A hA h hh t htt hb hf
  exact hy A hA.2.2.2.2.2.2.2 h (by rw [shift_neg]; exact hh) t htt hb (hf.imp_right Or.inl)

/-- **`ZeroAt true`.** -/
theorem zeroAt_true : ZeroAt true := fun ρ hρ p I hp hI hs ht x hx L hL =>
  (small_refs ρ hρ p I hp hI hs ht x hx L hL).mono fun _ hy A hA h hh hb => hy A hA h hh 0 ⟨le_rfl, zero_lt_one⟩ hb (Or.inl rfl)

/-- **`FreshAt true`.** -/
theorem freshAt_true : FreshAt true := fun ρ hρ p I hp hI hs ht x hx L hL =>
  (small_refs ρ hρ p I hp hI hs ht x hx L hL).mono fun _ hy A hA h hh t htt hb hf => hy A hA h hh t ⟨htt.1.le, htt.2⟩ hb (Or.inr hf)

end IGBlueprint.Lib.N79_1FedSnf
