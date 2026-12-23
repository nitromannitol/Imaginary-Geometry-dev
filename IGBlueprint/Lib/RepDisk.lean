import IGBlueprint.Lib.RepJointKer
import IGBlueprint.Lib.RepDiskKernel
import IGBlueprint.Lib.RepDiskGrid
import IGBlueprint.Targets

/-!
# One jointly measurable choice of the radial path

`diskK q b C a` is determined by the clauses of 21.1 for each ordered word `a` (`diskK_eq_terminal`
at live words, `diskK_eq_killed` at killed ones), so it is Borel in the word and `(q, b, C)` together
(`probKernelOn_diskK`). The general lemma `RepJointKer.exists_joint_graph_decode` then gives one
jointly measurable choice of the radial path (`jointDiskExists`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RepDisk

/-- `S` chooses a radial path from the numbers, the circle word and the field, jointly measurably. -/
def JointDisk (S : (ℝ × ℝ × ℝ) × CircleWord × DiskField → Radial) : Prop :=
  Measurable S ∧ ∀ (q b C : ℝ) (a : CircleWord), 0 < q → a.ordered →
    (∃ F, DiskVersion q b C a F) → DiskVersion q b C a fun h => S ((q,b,C),a,h)

/-- One such choice. -/
def diskVersion' (q b C : ℝ) (a : CircleWord) (h : DiskField) : Radial :=
  Classical.epsilon JointDisk ((q,b,C),a,h)

def JointDiskExists : Prop := ∃ S, JointDisk S

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1Parts
open LQGMetric

theorem diskKernels_diskK {q b C : ℝ} (hq : 0 < q) : DiskKernels q b C (diskK q b C) :=
  Classical.epsilon_spec (p := DiskKernels q b C) (N21_1Final.n21_1 q b C hq).2

/-- At a live word the chosen kernel is the law with the terminal characters. -/
theorem diskK_eq_terminal {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬a.killed) {P : Measure DiskPair} (hP : DiskTerminal q b C a P) : diskK q b C a = P :=
  data_unique hq ha hk (data_of_kernels (diskKernels_diskK hq) ha) (data_of_terminal hq ha hk hP)

/-- Two couplings of a point mass with the same law are equal. -/
theorem coupling_dirac_unique {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {x₀ : X}
    {ν : Measure Y} {P P' : Measure (X × Y)} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : Coupling P (Measure.dirac x₀) ν) (h' : Coupling P' (Measure.dirac x₀) ν) : P = P' := by
  have key {Q : Measure (X × Y)} (hQ : Coupling Q (Measure.dirac x₀) ν) {A : Set X} {B : Set Y}
      (hA : MeasurableSet A) (hB : MeasurableSet B) : Q (A ×ˢ B) = if x₀ ∈ A then ν B else 0 := by
    have h1 (S : Set X) (hS : MeasurableSet S) : Q (Prod.fst ⁻¹' S) = Measure.dirac x₀ S := by
      rw [← hQ.1, Measure.map_apply measurable_fst hS]
    by_cases hx : x₀ ∈ A
    · rw [ite_eq_left hx, ← hQ.2, Measure.map_apply measurable_snd hB]
      refine measure_congr ?_
      have h0 : Q (Prod.fst ⁻¹' Aᶜ) = 0 := by
        rw [h1 _ hA.compl, Measure.dirac_apply' _ hA.compl]; simp [hx]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      have hz' : z.1 ∈ A := not_not.1 hz
      exact propext ⟨fun h => h.2, fun h => ⟨hz', h⟩⟩
    · rw [ite_eq_right hx]
      have h0 : Q (Prod.fst ⁻¹' A) = 0 := by rw [h1 _ hA, Measure.dirac_apply' _ hA]; simp [hx]
      exact measure_mono_null (fun z hz => hz.1) h0
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
  rintro _ ⟨A, hA, B, hB, rfl⟩
  rw [key h hA hB, key h' hA hB]

theorem isProbabilityMeasure_killed (a : CircleWord) (q C : ℝ) :
    IsProbabilityMeasure (killedDiskFiber a q C) := by
  have := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible
    (locallyIntegrable_diskHarmonic a q C)
  unfold killedDiskFiber
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const.prodMk measurable_id).aemeasurable).2 inferInstance

/-- At a killed word the chosen kernel is the explicit product law. -/
theorem diskK_eq_killed {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : a.killed) : diskK q b C a = killedDiskFiber a q C := by
  have h := diskKernels_diskK (b := b) (C := C) hq
  have := h.1.2 a ha
  have := isProbabilityMeasure_killed a q C
  have h1 := (h.2 a ha).1
  have h2 := killedDiskFiber_coupling (b := b) (C := C) hq ha hk
  rw [radial_eq_dirac_of_killed hq ha hk] at h1 h2
  exact coupling_dirac_unique h1 h2

/-- The killed fibers are Borel in the word and the numbers together. -/
theorem measurable_killedPar : Measurable fun x : Par => killedDiskFiber x.1 x.2.1 x.2.2.2 := by
  let ν := gffLaw dWin fun _ => (0:ℝ)
  have : IsProbabilityMeasure ν :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  have hr : Measurable fun x : Par => regular dWin (x.1.harmonic x.2.1 x.2.2.2) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have he : (fun x : Par => regular dWin (x.1.harmonic x.2.1 x.2.2.2) φ) =
        fun x : Par => against (x.1.harmonic x.2.1 x.2.2.2) φ :=
      funext fun x => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic _ _ _) φ
    rw [he]
    exact measurable_againstPar φ
  let f (p : Par × DiskField) : DiskPair :=
    (killedRadial p.1.1, p.2 + regular dWin (p.1.1.harmonic p.1.2.1 p.1.2.2.2))
  have hf : Measurable f := by
    refine (measurable_killedRadial.comp measurable_fst.fst).prodMk ?_
    exact measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  have he : (fun x : Par => killedDiskFiber x.1 x.2.1 x.2.2.2) =
      fun x => ν.map (fun h => f (x,h)) := by
    funext x
    rw [killedDiskFiber, diskGffLaw_eq_map_add (locallyIntegrable_diskHarmonic _ _ _)]
    exact Measure.map_map (measurable_const.prodMk measurable_id :
      Measurable fun h : DiskField => (killedRadial x.1,h)) (IGBlueprint.Lib.N25_2.measurable_add_fld _)
  rw [he]
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hF : (fun x : Par => (ν.map (fun h => f (x,h))) E) = fun x => ν (Prod.mk x ⁻¹' (f ⁻¹' E)) :=
    funext fun x => Measure.map_apply (hf.comp measurable_prodMk_left) hE
  rw [hF]
  exact measurable_measure_prodMk_left (hf hE)

/-- **The chosen disk kernel is Borel in the word and the three numbers together.** -/
theorem probKernelOn_diskK : ProbKernelOn {x : Par | 0 < x.2.1 ∧ x.1.ordered}
    fun x => diskK x.2.1 x.2.2.1 x.2.2.2 x.1 := by
  obtain ⟨L, hL, hLt⟩ := exists_diskPar
  refine ⟨⟨fun x => if x.1.killed then killedDiskFiber x.1 x.2.1 x.2.2.2 else L x,
    Measurable.ite (measurable_fst measurableSet_killed) measurable_killedPar hL, fun x hx => ?_⟩,
    fun x hx => (diskKernels_diskK hx.1).1.2 x.1 hx.2⟩
  by_cases hk : x.1.killed
  · simp only [hk, ite_true]
    exact (diskK_eq_killed hx.1 hx.2 hk).symm
  · simp only [hk, ite_false]
    exact (diskK_eq_terminal hx.1 hx.2 hk (hLt x ⟨hx.1, hx.2, hk⟩)).symm

/-- One jointly measurable function of the numbers, the circle word and the disk
field is a correct version for every ordered word that has one. -/
theorem jointDiskExists : JointDiskExists := by
  have hdec : ∀ x ∈ {x : Par | 0 < x.2.1 ∧ x.1.ordered},
      ∀ᵐ y ∂diskK x.2.1 x.2.2.1 x.2.2.2 x.1, decodeRadial (encodeRadial y.1) = y.1 := fun x hx => by
    have h := ae_cont (μ := x.2.2.1/Real.sqrt x.2.1) hx.1 hx.2
    rw [← ((diskKernels_diskK (b := x.2.2.1) (C := x.2.2.2) hx.1).2 x.1 hx.2).1.1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun y hy => decodeRadial_encode hy
  obtain ⟨S, hS, h⟩ := RepJointKer.exists_joint_graph_decode probKernelOn_diskK
    measurable_encodeRadial measurable_decodeRadial hdec
  have hm : Measurable fun x : (ℝ × ℝ × ℝ) × CircleWord × DiskField => S ((x.2.1, x.1), x.2.2) :=
    hS.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)
  exact ⟨fun x => S ((x.2.1, x.1), x.2.2), hm, fun q b C a hq ha hF =>
    ⟨hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
      h (a, (q, b, C)) ⟨hq, ha⟩ hF⟩⟩

/-! ### One choice -/

theorem jointDisk_diskVersion' :
    JointDisk fun x => diskVersion' x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 :=
  Classical.epsilon_spec jointDiskExists

/-- `diskVersion'` is jointly measurable in the numbers, the word and the field. -/
theorem measurable_diskVersion' : Measurable fun x : (ℝ × ℝ × ℝ) × CircleWord × DiskField =>
    diskVersion' x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := jointDisk_diskVersion'.1

/-- At a fixed ordered word that has a version, the joint choice is one. -/
theorem diskVersion_diskVersion' {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (h : ∃ F, DiskVersion q b C a F) : DiskVersion q b C a (diskVersion' q b C a) :=
  jointDisk_diskVersion'.2 q b C a hq ha h

/-- At such a word the joint choice and `diskVersion` agree for almost every field. -/
theorem diskVersion'_ae_eq {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (h : ∃ F, DiskVersion q b C a F) :
    ∀ᵐ x ∂diskK q b C a, diskVersion' q b C a x.2 = diskVersion q b C a x.2 := by
  filter_upwards [(diskVersion_diskVersion' hq ha h).2, (Classical.epsilon_spec h).2] with x h1 h2
  exact h1.trans h2.symm

end IGBlueprint.Lib.RepDisk
