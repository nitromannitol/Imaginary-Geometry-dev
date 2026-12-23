import IGBlueprint.Lib.N21_2FinShift
import IGBlueprint.Lib.N21_1MeanPath
import IGBlueprint.Lib.N21_1Survivor
import IGBlueprint.Lib.N21_1Sealed

/-! # Node 21.2: the conditional mean in the disk, continuous in the time

The mean of the disk kernel at a stopping time is a value of one path of distributions which is
continuous in time and has the pathwise properties of 21.1 at all times. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {w v ρ : ℝ}

/-- The disk kernel at a word, with a mean which is continuous in time. -/
structure PathData (q b C : ℝ) (L : CircleWord → Measure DiskPair) (a : CircleWord)
    (M : Radial → ℝ≥0 → DiskField) : Prop where
  prob : IsProbabilityMeasure (L a)
  fst : (L a).map Prod.fst = radial q (b/Real.sqrt q) a
  cont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, ∀ φ : DiskTest, Continuous fun t => M r t φ
  means : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r.sealedMeans a q b C (M r)
  char : ∀ θ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past θ → ∀ φ : DiskTest,
    condExp (readSigma (L a) fun x : DiskPair => x.1.record a (θ x.1)) (L a) (fun x => cis (x.2 φ)) =ᵐ[L a]
      fun x => charGaussian (M x.1 (θ x.1) φ) (greenCov (x.1.residual (θ x.1)) φ φ)

theorem recip_alive (hρ : -2 < ρ) : ¬(CircleWord.reciprocal w v ρ).killed := by
  have key : ∀ x : ℝ, -2 < (CircleWord.reciprocal w v ρ).atGap x := fun x => by
    unfold CircleWord.atGap
    have : ∀ i : (CircleWord.reciprocal w v ρ).Idx, (CircleWord.reciprocal w v ρ).ρ i = ρ := fun i => by
      have hi : i = ⟨0, by simp [CircleWord.reciprocal]⟩ := by
        have := i.2
        simp only [CircleWord.reciprocal, List.length_singleton, Nat.lt_one_iff] at this
        exact Fin.ext this
      rw [hi]; rfl
    have hu : (Finset.univ : Finset (CircleWord.reciprocal w v ρ).Idx) = {⟨0, by simp [CircleWord.reciprocal]⟩} := by
      ext i
      have := i.2
      simp only [CircleWord.reciprocal, List.length_singleton, Nat.lt_one_iff] at this
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext this
    rw [hu, Finset.sum_singleton, this]
    split_ifs <;> linarith
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

theorem exists_pathData (hq : 0 < q) (hL : DiskKernels q b C L) (hρ : -2 < ρ)
    (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∃ M, PathData q b C L (CircleWord.reciprocal w v ρ) M := by
  obtain ⟨M, hM⟩ := exists_kernelData (L := L) (q := q) (b := b) (C := C) hL hρ hx
  obtain ⟨M', hM'⟩ := N21_1MeanPath.main q b C hq _ (recip_ordered (ρ := ρ) hx) (recip_alive hρ)
  have hs := N21_1Sealed.main q b C hq (N21_1Survivor.main q b C hq) _ (recip_ordered (ρ := ρ) hx)
    (recip_alive hρ) M' hM'
  have := hM.prob
  have hlife : ∀ᵐ r ∂radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ), r.life = ⊤ :=
    (ae_recip (q := q) (μ := b/Real.sqrt q) hρ hx).mono fun r h => h.1
  refine ⟨M', hM.prob, hM.fst, hM'.2.1, hs, fun θ hθ φ => ?_⟩
  refine ((hM.green θ hθ).2.2 φ).trans ?_
  have hres : (radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ)).restrict {r | (θ r : ℝ≥0∞) < r.life} =
      radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ) :=
    Measure.restrict_eq_self_of_ae_mem (hlife.mono fun r h => by
      show (θ r : ℝ≥0∞) < r.life
      rw [h]; exact ENNReal.coe_lt_top)
  have h1 := (hM.mart θ hθ).1 φ
  have h2 := hM'.2.2 θ hθ φ
  rw [hres, ← hM.fst] at h2
  have h3 : TendstoInMeasure (L (CircleWord.reciprocal w v ρ))
      (fun n (x : DiskPair) => N21_1Parts.radSum q b (CircleWord.reciprocal w v ρ) (fun r => θ r) φ n x.1) atTop
      (fun x => against ((CircleWord.reciprocal w v ρ).harmonic q C) φ - M' x.1 (θ x.1) φ) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 ε hε) (fun _ => zero_le)
      fun n => ?_
    exact Measure.le_map_apply (μ := L (CircleWord.reciprocal w v ρ)) (f := (Prod.fst : DiskPair → Radial))
      measurable_fst.aemeasurable {r | ε ≤ edist (N21_1Parts.radSum q b (CircleWord.reciprocal w v ρ)
        (fun r => θ r) φ n r) (against ((CircleWord.reciprocal w v ρ).harmonic q C) φ - M' r (θ r) φ)}
  have h4 := tendstoInMeasure_ae_unique h1 h3
  filter_upwards [h4] with x hx
  have : M x.1 (θ x.1) φ = M' x.1 (θ x.1) φ := by linarith
  rw [this]

theorem exists_pathData_of_legal (hq : 0 < q) (hL : DiskKernels q b C L) (hρ : -2 < ρ) {a : CircleWord}
    (ha : ∃ w v : ℝ, v + 2 * π - w ∈ Icc 0 (2 * π) ∧ a = CircleWord.reciprocal w v ρ) :
    ∃ M, PathData q b C L a M := by
  obtain ⟨w, v, hx, rfl⟩ := ha
  exact exists_pathData hq hL hρ hx

end IGBlueprint.Lib.N21_2Fin
