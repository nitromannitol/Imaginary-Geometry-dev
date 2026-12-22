import IGBlueprint.Lib.N33_1FinIRig
import IGBlueprint.Lib.N33_1FinIHit
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N2_2Meas
import InteractingSLE.Spec.Coupling.WholeField2Kernel

/-!
# Node 33.1: the experiment

`exists_rig`: a chordal coupling of the word with weightless marks at the root, whose trace visits `u`, gives a `Rig`: the
stages are changed on a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N16_1Fin

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The properties of a sample. -/
structure Smp (K : ℝ) (w : Word) (u : ℂ) (a : Stage) (b : ℝ≥0 → ℝ) : Prop where
  nice : Nice a
  chord : Chord K w a.toDrive b
  off : ∀ s i, ((seeded w).atSide s).length ≤ i → a.V s i = fun _ => 0
  hit : pt u ∈ a.path.trace

theorem adapt_fix {Ω : Type} {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : ∀ S : Set ℝ, MeasurableSet S → MeasurableSet (A ∩ f ⁻¹' S)) (c : ℝ) :
    Measurable fun ω => if ω ∈ A then f ω else c := fun S hS => by
  have e : (fun ω => if ω ∈ A then f ω else c) ⁻¹' S = (A ∩ f ⁻¹' S) ∪ (Aᶜ ∩ {_ω | c ∈ S}) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [e]
  exact (hf S hS).union (hA.compl.inter (MeasurableSet.const _))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
  {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The conditional characters at a finite stop.** -/
theorem char_stop (hC : SignedCoupling K (seeded w) P F X B h) (hs : ∀ᵐ ω ∂P, ∃ b, Smp K w u (X ω) b)
    (r : RecordedDrive (seeded w) X) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime (driveInfo P (seeded w) X r) fun ω => (σ ω : WithTop ℝ≥0)) (φ : HTest) :
    ∀ᵐ ω ∂P, Disjoint (tsupport φ) (fwdHull (X ω).realDriver (σ ω)) →
      P[fun ω => cis (h ω φ) | hσ.measurableSpace] ω =
        charGaussian (∫ z, chMean K w (X ω).toDrive (σ ω) z * φ z)
          (greenCov (H \ fwdHull (X ω).realDriver (σ ω)) φ φ) := by
  obtain ⟨-, ⟨-, -, -, r', hr'⟩, -⟩ := hC
  have h1 := (hr' (fun ω => (σ ω : WithTop ℝ≥0)) hσ (hs.mono fun ω ⟨b, hb⟩ => by
    show ((σ ω : ℝ≥0) : ℝ≥0∞) < (X ω).life
    rw [hb.nice.2.1]; exact ENNReal.coe_lt_top)).2 (fun ω => N2_2Integrand.uExt K (seeded w) X ω (σ ω))
    (fun ω => N2_2Integrand.uExt_spec K (seeded w) X ω (σ ω)) φ
  filter_upwards [h1, hs] with ω h2 ⟨b, hb⟩ hd
  have e : (fun ω => cis (h ω φ)) = fun ω => Complex.exp (Complex.I * (h ω φ : ℂ)) := by
    funext ω; unfold cis; rw [mul_comm]
  rw [e]
  refine (h2 hd).trans ?_
  have hW : Continuous (X ω).realDriver := hb.nice.2.2.1.comp continuous_real_toNNReal
  have hv := hb.chord.path
  have e1 : ∀ z, couplingMean K (fun s : ℝ => (X ω).W s.toNNReal) (σ ω) (N2_2Integrand.uExt K (seeded w) X ω (σ ω)) z * φ z =
      chMean K w (X ω).toDrive (σ ω) z * φ z := fun z => by
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hz' : z ∈ QuantumZipper.H \ fwdHull (X ω).realDriver (σ ω) := ⟨φ.tsupport_subset hz, disjoint_left.1 hd hz⟩
      have h3 := Ito.couplingMean_eq_meanHarmonic (κ := K) (ρL := (seeded w).ρL) (ρR := (seeded w).ρR)
        (fun i => sub_nonpos.2 (hv.2.2.2.2.2.2.2.1 (σ ω) ENNReal.coe_lt_top i))
        (fun i => sub_nonneg.2 (hv.2.2.2.2.2.2.2.2.1 (σ ω) ENNReal.coe_lt_top i))
        (N2_2Integrand.uExt_spec K (seeded w) X ω (σ ω)) (w := (X ω).realDriver) (t := σ ω) (z := z)
        (QuantumZipper.FwdHolo.mapsTo_fwdMap hW (σ ω).coe_nonneg hz')
      refine congrArg (· * φ z) (h3.trans ?_)
      rw [chMean, stMean, Real.toNNReal_coe]; rfl
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have e2 := WholeField.loewnerGreenEnergy_rpath_eq_zeroGFFTestCov (w := (X ω).W) (ζ := ⊤) hb.nice.2.2.1.continuousOn
    hb.nice.2.2.2 ENNReal.coe_lt_top φ hd
  have e3 : loewnerGreenEnergy (fun s : ℝ => (X ω).W s.toNNReal) (σ ω) φ =
      greenCov (H \ fwdHull (X ω).realDriver (σ ω)) φ φ := e2
  show Complex.exp (Complex.I * ((∫ z, couplingMean K (fun s : ℝ => (X ω).W s.toNNReal) (σ ω)
    (N2_2Integrand.uExt K (seeded w) X ω (σ ω)) z * φ z : ℝ) : ℂ) -
      (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => (X ω).W s.toNNReal) (σ ω) φ : ℝ) : ℂ)) = _
  simp only [e1, e3]
  unfold charGaussian
  congr 2
  push_cast; ring

/-- **The experiment.** -/
theorem exists_rig (hK : 0 < K) (hw : w.ordered) (hu : u ∈ H) (hC : SignedCoupling K (seeded w) P F X B h)
    (hs : ∀ᵐ ω ∂P, Smp K w u (X ω) (B · ω)) :
    ∃ (G : Filtration ℝ≥0 mΩ) (a : Ω → Stage) (b : Ω → ℝ≥0 → ℝ) (τ : Ω → ℝ),
      Rig K w u P G a b τ h ∧ ∀ᵐ ω ∂P, a ω = X ω := by
  have hP : IsProbabilityMeasure P := hC.1
  have r : RecordedDrive (seeded w) X := N2_2.recordedDrive_of_coupling hC
  obtain ⟨A, hAm, hA0, hAs⟩ : ∃ A : Set Ω, MeasurableSet A ∧ P Aᶜ = 0 ∧ ∀ ω ∈ A, Smp K w u (X ω) (B · ω) :=
    ⟨(toMeasurable P {ω | ¬ Smp K w u (X ω) (B · ω)})ᶜ, (measurableSet_toMeasurable _ _).compl,
      by rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hs,
      fun ω hω => by by_contra hn; exact hω (subset_toMeasurable P _ hn)⟩
  have hAe : ∀ᵐ ω ∂P, ω ∈ A := measure_eq_zero_iff_ae_notMem.1 hA0 |>.mono fun ω h => not_not.1 h
  obtain ⟨ω₀, hω₀⟩ := hAe.exists
  have hnull : ∀ S, MeasurableSet S → P S = 0 → MeasurableSet[driveInfo P (seeded w) X r 0] S := fun S hS h0 =>
    Ito.measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration r) (P := P) hS h0 0
  have hAG : ∀ t, MeasurableSet[driveInfo P (seeded w) X r t] A := fun t =>
    (driveInfo P (seeded w) X r).mono (zero_le (a := t)) _ (by
      have := (hnull _ hAm.compl hA0).compl; rwa [compl_compl] at this)
  let a : Ω → Stage := fun ω => if ω ∈ A then X ω else X ω₀
  let b : Ω → ℝ≥0 → ℝ := fun ω => if ω ∈ A then (B · ω) else (B · ω₀)
  have ha : ∀ ω, Smp K w u (a ω) (b ω) := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [a, b, ite_eq_left hω]; exact hAs ω hω
    · simp only [a, b, ite_eq_right hω]; exact hAs ω₀ hω₀
  have hae : ∀ᵐ ω ∂P, a ω = X ω := hAe.mono fun ω hω => ite_eq_left hω
  choose τ hτ hτu using fun ω => exists_blow (ha ω).nice hu (ha ω).hit
  have key : ∀ (t : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ), AdaptedBefore (driveInfo P (seeded w) X r) (fun ω => (X ω).life) Y →
      Measurable[driveInfo P (seeded w) X r t] fun ω => if ω ∈ A then Y t ω else Y t ω₀ := fun t Y hY => by
    refine adapt_fix (m := driveInfo P (seeded w) X r t) (hAG t) (fun S hS => ?_) _
    have h1 := (hAG t).inter (hY t S hS)
    convert h1 using 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    refine and_congr_right fun hω => ?_
    rw [(hAs ω hω).nice.2.1]
    exact ⟨fun h => ⟨ENNReal.coe_lt_top, h⟩, fun h => h.2⟩
  refine ⟨driveInfo P (seeded w) X r, a, b, τ, ⟨⟨hu, fun ω => (ha ω).nice, hτ, fun t => ?_⟩, hP, hw, hnull,
    fun ω => (ha ω).chord, hτu, fun s i t => ?_, hC.2.1.2.1, fun σ hσ φ => ?_, fun σ hσ => ?_⟩, hae⟩
  · have h1 := key t (fun t ω => (X ω).W t) (N2_2Integrand.adaptedBefore_drive r)
    convert h1 using 1
    funext ω; simp only [a]; split_ifs <;> rfl
  · by_cases hi : i < ((seeded w).atSide s).length
    · have h1 := key t (fun t ω => (X ω).V s i t) (by
        cases s
        · exact Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VL r ⟨i, hi⟩)
        · exact Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VR r ⟨i, hi⟩))
      convert h1 using 1
      funext ω; simp only [a]; split_ifs <;> rfl
    · have e : (fun ω => (a ω).V s i t) = fun _ => 0 := funext fun ω => congrFun ((ha ω).off s i (not_lt.1 hi)) t
      rw [e]; exact measurable_const
  · filter_upwards [char_stop hC (hs.mono fun ω h => ⟨_, h⟩) r σ hσ φ, hae] with ω h1 h2
    rw [h2]; exact h1
  · have h1 := (N2_2Integrand.atChordStop_of hC hK (N6_3.ordered_more hw) r (τ := fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) hσ
      (hs.mono fun ω h => by show ((σ ω : ℝ≥0) : ℝ≥0∞) < _; rw [h.nice.2.1]; exact ENNReal.coe_lt_top)).2.1
    obtain ⟨-, -, h₁, hm, hh, hg⟩ := h1
    refine ⟨h₁, hm, ?_, fun φ => ?_⟩
    · filter_upwards [hh, hae] with ω h2 h3
      rw [h3]; exact h2
    · filter_upwards [hg φ, hae] with ω h2 h3
      rw [h3]; exact h2

end IGBlueprint.Lib.N33_1Fin
