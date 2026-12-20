import IGBlueprint.Lib.N21_1DiskParamCanonical
import IGBlueprint.Lib.N21_1DiskTerminalRead
import IGBlueprint.Lib.N21_1KernelLimit
import IGBlueprint.Lib.N21_1ParamPredRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Radial laws on a fixed-length parameter space, extended by zero on
unordered parameters. -/
def paramRadialKernel (q μ : ℝ) (hq : 0<q) (N : ℕ) : Kernel (ParamWord N) Radial where
  toFun u := if (paramWord N u).ordered then radial q μ (paramWord N u) else 0
  measurable' := by
    obtain ⟨⟨L,hL,hEq⟩,_⟩ := radial_probKernelOn q μ hq
    have hm : Measurable (fun u : ParamWord N => L (paramWord N u)) := hL.comp (measurable_paramWord N)
    have he : (fun u : ParamWord N => if (paramWord N u).ordered then radial q μ (paramWord N u) else 0)=
        fun u => if (paramWord N u).ordered then L (paramWord N u) else 0 := by
      funext u
      by_cases hu : (paramWord N u).ordered
      · simpa only [if_pos hu] using (hEq hu).symm
      · simp [hu]
    rw [he]
    exact hm.ite (measurableSet_paramOrdered N) measurable_const

instance paramRadialKernel_finite (q μ : ℝ) (hq : 0<q) (N : ℕ) : IsFiniteKernel (paramRadialKernel q μ hq N) where
  exists_univ_le := by
    refine ⟨1,by simp,fun u => ?_⟩
    change (if (paramWord N u).ordered then radial q μ (paramWord N u) else 0) univ≤1
    by_cases hu : (paramWord N u).ordered
    · rw [if_pos hu]
      letI := (radial_probKernelOn q μ hq).2 _ hu
      simp
    · simp [hu]

set_option maxHeartbeats 3000000 in
/-- A single jointly Borel family of terminal test limits, valid in every
ordered-word radial experiment. -/
theorem exists_paramDiskTerminalRead_withLimit (q b : ℝ) (hq : 0<q) (N : ℕ) :
    ∃ J : DiskTest → ParamWord N × Radial → ℝ,(∀ φ,Measurable (J φ)) ∧
      (∀ (u : ParamWord N), (paramWord N u).ordered → ∀ φ : DiskTest,
        TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord N u))
          (fun n r => diskPredRead (paramWord N u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => J φ (u,r))) ∧
      ∀ (u : ParamWord N), (paramWord N u).ordered →
        ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
          RadialSDE q (b/Real.sqrt q) (paramWord N u) P F X B →
          P.map X=radial q (b/Real.sqrt q) (paramWord N u) →
          (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
          ∀ (φ : DiskTest) (I : Ω → ℝ),
            TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
              (diskIntegrand (paramWord N u).data.length X φ)) atTop I →
            (fun ω => J φ (u,X ω))=ᵐ[P] I := by
  let κ := paramRadialKernel q (b/Real.sqrt q) hq N
  let A (φ : DiskTest) (n : ℕ) (p : ParamWord N × Radial) :=
    diskPredRead (paramWord N p.1) q b Radial.life φ n (encodeRadial p.2)
  have hA (φ : DiskTest) (n : ℕ) : Measurable (A φ n) := by
    let f (p : ParamWord N × Radial) : (ParamWord N × RadialCode) × ℝ≥0∞ := ((p.1,encodeRadial p.2),p.2.life)
    have hf : Measurable f :=
      (measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd)).prodMk
        (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd)
    have hm := (measurable_paramDiskPredReadAt (N := N) q b φ n).comp hf
    exact hm
  have hConv (φ : DiskTest) (u : ParamWord N) : ∃ j : Radial → ℝ,
      TendstoInMeasure (κ u) (fun n r => A φ n (u,r)) atTop j := by
    by_cases hu : (paramWord N u).ordered
    · obtain ⟨Q,I,hQ,hL,hI,hG,hCouple,hAbs⟩ := exists_diskExperimentJoint (C := 0) (b := b) hq hu
      obtain ⟨j,hjm,hj,_⟩ := disk_terminal_read_limit hq hu hQ.radialSDE hL
        (fun p => decodeRadial_continuous p.2) φ (hI φ).2.2
      refine ⟨j,?_⟩
      change TendstoInMeasure (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0) _ _ _
      rw [if_pos hu]
      exact hj
    · refine ⟨0,?_⟩
      have h0 : κ u=0 := by simp [κ,paramRadialKernel,hu]
      rw [h0]
      intro ε hε
      simp
  choose J hJm hJ using fun φ => exists_measurable_kernel_limit κ (A φ) (hA φ) (hConv φ)
  refine ⟨J,hJm,?_,?_⟩
  · intro u hu φ
    obtain ⟨j,hj⟩ := hConv φ u
    have he := hJ φ u j hj
    have hκ : κ u=radial q (b/Real.sqrt q) (paramWord N u) := by simp [κ,paramRadialKernel,hu]
    rw [← hκ]
    exact hj.congr_right he.symm
  intro u hu Ω mΩ P F X B hs hL hc φ I hI
  obtain ⟨j,hjm,hj,hEq⟩ := disk_terminal_read_limit hq hu hs hL hc φ hI
  have hκ : κ u=radial q (b/Real.sqrt q) (paramWord N u) := by simp [κ,paramRadialKernel,hu]
  have h1 := hJ φ u j (by simpa only [hκ,A] using hj)
  rw [hκ,← hL] at h1
  have hp : (fun ω => J φ (u,X ω))=ᵐ[P] j ∘ X := ae_of_ae_map hs.2.1.aemeasurable h1
  exact hp.trans hEq

set_option maxHeartbeats 3000000 in
/-- A single jointly Borel family of terminal test limits, valid in every
ordered-word radial experiment. -/
theorem exists_paramDiskTerminalRead (q b : ℝ) (hq : 0<q) (N : ℕ) :
    ∃ J : DiskTest → ParamWord N × Radial → ℝ,(∀ φ,Measurable (J φ)) ∧
      ∀ (u : ParamWord N), (paramWord N u).ordered →
        ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
          RadialSDE q (b/Real.sqrt q) (paramWord N u) P F X B →
          P.map X=radial q (b/Real.sqrt q) (paramWord N u) →
          (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
          ∀ (φ : DiskTest) (I : Ω → ℝ),
            TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
              (diskIntegrand (paramWord N u).data.length X φ)) atTop I →
            (fun ω => J φ (u,X ω))=ᵐ[P] I := by
  obtain ⟨J,hJm,_,hJ⟩ := exists_paramDiskTerminalRead_withLimit q b hq N
  exact ⟨J,hJm,hJ⟩

end IGBlueprint.Lib.N21_1Pair
