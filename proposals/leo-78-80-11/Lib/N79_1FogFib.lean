import IGBlueprint.Lib.N79_1FogLaw
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N24_2FinProjB
import IGBlueprint.Lib.N24_2FinSurv
import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2DiskCovContinuity

/-!
# Node 79.1, second line: tests given the gap and the past hold on almost every gap

`Cg A s ν`: the field law `ν` has the characters of the zero boundary field on `A` plus `s`, for tests in `A`, and
is shifted on `A` like a free field. `cg_of_countable`: the countable family of tests is enough.
`JointAt`: these tests for the pair of a gap and a disk pair, given the gap and the past; `cond_joint`: they hold for the
conditional laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1RestartMean
open IGBlueprint.Lib.N2_3R (incl)

/-- The conditional law of the field over a surviving set `A` with the mean `s`. -/
def Cg (A : Set ℂ) (s : ℂ → ℝ) (ν : Measure DiskField) : Prop :=
  (∀ φ : DiskTest, tsupport φ ⊆ A → ∫ h, cis (h φ) ∂ν = charGaussian (against s φ) (greenCov A φ φ)) ∧
  ∀ φ ψ : DiskTest, tsupport ψ ⊆ A → ∫ h, cis (h (φ + dirTest ψ)) ∂ν = lc φ ψ * ∫ h, cis (h φ) ∂ν

theorem cg_of_countable {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ points dWin) {s : ℂ → ℝ} {M : DiskField}
    (hM : Represents M A s) {ν : Measure DiskField} [IsProbabilityMeasure ν]
    (h1 : ∀ i, tsupport (winTest i) ⊆ A →
      ∫ h, cis (h (winTest i)) ∂ν = charGaussian (against s (winTest i)) (greenCov A (winTest i) (winTest i)))
    (h2 : ∀ i j, tsupport (winTest j) ⊆ A →
      ∫ h, cis (h (winTest i + dirTest (winTest j))) ∂ν = lc (winTest i) (winTest j) * ∫ h, cis (h (winTest i)) ∂ν) :
    Cg A s ν := by
  refine ⟨fun φ hφ => ?_, (cc_of_countable hA hAD (μ' := ν) (fun _ _ => rfl) h2).2⟩
  let U : Window := ⟨A, hA⟩
  obtain ⟨ψ, rfl⟩ := N21_1Sealed.exists_incl (U := U) hAD φ hφ
  obtain ⟨i, χ, hi, hχ⟩ := exists_winTest_tendsto (U := U) hAD ψ
  have hsub : ∀ j, tsupport (winTest (i j)) ⊆ A := fun j => by
    rw [hi]; exact N21_1Sealed.tsupport_incl (U := U) hAD _
  have hl : Tendsto (fun j => winTest (i j)) atTop (𝓝 (incl U dWin ψ)) := by
    simp only [hi]
    exact ((incl U dWin).continuous.tendsto ψ).comp hχ
  have hAD' : A ⊆ D := by rw [points_diskWin] at hAD; exact hAD
  have e1 := N21_2.tendsto_disk_residual_covariance hA hAD' hl
  have e2 : Tendsto (fun j => against s (winTest (i j))) atTop (𝓝 (against s (incl U dWin ψ))) := by
    have h3 := (M.continuous.tendsto _).comp hl
    have h4 : ∀ χ : DiskTest, tsupport χ ⊆ A → M χ = against s χ := fun χ hχ => hM χ hχ
    rw [← h4 _ hφ]
    exact h3.congr fun j => h4 _ (hsub j)
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  exact tendsto_nhds_unique (tendsto_char hl)
    (((hc.tendsto _).comp (e2.prodMk_nhds e1)).congr fun j => (h1 _ (hsub j)).symm)

/-! ### Joint tests -/

/-- The observation: the gap and the past of the path. -/
def seen (t : ℝ≥0) (x : ℝ × DiskPair) : ℝ × RadialCode := (x.1, cod t x.2.1)

theorem measurable_seen (t : ℝ≥0) : Measurable (seen t) :=
  measurable_fst.prodMk ((measurable_cod t).comp measurable_snd.fst)

/-- The tests of the field at the time `t`, given the gap and the past. -/
structure JointAt (q C : ℝ) (a : ℝ → CircleWord) (μ : Measure (ℝ × DiskPair)) (t : ℝ≥0) : Prop where
  char : ∀ φ : DiskTest, ∀ᵐ x ∂μ, tsupport φ ⊆ x.2.1.dom t →
    condExp (readSigma μ (seen t)) μ (fun y => cis (y.2.2 φ)) x =
      charGaussian (against (x.2.1.survivorMean (a x.1) q 0 C t) φ) (greenCov (x.2.1.dom t) φ φ)
  shift : ShiftLaw μ (readSigma μ (seen t)) (fun x => x.2.2) (fun x => x.2.1.dom t)
  mean : ∀ᵐ x ∂μ, ∃ M : DiskField, Represents M (x.2.1.dom t) (x.2.1.survivorMean (a x.1) q 0 C t)

variable {q C : ℝ} {a : ℝ → CircleWord} {μ : Measure (ℝ × DiskPair)} {t : ℝ≥0}

instance : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
instance : Nonempty DiskField := ⟨0⟩

theorem dom_mem (hW : ∀ᵐ x ∂μ, x.2.1 ∈ N21_3.Cset ∧ x.2.1.life = ⊤) :
    ∀ᵐ x ∂μ, dm t (seen t x).2 = x.2.1.dom t := hW.mono fun _ h => dm_cod h.1 h.2 t

/-- **The conditional laws have the tests.** -/
theorem cond_joint [IsProbabilityMeasure μ] (hW : ∀ᵐ x ∂μ, x.2.1 ∈ N21_3.Cset ∧ x.2.1.life = ⊤)
    (h : JointAt q C a μ t) {K : Kernel (ℝ × RadialCode) DiskField} [IsMarkovKernel K]
    (hK : GivenL μ (seen t) (fun x => x.2.2) K) :
    ∀ᵐ x ∂μ, Cg (x.2.1.dom t) (x.2.1.survivorMean (a x.1) q 0 C t) (K (seen t x)) := by
  have hE : ∀ j, MeasurableSet {p : ℝ × RadialCode | tsupport (winTest j) ⊆ dm t p.2} := fun j =>
    (measurableSet_dm t (winTest j).hasCompactSupport).preimage measurable_snd
  have h1 := ae_all_iff.2 fun i => h.char (winTest i)
  have h1' := ae_all_iff.2 fun i => N22_1.condExp_readSigma_given_ae hK.given (measurable_cisf (winTest i))
    fun _ => (N22_1Fin.norm_cis _).le
  have h2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_of_ae_map (measurable_seen t).aemeasurable
    (ae_int_eq (measurable_seen t) rfl hK hK
    (measurable_cisf (winTest i + dirTest (winTest j)))
    (measurable_cisf (winTest i)) (fun _ => (N22_1Fin.norm_cis _).le)
    (fun _ => (N22_1Fin.norm_cis _).le) (k := lc (winTest i) (winTest j))
    (hE j) fun B hB hBE => h.shift _ _ _
      (mem_readSigma.2 ⟨measurable_seen t hB, B, hB, ae_of_all _ fun _ => Iff.rfl⟩)
      ((dom_mem (t := t) hW).mono fun x hx hxB => by
        show tsupport _ ⊆ x.2.1.dom t
        rw [← hx]; exact hBE hxB))
  filter_upwards [h1, h1', h2, dom_mem (t := t) hW, h.mean] with x e1 e2 e3 e4 ⟨M, hM⟩
  have hop : IsOpen (x.2.1.dom t) := e4 ▸ dm_open t _
  have hsb : x.2.1.dom t ⊆ points dWin := e4 ▸ dm_sub t _
  refine cg_of_countable hop hsb hM (fun i hi => ?_) fun i j hj => e3 i j (show _ ⊆ dm t (seen t x).2 from e4.symm ▸ hj)
  rw [← e1 i hi]
  exact (e2 i).symm

end IGBlueprint.Lib.N79_1Fog
