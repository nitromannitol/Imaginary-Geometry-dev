import IGBlueprint.Lib.N21_1DiskDensity
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper QuantumZipper.K3 LQGMetric

/-- Smooth cutoffs compactly supported in an arbitrary open subdomain,
with value one eventually on every compact subset. -/
theorem exists_disk_cutoffs (U : Window) : ∃ χ : ℕ → Test U,
    (∀ n z,χ n z∈Icc 0 1) ∧ ∀ K : Set ℂ,IsCompact K → K⊆U →
      ∀ᶠ n in atTop,EqOn (χ n) 1 K := by
  have hex (n : ℕ) : ∃ χ : Test U,(∀ z,χ z∈Icc 0 1) ∧ EqOn χ 1 (exhaustK U n) := by
    obtain ⟨W,hWo,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure
      (exhaustK U n).isCompact U.isOpen (exhaustK_subset U n)
    obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤:ℕ∞))
      hWo (exhaustK U n).isCompact.isClosed hKW
    have hts : tsupport χ=closure W := by rw [tsupport,hχsupp]
    refine ⟨⟨χ,hχ,by rwa [HasCompactSupport,hts],by rwa [hts]⟩,fun z => hχrange ⟨z,rfl⟩,?_⟩
    exact fun z hz => (hχone z).1 hz
  choose χ hχ hOne using hex
  refine ⟨χ,hχ,fun K hK hKU => ?_⟩
  obtain ⟨n,hn⟩ := exists_exhaustK_superset U hK hKU
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hOne m).mono (hn.trans (exhaustK_mono U hm))

/-- Multiplying any ambient disk test by a smooth cutoff gives a valid
test in the active subdomain. -/
def diskCutTest {U : Window} (χ : Test U) (φ : DiskTest) : Test U :=
  ⟨fun z => χ z*φ z,χ.contDiff.mul φ.contDiff,χ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans χ.tsupport_subset⟩

/-- The same test viewed in the original ambient disk. -/
def diskCutTestAmbient {U : Window} (hUD : (U:Set ℂ)⊆D) (χ : Test U) (φ : DiskTest) : DiskTest :=
  ⟨diskCutTest χ φ,(diskCutTest χ φ).contDiff,(diskCutTest χ φ).hasCompactSupport,
    by change tsupport (diskCutTest χ φ)⊆points dWin;rw [points_diskWin];exact (diskCutTest χ φ).tsupport_subset.trans hUD⟩

/-- A nonnegative smooth disk test majorizes the absolute value of any
given disk test. -/
theorem exists_disk_test_envelope (φ : DiskTest) : ∃ ψ : DiskTest,∀ z, |φ z|≤ψ z := by
  obtain ⟨χ,hχ,hOne⟩ := exists_disk_cutoffs dWin
  obtain ⟨n,hn⟩ := (hOne (tsupport φ) φ.hasCompactSupport.isCompact φ.tsupport_subset).exists
  obtain ⟨M,hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let M' := max M 0
  let ψ : DiskTest := ⟨fun z => M'*χ n z,contDiff_const.mul (χ n).contDiff,
    (χ n).hasCompactSupport.mul_left,tsupport_mul_subset_right.trans (χ n).tsupport_subset⟩
  refine ⟨ψ,fun z => ?_⟩
  change |φ z|≤M'*χ n z
  by_cases hz : z∈tsupport φ
  · rw [hn hz,Pi.one_apply,mul_one,← Real.norm_eq_abs]
    exact (hM z).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
    exact mul_nonneg (le_max_right _ _) (hχ n z).1

end IGBlueprint.Lib.N21_1Pair
