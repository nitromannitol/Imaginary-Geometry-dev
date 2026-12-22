import IGBlueprint.Lib.N21_1DiskPoissonHarm
import IGBlueprint.Lib.N21_1DiskTestCont
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 21.1, Fact 4: countably many tests for all open subsets of the disk

* `tst`: a countable family of tests of the disk.
* `eq_of_tst`: two continuous functions of the tests of an open subset of the disk agree when they
  agree on the members of the family supported there.
* `dirCLM`: the frozen Dirichlet test `dirTest` depends continuously on the test.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Sealed

open QuantumZipper LQGMetric MarkovZB MarkovHarm
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_3R (incl)

theorem coe_incl {V U : Window} (h : V ≤ U) (φ : Test V) : (incl V U φ : ℂ → ℝ) = φ := by
  funext z
  simp [incl, TestFunction.monoCLM_apply, h]

/-- Countably many windows which fit between every compact set and every open set around it. -/
theorem exists_windows : ∃ V : Finset ℕ → Window, ∀ (K : Set ℂ) (U : Window),
    IsCompact K → K ⊆ U → ∃ S, K ⊆ V S ∧ V S ≤ U := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  obtain ⟨B₀, hB₀, -⟩ := hb.exists_subset_of_mem_open (mem_univ (0:ℂ)) isOpen_univ
  obtain ⟨f, hf⟩ := (TopologicalSpace.countable_countableBasis ℂ).exists_eq_range ⟨B₀, hB₀⟩
  have ho (n : ℕ) : IsOpen (f n) := hb.isOpen (hf ▸ mem_range_self n)
  refine ⟨fun S => ⟨⋃ i ∈ S, f i, isOpen_biUnion fun i _ => ho i⟩, fun K U hK hKU => ?_⟩
  have hx (x : K) : ∃ n, (x : ℂ) ∈ f n ∧ f n ⊆ U := by
    obtain ⟨B, hB, hxB, hBU⟩ := hb.exists_subset_of_mem_open (hKU x.2) U.isOpen
    rw [hf] at hB
    obtain ⟨n, rfl⟩ := hB
    exact ⟨n, hxB, hBU⟩
  choose n hn hnU using hx
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => f (n x)) (fun x => ho _)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hn _⟩
  refine ⟨T.image n, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT hx)
    exact mem_iUnion₂.2 ⟨n y, Finset.mem_image_of_mem n hy, hxy⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (show x ∈ ⋃ i ∈ T.image n, f i from hx)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hi
    exact hnU y hxi

/-- The windows of `exists_windows`. -/
def stdWin : Finset ℕ → Window := Classical.choose exists_windows

/-- The countable family of tests of the disk. -/
def tst (i : Finset ℕ × CoordJ) : DiskTest := incl (stdWin i.1) dWin (comb (stdWin i.1) i.2)

/-- The integer combinations of the generating tests are sequentially dense in every window. -/
theorem exists_comb_tendsto (U : Window) (φ : Test U) :
    ∃ c : ℕ → CoordJ, Tendsto (fun k => comb U (c k)) atTop (𝓝 φ) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT U φ hn
  have hψφ : iotaK U n ψ = φ := by ext; rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (show ψ ∈ closure (combSub U n : Set _) by
    rw [(dense_combSub U n).closure_eq]; trivial)
  choose c hc using hs
  refine ⟨c, ?_⟩
  simp_rw [hc]
  rw [← hψφ]
  exact ((iotaK U n).continuous.tendsto ψ).comp hlim

/-- Continuous functions of the tests of an open subset of the disk are determined by the members of
the countable family which are supported there. -/
theorem eq_of_tst {U : Window} (hU : U ≤ dWin) {f g : Test U → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ i χ, tst i = incl U dWin χ → f χ = g χ) (ψ : Test U) :
    f ψ = g ψ := by
  obtain ⟨S, hKS, hSU⟩ := Classical.choose_spec exists_windows (tsupport ψ) U
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  have hSU' : stdWin S ≤ U := hSU
  let ψ' : Test (stdWin S) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hKS⟩
  obtain ⟨c, hc⟩ := exists_comb_tendsto (stdWin S) ψ'
  have he : incl (stdWin S) U ψ' = ψ := by
    ext z
    rw [coe_incl hSU']
    rfl
  have hl := ((incl (stdWin S) U).continuous.tendsto ψ').comp hc
  rw [he] at hl
  refine tendsto_nhds_unique (((hf.tendsto ψ).comp hl).congr fun k => ?_) ((hg.tendsto ψ).comp hl)
  refine h (S, c k) _ ?_
  ext z
  unfold tst
  rw [coe_incl (hSU'.trans hU), coe_incl hU]
  exact (congrFun (coe_incl hSU' (comb (stdWin S) (c k))) z).symm

/-- A disk test supported in `U`, as a test of `U`. -/
theorem exists_incl {U : Window} (hU : U ≤ dWin) (φ : DiskTest) (hφ : tsupport φ ⊆ U) :
    ∃ ψ : Test U, incl U dWin ψ = φ :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, by ext z; rw [coe_incl hU]; rfl⟩

theorem tsupport_incl {U : Window} (hU : U ≤ dWin) (ψ : Test U) : tsupport (incl U dWin ψ) ⊆ U := by
  rw [coe_incl hU]; exact ψ.tsupport_subset

/-- The derivative in a fixed direction, on the test space. -/
def ldCLM (v : ℂ) : DiskTest →L[ℝ] DiskTest := TestFunction.lineDerivCLM ℝ v

theorem ldCLM_apply (v : ℂ) (φ : DiskTest) : (ldCLM v φ : ℂ → ℝ) = fun w => fderiv ℝ φ w v := by
  funext w
  unfold ldCLM
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]

/-- The normalized negative Laplacian as a continuous linear map of the test space. -/
def dirCLM : DiskTest →L[ℝ] DiskTest :=
  (-(2*π)⁻¹) • ((ldCLM 1).comp (ldCLM 1) + (ldCLM Complex.I).comp (ldCLM Complex.I))

theorem dirCLM_apply (φ : DiskTest) : dirCLM φ = dirTest φ := by
  have h2 (v z : ℂ) : ldCLM v (ldCLM v φ) z = d2 φ v z := by
    rw [ldCLM_apply, ldCLM_apply]
    rfl
  ext z
  rw [(disk_dirTest_spec φ).1]
  change -(2*π)⁻¹ * (ldCLM 1 (ldCLM 1 φ) z + ldCLM Complex.I (ldCLM Complex.I φ) z) = _
  rw [h2, h2, negLap]
  ring

/-- A harmonic function on the disk is weakly harmonic. -/
theorem against_dirTest_zero {f : ℂ → ℝ} (hf : Harmonic D f) (φ : DiskTest) :
    against f (dirTest φ) = 0 := by
  have hφ : tsupport φ ⊆ D := φ.tsupport_subset.trans points_diskWin.subset
  have hφ' : (φ:ℂ → ℝ) ∈ zeroSpace D := ⟨φ.contDiff, φ.hasCompactSupport, hφ⟩
  have h := HarmLoc.integral_mul_cmTest_of_harmonic RadGen.isOpen_D hf (zsTest hφ') hφ
  unfold against
  simp_rw [(disk_dirTest_spec φ).1, IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
  exact h

end IGBlueprint.Lib.N21_1Sealed
