import IGBlueprint.Lib.N21_1RestartMeanSum
import IGBlueprint.Lib.N21_1DiskTestCont

/-!
# Node 21.1, Fact 6: one countable family of tests for all records

* `winTest`: a countable family of tests of the old disk.
* `exists_pull_approx`: the test of the old disk which a recharted field sees is, for every record,
  a limit of tests of the family supported in the active component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartMean

open LQGMetric
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.RadSew (contW radialDomain_subset_D)
open IGBlueprint.Lib.N2_3R (incl)
open SupercriticalConformalCovariance

theorem incl_apply {V U : Window} (h : V ≤ U) (φ : Test V) (z : ℂ) : incl V U φ z = φ z := by
  simp [incl, TestFunction.monoCLM_apply, h]

/-- Countably many windows which fit between every compact set and every open set around it. -/
theorem exists_countable_windows : ∃ V : Finset ℕ → Window, ∀ (K : Set ℂ) (U : Window),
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

/-- The windows of `exists_countable_windows`. -/
def stdWin : Finset ℕ → Window := Classical.choose exists_countable_windows

/-- The countable family of tests of the old disk. -/
def winTest (i : Finset ℕ × CoordJ) : DiskTest := incl (stdWin i.1) dWin (comb (stdWin i.1) i.2)

/-- Every test of a window inside the disk is a limit of tests of that window in the family. -/
theorem exists_winTest_tendsto {U : Window} (hU : U ≤ dWin) (ψ : Test U) :
    ∃ (i : ℕ → Finset ℕ × CoordJ) (χ : ℕ → Test U), (∀ j, winTest (i j) = incl U dWin (χ j)) ∧
      Tendsto χ atTop (𝓝 ψ) := by
  obtain ⟨S, hKS, hSU⟩ := Classical.choose_spec exists_countable_windows (tsupport ψ) U
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  let ψ' : Test (stdWin S) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hKS⟩
  obtain ⟨c, hc⟩ := exists_comb_tendsto (stdWin S) ψ'
  have hSU' : stdWin S ≤ U := hSU
  refine ⟨fun j => (S, c j), fun j => incl (stdWin S) U (comb (stdWin S) (c j)), fun j => ?_, ?_⟩
  · ext z
    unfold winTest
    rw [incl_apply (hSU'.trans hU), incl_apply hU, incl_apply hSU']
  · have he : incl (stdWin S) U ψ' = ψ := by
      ext z
      rw [incl_apply hSU']
      rfl
    have h := ((incl (stdWin S) U).continuous.tendsto ψ').comp hc
    rw [he] at h
    exact h

/-- Two tests of the disk with the same integrals against every function agree. -/
theorem test_ext_of_integral {U : Window} {φ ψ : Test U}
    (h : ∀ a : ℂ → ℝ, ∫ z, a z * φ z = ∫ z, a z * ψ z) : φ = ψ := by
  have hd : Continuous fun z => φ z - ψ z := φ.continuous.sub ψ.continuous
  have hi (χ : Test U) : Integrable fun z => (φ z - ψ z) * χ z :=
    (hd.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
  have h0 : ∫ z, (φ z - ψ z) * (φ z - ψ z) = 0 := by
    have he : (fun z => (φ z - ψ z) * (φ z - ψ z)) =
        fun z => (φ z - ψ z) * φ z - (φ z - ψ z) * ψ z := funext fun z => by ring
    rw [he, integral_sub (hi φ) (hi ψ), h, sub_self]
  have hint : Integrable fun z => (φ z - ψ z) * (φ z - ψ z) := by
    refine ((hi φ).sub (hi ψ)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (φ z - ψ z)) hint).1 h0
  have hz' := (Continuous.ae_eq_iff_eq volume (hd.mul hd) continuous_const).1 hz
  ext z
  have := congrFun hz' z
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- **The test seen by the recharted field.** For every record it lies in the active component, its
push is the original test, and it is a limit of tests of the countable family. -/
theorem exists_pull_approx (z : Rec) (φ : DiskTest) : ∃ ψ : Test (recDom z),
    recPush z ψ = φ ∧
    (∀ h : DiskField, pullAdd dWin (radialInv (recW z) z.1) (fun _ => 0) h φ = h (incl (recDom z) dWin ψ)) ∧
    ∃ (i : ℕ → Finset ℕ × CoordJ) (χ : ℕ → Test (recDom z)),
      (∀ j, winTest (i j) = incl (recDom z) dWin (χ j)) ∧ Tendsto χ atTop (𝓝 ψ) := by
  have hW := contW (continuous_recW z) z.1
  have hbij := RadGen.bijOn_radialInv hW
  have hD : points dWin = D := points_diskWin
  obtain ⟨Q, hQs, hQe, hQi, -⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := dWin)
    (f := radialInv (recW z) z.1) (b := fun _ => 0) (hD ▸ radialInv_differentiableOn hW)
    (hD ▸ hbij.injOn) (hD ▸ fun w hw => radialDomain_subset_D (hbij.mapsTo hw)) continuousOn_const
  have hsup : tsupport (Q φ : ℂ → ℝ) ⊆ (recDom z : Set ℂ) := by
    refine (hQs φ).trans ?_
    rw [hD]
    exact hbij.mapsTo.image_subset
  let ψ : Test (recDom z) := ⟨Q φ, (Q φ).contDiff, (Q φ).hasCompactSupport, hsup⟩
  have hψ : incl (recDom z) dWin ψ = Q φ := by
    ext w
    rw [incl_apply (recDom_le z)]
    rfl
  refine ⟨ψ, test_ext_of_integral fun a => ?_, fun h => ?_, exists_winTest_tendsto (recDom_le z) ψ⟩
  · refine (ZBConformal.integral_mul_confPushTest (recMap_conformal z) ψ a).trans ?_
    refine (hQi (fun w => a (radialMap (recW z) z.1 w)) φ).trans ?_
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ D
    · simp only [(RadGen.invOn_radial hW).1 hw]
    · dsimp only
      rw [show φ w = 0 from φ.zero_on_compl (show w ∉ points dWin from hD ▸ hw), mul_zero, mul_zero]
  · rw [hQe, hψ]
    simp

end IGBlueprint.Lib.N21_1RestartMean
