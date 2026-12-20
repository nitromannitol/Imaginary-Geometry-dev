import IGBlueprint.Lib.N4_1AmbientMeanSimultaneous
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Almost-sure integrability against each physical test yields
simultaneous local integrability by a countable compact exhaustion. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric
namespace IGBlueprint.Lib.N4_1

theorem exists_ambient_exhaustion_test (U : Window) (n : ℕ) :
    ∃ φ : Test U, ∀ z∈(exhaustK U n : Set ℂ), φ z=1 := by
  obtain ⟨K,hK,hsub,hKU⟩ := exists_compact_between (exhaustK U n).isCompact U.isOpen (exhaustK_subset U n)
  obtain ⟨f,hf,_,hs,hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_interior (exhaustK U n).isCompact.isClosed hsub
  have hts : tsupport f⊆K := by
    rw [tsupport,hs]
    exact closure_minimal interior_subset hK.isClosed
  let φ : Test U := ⟨f,hf,hK.of_isClosed_subset isClosed_closure hts,hts.trans hKU⟩
  exact ⟨φ,fun z hz => (hf1 z).1 hz⟩

theorem ambient_mean_local_integrability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {d : Ω → ℂ → ℝ}
    (hInt : ∀ φ : Test U, ∀ᵐ ω ∂P, Integrable (fun z => d ω z*φ z)) :
    ∀ᵐ ω ∂P, LocallyIntegrableOn (d ω) (points U) := by
  choose φ hφ using exists_ambient_exhaustion_test U
  filter_upwards [ae_all_iff.2 fun n => hInt (φ n)] with ω hw
  apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).2
  intro K hKU hK
  obtain ⟨n,hn⟩ := exists_exhaustK_superset U hK hKU
  refine ((hw n).integrableOn (s:=K)).congr_fun (fun z hz => ?_) hK.measurableSet
  change d ω z * φ n z = d ω z
  rw [hφ n z (hn hz),mul_one]

theorem ambient_mean_simultaneous_of_test_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {M N : Ω → Fld U} {d : Ω → ℂ → ℝ}
    (hInt : ∀ φ : Test U, ∀ᵐ ω ∂P, Integrable (fun z => d ω z*φ z))
    (hmean : ∀ j : CoordJ, ∀ᵐ ω ∂P,
      N ω (comb U j)-M ω (comb U j)=against (d ω) (comb U j)) :
    ∀ᵐ ω ∂P, (∀ φ : Test U, Integrable (fun z => d ω z*φ z)) ∧
      (∀ φ : Test U, N ω φ-M ω φ=against (d ω) φ) := by
  have hi := ambient_mean_local_integrability hInt
  filter_upwards [hi,ambient_mean_simultaneous hi hmean] with ω h hmean
  exact ⟨fun φ => integrable_mul_test_locW h φ,hmean⟩

end IGBlueprint.Lib.N4_1
