import IGBlueprint.Lib.N29_2TestFamily
import LQGMetric.Field.StandardBorelDist

set_option autoImplicit false
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

private theorem measurableSet_testSupport_subset {Ω : Type} [MeasurableSpace Ω] {U : Window}
    (φ : Ω → Test U) (hφ : ∀ z, Measurable fun ω => φ ω z) {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet {ω | tsupport (φ ω : ℂ → ℝ) ⊆ K} := by
  obtain ⟨d, hd⟩ := exists_dense_seq ℂ
  have hset : {ω | tsupport (φ ω : ℂ → ℝ) ⊆ K} =
      ⋂ n : ℕ, {ω | d n ∉ K → φ ω (d n) = 0} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · exact fun hv n hn => image_eq_zero_of_notMem_tsupport (fun h => hn (hv h))
    · intro hz
      refine closure_minimal (fun z hz' => ?_) hK
      by_contra hn
      have hopen : IsOpen (Kᶜ ∩ (φ ω : ℂ → ℝ) ⁻¹' {0}ᶜ) :=
        hK.isOpen_compl.inter (isClosed_singleton.isOpen_compl.preimage (φ ω).continuous)
      have hnE : (Kᶜ ∩ (φ ω : ℂ → ℝ) ⁻¹' {0}ᶜ).Nonempty := ⟨z, hn, hz'⟩
      obtain ⟨n, hnK, hnφ⟩ := hd.exists_mem_open hopen hnE
      exact hnφ (hz n hnK)
  rw [hset]
  apply MeasurableSet.iInter
  intro n
  by_cases hn : d n ∈ K
  · simp [hn]
  · simpa [hn] using measurableSet_eq_fun (hφ (d n)) measurable_const

/-- Evaluation of a cylinder-measurable distribution is jointly measurable against any smooth
family of tests with measurable values. Compact supports can vary with the parameter. -/
theorem measurable_pairing_of_testEval {Ω : Type} [MeasurableSpace Ω] {U : Window}
    (φ : Ω → Test U) (hφ : ∀ z, Measurable fun ω => φ ω z) :
    Measurable fun p : Fld U × Ω => p.1 (φ p.2) := by
  let S := fun n => {ω | tsupport (φ ω : ℂ → ℝ) ⊆ (LQGMetric.exhaustK U n : Set ℂ)}
  let T : ℕ → Set (Fld U × Ω) := fun n => Prod.snd ⁻¹' S n
  have hm (n : ℕ) : MeasurableSet (T n) :=
    (measurableSet_testSupport_subset φ hφ (LQGMetric.exhaustK U n).isCompact.isClosed).preimage
      measurable_snd
  have hc : ⋃ n, T n = univ := by
    refine eq_univ_iff_forall.2 fun p => ?_
    obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset U
      (φ p.2).hasCompactSupport.isCompact (φ p.2).tsupport_subset
    exact mem_iUnion.2 ⟨n, hn⟩
  let f (n : ℕ) (p : T n) := p.1.1 (φ p.1.2)
  have hfm (n : ℕ) : Measurable (f n) := by
    let ψ (ω : S n) : 𝓓^{⊤}_{LQGMetric.exhaustK U n}(ℂ, ℝ) :=
      ⟨φ ω.1, (φ ω.1).contDiff, fun z hz => image_eq_zero_of_notMem_tsupport (fun hx => hz (ω.2 hx))⟩
    have hp : Measurable fun p : Fld U × S n =>
        p.1 (TestFunction.ofSupportedIn (LQGMetric.exhaustK_subset U n) (ψ p.2)) :=
      measurable_pairing_of_testValues (LQGMetric.exhaustK_subset U n) ψ
        (fun z => (hφ z).comp measurable_subtype_coe)
    have hd : Measurable fun p : T n => (⟨p.1.2, p.2⟩ : S n) :=
      (measurable_snd.comp measurable_subtype_coe).subtype_mk
    have he (ω : S n) : TestFunction.ofSupportedIn (LQGMetric.exhaustK_subset U n) (ψ ω) = φ ω.1 := by
      ext z
      rfl
    simpa only [Function.comp_def, f, he] using
      hp.comp ((measurable_fst.comp measurable_subtype_coe).prodMk hd)
  have hf := measurable_liftCover T hm f hfm (fun _ _ _ _ _ => rfl) hc
  have he : liftCover T f (fun _ _ _ _ _ => rfl) hc = fun p => p.1 (φ p.2) := by
    funext p
    obtain ⟨n, hn⟩ := mem_iUnion.1 (show p ∈ ⋃ n, T n by rw [hc]; exact mem_univ p)
    exact liftCover_of_mem hn
  rwa [he] at hf

end IGBlueprint.Lib.N29_2
