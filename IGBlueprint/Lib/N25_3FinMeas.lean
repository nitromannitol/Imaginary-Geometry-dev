import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Gauges

/-!
# Node 25.3: the allowed windows form a Borel set

Failure of a condition on all functions of `C_c^∞(V)` is a countable union of conditions
`K ⊆ V` with `K` compact (`measurableSet_fail`). With a fixed unit test this applies to
admissibility (`measurableSet_adm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB N25_1Fin N22_1Fin N2_3

/-- Windows admitting a bad test function form a Borel set. -/
theorem measurableSet_fail (Q : (ℂ → ℝ) → Prop) :
    MeasurableSet {V : Window | ∃ f ∈ zeroSpace (V : Set ℂ), Q f} := by
  have e : {V : Window | ∃ f ∈ zeroSpace (V : Set ℂ), Q f} =
      ⋃ s ∈ {s : Finset ℕ | ∃ f ∈ zeroSpace (oSet s), Q f}, {V : Window | kSet s ⊆ points V} := by
    ext V
    constructor
    · rintro ⟨f, hf, hQ⟩
      obtain ⟨n, hn⟩ := exists_sn hf.2.1.isCompact hf.2.2
      exact mem_iUnion₂.2 ⟨sn V n, ⟨f, ⟨hf.1, hf.2.1, hn⟩, hQ⟩, kSet_sn_subset V n⟩
    · intro h
      obtain ⟨s, ⟨f, hf, hQ⟩, hs⟩ := mem_iUnion₂.1 h
      exact ⟨f, ⟨hf.1, hf.2.1, hf.2.2.trans ((oSet_subset_kSet s).trans hs)⟩, hQ⟩
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun s _ =>
    measurableSet_subset_window (isCompact_kSet s)

theorem anch_iff {ζ : TestC} (h1 : ∫ z, ζ z = 1) {A : Opens ℂ} : Anch A ↔
    ∃ n : ℕ, ¬ ∃ f ∈ zeroSpace (A : Set ℂ), ¬ (∫ z, f z * ζ z) ^ 2 ≤ n * gradEnergy f := by
  constructor
  · intro hA
    obtain ⟨R, hR⟩ := ζ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, hC, hb⟩ := hA.local_bound R
    set B := closedBall (0 : ℂ) R
    have hB : IsCompact B := isCompact_closedBall 0 R
    set V := ∫ z in B, ζ z ^ 2
    have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    obtain ⟨n, hn⟩ := exists_nat_ge (V * C)
    refine ⟨n, fun ⟨f, hf, hfn⟩ => hfn ?_⟩
    have hfc : Continuous f := hf.1.continuous
    have e1 : ∫ z, f z * ζ z = ∫ z in B, ζ z * f z := by
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hR h), zero_mul]).symm
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict B) (ρ := ζ) (f := f)
      ((ζ.continuous.pow 2).continuousOn.integrableOn_compact hB)
      ((hfc.pow 2).continuousOn.integrableOn_compact hB)
      ((ζ.continuous.mul hfc).continuousOn.integrableOn_compact hB)
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left (hb f hf) hV
    have h4 : 0 ≤ En A f := en_nonneg A f
    have h5 := mul_le_mul_of_nonneg_right hn h4
    rw [← en_eq_grad hf]
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨ζ, n, n.cast_nonneg, h1, fun f hf => ?_⟩
    rw [en_eq_grad hf]
    by_contra h
    exact hn ⟨f, hf, h⟩

theorem adm_empty {A : Opens ℂ} (hA : ¬ (A : Set ℂ).Nonempty) : ZBAdmissible A := by
  intro φ
  have h0 : (φ : ℂ → ℝ) = fun _ => 0 := funext fun z =>
    image_eq_zero_of_notMem_tsupport fun h => hA ⟨z, φ.tsupport_subset h⟩
  have h1 : ∀ f ∈ zeroSpace (A : Set ℂ), dirichletEnergyOn (A : Set ℂ) f = 0 := fun f _ => by
    unfold dirichletEnergyOn
    rw [not_nonempty_iff_eq_empty.1 hA, Measure.restrict_empty, integral_zero_measure, mul_zero]
  have key : ∀ μ : Measure ℂ, μ = 0 → IsAdmissibleDual A (zeroSpace (A : Set ℂ)) μ := by
    rintro _ rfl
    refine ⟨inferInstance, ⟨∅, isCompact_empty, empty_subset _, rfl⟩, ?_⟩
    refine lt_of_le_of_lt (iSup₂_le fun f hf => ?_) ENNReal.zero_lt_top
    exact absurd (h1 f hf.1) hf.2.ne'
  constructor
  · refine key _ ?_
    show volume.withDensity (fun z => ENNReal.ofReal (φ z)) = 0
    rw [h0]; simp
  · refine key _ ?_
    show volume.withDensity (fun z => ENNReal.ofReal (-φ z)) = 0
    rw [h0]; simp

theorem measurableSet_adm : MeasurableSet {V : Window | ZBAdmissible V} := by
  obtain ⟨ζ, -, hζ⟩ := LQGMetric.HarmLoc.exists_unit_test isOpen_univ (univ_nonempty (α := ℂ))
  have e : {V : Window | ZBAdmissible V} = ⋃ n : ℕ,
      {V : Window | ∃ f ∈ zeroSpace (V : Set ℂ),
        ¬ (∫ z, f z * ζ z) ^ 2 ≤ n * gradEnergy f}ᶜ := by
    ext V
    rw [mem_iUnion]
    refine Iff.trans ?_ (anch_iff hζ (A := V))
    refine ⟨fun h => ?_, adm_of_anch⟩
    by_cases hne : (V : Set ℂ).Nonempty
    · exact anch_of_adm h hne
    · refine ⟨ζ, 0, le_rfl, hζ, fun f hf => ?_⟩
      have : f = fun _ => 0 := funext fun z =>
        image_eq_zero_of_notMem_tsupport fun h => hne ⟨z, hf.2.2 h⟩
      rw [this]; simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (measurableSet_fail _).compl

theorem measurableSet_le (U : Window) : MeasurableSet {V : Window | V ≤ U} := by
  have e : {V : Window | V ≤ U} =
      (⋃ s ∈ {s : Finset ℕ | ¬ oSet s ⊆ points U}, {V : Window | kSet s ⊆ points V})ᶜ := by
    ext V
    simp only [mem_compl_iff, mem_iUnion₂]
    constructor
    · rintro hV ⟨s, hs, hsV⟩
      exact hs ((oSet_subset_kSet s).trans (hsV.trans hV))
    · intro h z hz
      obtain ⟨n, hn⟩ := exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
      by_contra hzU
      exact h ⟨sn V n, fun h' => hzU (h' (hn rfl)), kSet_sn_subset V n⟩
  rw [e]
  exact (MeasurableSet.biUnion (to_countable _) fun s _ =>
    measurableSet_subset_window (isCompact_kSet s)).compl

theorem measurableSet_allowed (b : Background) : MeasurableSet {V : Window | b.allowed V} := by
  by_cases hU : b.U = ⊤
  · have e : {V : Window | b.allowed V} = {V | V ≤ b.U} ∩ {V | ZBAdmissible V} := by
      ext V; exact and_congr_right fun _ => ⟨fun h => h hU, fun h _ => h⟩
    rw [e]; exact (measurableSet_le _).inter measurableSet_adm
  · have e : {V : Window | b.allowed V} = {V | V ≤ b.U} := by
      ext V; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hU⟩⟩
    rw [e]; exact measurableSet_le _

end IGBlueprint.Lib.N25_3Fin
