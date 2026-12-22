import IGBlueprint.Lib.N39_4FinHar
import IGBlueprint.Lib.N31_1FinN2Sp

/-!
# Node 39.4: independent parts of a field in disjoint windows

`spl`: a zero boundary field on a disjoint union of windows has independent restrictions, which are zero boundary fields. `mix_dep`: integration over
independent parts of different types, given a common remainder.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper (zeroGFFTestCov)
open IGBlueprint.Lib.N39_3Fin

theorem mix_dep {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {X : Fin N → Type}
    [∀ j, MeasurableSpace (X j)] {Z : ∀ j, Ω → X j} {K : Ω → Y} (hZ : ∀ j, Measurable (Z j)) (hK : Measurable K) (hZi : iIndepFun Z P)
    (hind : IndepFun (fun ω j => Z j ω) K P) {F : ∀ j, X j → Y → ℝ≥0∞} (hF : ∀ j, Measurable (Function.uncurry (F j))) :
    ∫⁻ ω, ∏ j, F j (Z j ω) (K ω) ∂P = ∫⁻ ω, ∏ j, ∫⁻ z, F j z (K ω) ∂P.map (Z j) ∂P := by
  let Φ : (∀ j, X j) × Y → ℝ≥0∞ := fun q => ∏ j, F j (q.1 j) q.2
  have hΦ : Measurable Φ := Finset.measurable_fun_prod _ fun j _ => by
    have h0 : Measurable fun q : (∀ j, X j) × Y => (q.1 j, q.2) := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    exact (hF j).comp h0
  have hZp : Measurable fun ω j => Z j ω := measurable_pi_iff.2 hZ
  have h2 : ∫⁻ ω, ∏ j, F j (Z j ω) (K ω) ∂P = ∫⁻ q, Φ q ∂((P.map fun ω j => Z j ω).prod (P.map K)) := by
    rw [← hind.map_prod_eq_prod_map_map hZp.aemeasurable hK.aemeasurable, lintegral_map hΦ (hZp.prodMk hK)]
  have hP1 : IsProbabilityMeasure (P.map fun ω j => Z j ω) := (Measure.isProbabilityMeasure_map_iff hZp.aemeasurable).2 inferInstance
  have hP2 : IsProbabilityMeasure (P.map K) := (Measure.isProbabilityMeasure_map_iff hK.aemeasurable).2 inferInstance
  rw [h2, lintegral_prod_symm _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_left' hK]
  refine lintegral_congr fun ω' => ?_
  have hΦ' : Measurable fun x : ∀ j, X j => Φ (x, K ω') := hΦ.comp measurable_prodMk_right
  rw [lintegral_map hΦ' hZp]
  have hFk : ∀ j, Measurable fun z => F j z (K ω') := fun j => (hF j).comp measurable_prodMk_right
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun j ω => F j (Z j ω) (K ω'))
    (hZi.comp (fun j z => F j z (K ω')) hFk) fun j => (hFk j).comp (hZ j)).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_map (hFk j) (hZ j)]

theorem spl {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {D : Fin N → Window} {W : Window} (hW : ZBAdmissible W)
    (hWe : points W = ⋃ j, points (D j)) (hdis : ∀ i j, i ≠ j → Disjoint (points (D i)) (points (D j))) {Z : Ω → Fld W}
    (hZB : IsZeroBoundaryGFF W Z P) :
    (∀ j, P.map (fun ω => restrictField (D j) (Z ω)) = gffLaw (D j) 0) ∧ iIndepFun (fun j ω => restrictField (D j) (Z ω)) P := by
  have hle : ∀ j, D j ≤ W := fun j => by
    change points (D j) ⊆ points W
    rw [hWe]; exact subset_iUnion (fun j => points (D j)) j
  have hR : ∀ j (T : Fld W) (φ : Test (D j)), restrictField (D j) T φ = T (asTest W φ) := fun j T φ => N2_3R.restrictField_apply (hle j) T φ
  have hrest : ∀ j, IsOpen (points W \ points (D j)) := fun j => by
    have e : points W \ points (D j) = ⋃ i : {i // i ≠ j}, points (D i) := by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, Subtype.exists, exists_prop, hWe]
      constructor
      · rintro ⟨⟨i, hz⟩, h2⟩
        exact ⟨i, fun e => h2 (e ▸ hz), hz⟩
      · rintro ⟨i, hij, hz⟩
        exact ⟨⟨i, hz⟩, fun h => Set.disjoint_left.1 (hdis i j hij) hz h⟩
    rw [e]
    exact isOpen_iUnion fun i => (D i).isOpen
  have hun : ∀ j, points W = points (D j) ∪ points W \ points (D j) := fun j => (union_sdiff_cancel (hle j)).symm
  have h0 : ∀ j (φ : Test (D j)) z, z ∉ points (D j) → asTest W φ z = 0 := fun j φ z hz => by
    rw [as_val (hle j)]; exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  have hself : ∀ j (φ ψ : Test (D j)), zeroGFFTestCov W (asTest W φ) (asTest W ψ) = zeroGFFTestCov (D j) φ ψ := fun j φ ψ => by
    have h1 := GM.zeroGFFTestCov_union_eq_left (hun j) (D j).isOpen (hrest j) disjoint_sdiff_right (φ := asTest W φ) (ψ := asTest W ψ)
      (fun x hx => h0 j φ x hx.2) (fun x hx => h0 j ψ x hx.2)
    have e1 : (asTest W φ : ℂ → ℝ) = φ := funext (as_val (hle j) φ)
    have e2 : (asTest W ψ : ℂ → ℝ) = ψ := funext (as_val (hle j) ψ)
    rw [e1, e2] at h1 ⊢
    exact h1
  have hzero : ∀ i j, i ≠ j → ∀ (φ : Test (D i)) (ψ : Test (D j)), zeroGFFTestCov W (asTest W φ) (asTest W ψ) = 0 := fun i j hij φ ψ =>
    GM.zeroGFFTestCov_eq_zero_of_split (hun i) (D i).isOpen (hrest i) disjoint_sdiff_right (fun x hx => h0 i φ x hx.2)
      (fun x hx => h0 j ψ x fun h => Set.disjoint_left.1 (hdis i j hij) hx h) ((hW _).1.2.2) ((hW _).2.2.2) ((hW _).1.2.2) ((hW _).2.2.2)
  have hZm : ∀ j, Measurable fun ω => restrictField (D j) (Z ω) := fun j => (N2_3R.measurable_restrictField (hle j)).comp hZB.measurable
  refine ⟨fun j => N25_2.map_eq_gffLaw_zero (InteractingSLE.GFF.zbAdmissible_mono (hle j) hW) ⟨hZm j, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun φ => (measurable_distOn_apply φ).comp (hZm j)
  · simp only [hR]
    exact hZB.process.gaussian.comp_right fun φ : Test (D j) => (asTest W φ : Test W)
  · intro φ; simp only [hR]; exact hZB.process.centered _
  · intro φ ψ; simp only [hR]; rw [hZB.process.covariance_eq]; exact hself j φ ψ
  · have hX : IsGaussianProcess (fun (p : (j : Fin N) × Test (D j)) ω => Z ω (asTest W p.2)) P :=
      hZB.process.gaussian.comp_right fun p : (j : Fin N) × Test (D j) => (asTest W p.2 : Test W)
    have h := hX.iIndepFun_of_covariance_eq_zero (X := fun i (φ : Test (D i)) ω => Z ω (asTest W φ))
      (fun i φ => (hZB.process.measurable _).aemeasurable) fun i j hij φ ψ => by
        rw [hZB.process.covariance_eq]; exact hzero i j hij φ ψ
    rw [iIndepFun_iff_iIndep] at h ⊢
    convert h using 1
    funext i
    show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : Fld (D i)) (φ : Test (D i)) => T φ) MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp]
    congr 1
    funext ω φ
    exact hR i (Z ω) φ

end IGBlueprint.Lib.N39_4Fin
