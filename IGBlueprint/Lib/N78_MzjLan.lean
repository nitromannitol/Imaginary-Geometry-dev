import IGBlueprint.Lib.N78_MzjGau
import IGBlueprint.Lib.N78_MzjCha
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_8U
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import IGBlueprint.Lib.N37_3MC

/-! Node 78.1, the glue: `field_ext`, `chambers_product` (PiecesGlue.lean) and the identity of the cells (PiecesLanding.lean, both `proposals/w1-decorlaw-root/DL78`
of the other group, commit 2a13ed711), text and names unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- A law of distributions is fixed by the characteristic functions of single tests. -/
theorem field_ext (μ ν : Measure PlaneField) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ φ : PlaneTest, ∫ f, cis (f φ) ∂μ = ∫ f, cis (f φ) ∂ν) : μ = ν := by
  set ev : PlaneField → (PlaneTest → ℝ) := fun f φ => f φ with hev
  have hm : Measurable ev := comap_measurable ev
  have key : μ.map ev = ν.map ev := by
    have hfin : ∀ I : Finset PlaneTest, (μ.map ev).map I.restrict = (ν.map ev).map I.restrict := by
      intro I
      have hI : Measurable fun f => I.restrict (ev f) := (Finset.measurable_restrict I).comp hm
      rw [Measure.map_map (Finset.measurable_restrict I) hm, Measure.map_map (Finset.measurable_restrict I) hm]
      change μ.map (fun f => I.restrict (ev f)) = ν.map (fun f => I.restrict (ev f))
      have h1 : IsProbabilityMeasure (μ.map fun f => I.restrict (ev f)) :=
        (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
      have h2 : IsProbabilityMeasure (ν.map fun f => I.restrict (ev f)) :=
        (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      have hL : ∀ f : PlaneField, L (I.restrict (ev f)) =
          f (∑ i : I, L (Pi.single i 1) • (i : PlaneTest)) := by
        intro f
        have hx : I.restrict (ev f) = ∑ i : I, f (i : PlaneTest) • (Pi.single i (1 : ℝ) : I → ℝ) := by
          conv_lhs => rw [← Finset.univ_sum_single (I.restrict (ev f))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rfl
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hI.aemeasurable (by fun_prop), integral_map hI.aemeasurable (by fun_prop)]
      simp only [hL]
      exact h _
    have hμ : IsProjectiveLimit (μ.map ev) (fun I => (μ.map ev).map I.restrict) := fun _ => rfl
    have hν : IsProjectiveLimit (ν.map ev) (fun I => (μ.map ev).map I.restrict) := fun I => (hfin I).symm
    have : IsProbabilityMeasure (μ.map ev) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact hμ.unique hν
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hs
  change μ (ev ⁻¹' t) = ν (ev ⁻¹' t)
  rw [← Measure.map_apply hm ht, ← Measure.map_apply hm ht, key]

/-- Independent chambers: the average of the product is the product of the averages. -/
theorem chambers_product {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (c : ∀ i, E i → ℂ) (hc : ∀ i, Measurable (c i)) (hb : ∀ i x, ‖c i x‖ ≤ 1)
    (hmul : ∀ᵐ ω ∂μ, Multipliable fun i => c i (X i ω)) :
    HasProd (fun i => ∫ ω, c i (X i ω) ∂μ) (∫ ω, ∏' i, c i (X i ω) ∂μ) := by
  have hm : ∀ i, Measurable fun ω => c i (X i ω) := fun i => (hc i).comp (hX i)
  have hfin : ∀ s : Finset ι, ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ = ∫ ω, ∏ i ∈ s, c i (X i ω) ∂μ := by
    intro s
    have h1 : iIndepFun (fun (i : s) ω => c i (X i ω)) μ :=
      (hind.comp c hc).precomp Subtype.val_injective
    have h2 := h1.integral_fun_prod_eq_prod_integral fun i => (hm i).aestronglyMeasurable
    rw [← Finset.prod_coe_sort s (fun i => ∫ ω, c i (X i ω) ∂μ), ← h2]
    exact integral_congr_ae (Eventually.of_forall fun ω => Finset.prod_coe_sort s fun i => c i (X i ω))
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ) atTop _
  simp only [hfin]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => (s.measurable_prod fun i _ => hm i).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_) (integrable_const _)
    (hmul.mono fun ω h => h.hasProd)
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact mul_le_one₀ (hb _ _) (norm_nonneg _) ih

/-! ### The open pieces -/



/-- Piece E: cells give the identity. In each cell `E3Chart.chart_identity` (with the field marginal of
`paired q (w i)` the field of the word, and `M` the stopped mean), then `E3Cells.glue_cells` with the rest of `V` as
one more cell. Finiteness of the covariance on the unbounded `V`: `E3Cells.N_lt_top_adm`. -/
theorem Piece.cg_add (a b v w : ℝ) : charGaussian (a + b) (v + w) = charGaussian a v * charGaussian b w := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

namespace Piece

/-- A random field with the law of the field of a word has the characteristic function of that field. -/
theorem char_word {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {Y : Ω → HField} {k : ℝ} {w : Word}
    (hY : Measurable Y) (h : κ.map Y = w.field k) (φ : HTest) :
    ∫ ω, cis (Y ω φ) ∂κ = charGaussian (∫ z, w.mean k z * φ z) (greenCov QuantumZipper.H φ φ) := by
  have hc : Measurable fun T : HField => cis (T φ) := by
    unfold cis
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)
  rw [← integral_map hY.aemeasurable hc.aestronglyMeasurable, h]
  have e : ∀ T : HField, cis (T φ) = Complex.exp (Complex.I * (T φ : ℂ)) := fun T => by
    unfold cis; rw [mul_comm]
  simp only [e]
  rw [Word.field, IGBlueprint.Lib.N37_3.integral_exp_gffLaw (IGBlueprint.Lib.N4_1.locInt_mean' k w),
    charGaussian]
  congr 1
  push_cast
  try rw [show (hWin : Set ℂ) = QuantumZipper.H from rfl]
  ring

/-- A locally integrable function times a continuous function of compact support is integrable. -/
theorem int_mul {u : ℂ → ℝ} (hu : LocallyIntegrable u) {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) : Integrable fun z => u z * φ z := by
  simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hφ hφs

/-- The Green covariance is additive over two disjoint open sets. -/
theorem cov_union {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (ρ : ℂ → ℝ)
    (hρ : Continuous ρ) (hs : HasCompactSupport ρ)
    (h1 : IGBlueprint.E3Green.N (A ∪ B) (QuantumZipper.testMeasPos ρ) < ⊤)
    (h2 : IGBlueprint.E3Green.N (A ∪ B) (QuantumZipper.testMeasNeg ρ) < ⊤) :
    greenCov (A ∪ B) ρ ρ = greenCov A ρ ρ + greenCov B ρ ρ := by
  have := IGBlueprint.E3Cells.finite_pos ρ hρ hs
  have := IGBlueprint.E3Cells.finite_neg ρ hρ hs
  rw [Set.union_eq_iUnion] at h1 h2 ⊢
  have hdb : Pairwise (Function.onFun Disjoint fun b : Bool => cond b A B) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hd.symm
    · exact hd
    · exact absurd rfl hij
  have hsum := IGBlueprint.E3Green.green_hasSum (fun b : Bool => cond b A B)
    (fun b => by cases b <;> assumption) hdb ρ ρ h1 h2 h1 h2
  exact (hsum.unique (hasSum_fintype _)).trans (by rw [Fintype.sum_bool]; rfl)

/-- Splitting of the plane into the rest of `V` and the cells: the characteristic function with mean `m'` and the
covariance of `V` with the cells cut down to `D i` is the factor of the rest times the product of the cell factors. -/
theorem split_cells {ι : Type} [Countable ι] {V : Set ℂ} (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hsub : ∀ i, U i ⊆ V) (hR : IsOpen (V \ ⋃ i, U i))
    (D : ι → Set ℂ) (hD : ∀ i, IsOpen (D i)) (hDU : ∀ i, D i ⊆ U i)
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hfin : ∀ A : Set ℂ, A ⊆ V → IGBlueprint.E3Green.N A (QuantumZipper.testMeasPos φ) < ⊤ ∧
      IGBlueprint.E3Green.N A (QuantumZipper.testMeasNeg φ) < ⊤)
    (m m' : ℂ → ℝ) (hm' : Integrable fun z => m' z * φ z)
    (hout : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ⋃ i, U i → m' z = m z) :
    charGaussian (∫ z, m' z * φ z) (greenCov ((V \ ⋃ i, U i) ∪ ⋃ i, D i) φ φ) =
        charGaussian (∫ z in (⋃ i, U i)ᶜ, m z * φ z) (greenCov (V \ ⋃ i, U i) φ φ) *
          charGaussian (∫ z in ⋃ i, U i, m' z * φ z) (greenCov (⋃ i, D i) φ φ) ∧
      HasProd (fun i => charGaussian (∫ z in U i, m' z * φ z) (greenCov (D i) φ φ))
        (charGaussian (∫ z in ⋃ i, U i, m' z * φ z) (greenCov (⋃ i, D i) φ φ)) := by
  have := IGBlueprint.E3Cells.finite_pos φ hφ hφs
  have := IGBlueprint.E3Cells.finite_neg φ hφ hφs
  have hTm : MeasurableSet (⋃ i, U i) := MeasurableSet.iUnion fun i => (hU i).measurableSet
  have hDT : (⋃ i, D i) ⊆ ⋃ i, U i := iUnion_mono hDU
  have hDV : (⋃ i, D i) ⊆ V := hDT.trans (iUnion_subset hsub)
  refine ⟨?_, ?_⟩
  · have hdisj : Disjoint (V \ ⋃ i, U i) (⋃ i, D i) := Disjoint.mono_right hDT disjoint_sdiff_left
    have hsV : (V \ ⋃ i, U i) ∪ (⋃ i, D i) ⊆ V := union_subset sdiff_subset hDV
    have hrest : ∫ z in (⋃ i, U i)ᶜ, m' z * φ z = ∫ z in (⋃ i, U i)ᶜ, m z * φ z :=
      setIntegral_congr_ae hTm.compl (hout.mono fun z hz hzT => by rw [hz hzT])
    rw [cov_union hR (isOpen_iUnion hD) hdisj φ hφ hφs (hfin _ hsV).1 (hfin _ hsV).2,
      ← integral_add_compl hTm hm', hrest, add_comm _ (∫ z in (⋃ i, U i)ᶜ, m z * φ z), cg_add]
  · exact IGBlueprint.E3Cells.hasProd_charGaussian
      (hasSum_integral_iUnion (fun i => (hU i).measurableSet) hd hm'.integrableOn)
      (IGBlueprint.E3Green.green_hasSum D hD (fun i j hij => (hd hij).mono (hDU i) (hDU j)) φ φ
        (hfin _ hDV).1 (hfin _ hDV).2 (hfin _ hDV).1 (hfin _ hDV).2)

/-- Gluing with versions: if every cell factor is almost surely a measurable function of its own piece of the path,
the pieces are independent, and the factors are bounded by one and multiply to `P`, then the mean of `P` is the
product of the means of the factors. -/
theorem glue_versions {ι : Type} [Countable ι] (ν : Measure Curve) [IsProbabilityMeasure ν]
    (X : ι → Curve → Curve) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X ν)
    (h : ι → Curve → ℂ) (hh : ∀ i, Measurable (h i)) (F : ι → Curve → ℂ)
    (hF : ∀ i, ∀ᵐ B ∂ν, F i B = h i (X i B)) (hb : ∀ i, ∀ᵐ B ∂ν, ‖F i B‖ ≤ 1)
    (P : Curve → ℂ) (hP : ∀ᵐ B ∂ν, HasProd (fun i => F i B) (P B))
    (c : ι → ℂ) (hc : ∀ i, ∫ B, F i B ∂ν = c i) (P₀ : ℂ) (hP₀ : HasProd c P₀) :
    ∫ B, P B ∂ν = P₀ := by
  -- The versions are clipped to the unit disc, which changes them only on a null set.
  obtain ⟨h', hh', hb', hF'⟩ : ∃ h' : ι → Curve → ℂ, (∀ i, Measurable (h' i)) ∧
      (∀ i x, ‖h' i x‖ ≤ 1) ∧ ∀ i, ∀ᵐ B ∂ν, F i B = h' i (X i B) := by
    refine ⟨fun i x => if ‖h i x‖ ≤ 1 then h i x else 0, fun i => ?_, fun i x => ?_, fun i => ?_⟩
    · exact Measurable.ite (measurableSet_le (hh i).norm measurable_const) (hh i) measurable_const
    · show ‖(if ‖h i x‖ ≤ 1 then h i x else 0)‖ ≤ 1
      split_ifs with hx
      · exact hx
      · simp
    · filter_upwards [hF i, hb i] with B h1 h2
      show F i B = if ‖h i (X i B)‖ ≤ 1 then h i (X i B) else 0
      rw [← h1]
      simp [h2]
  have hall : ∀ᵐ B ∂ν, ∀ i, F i B = h' i (X i B) := ae_all_iff.2 hF'
  have hmul : ∀ᵐ B ∂ν, Multipliable fun i => h' i (X i B) := by
    filter_upwards [hall, hP] with B h1 h2
    have e : (fun i => h' i (X i B)) = fun i => F i B := funext fun i => (h1 i).symm
    rw [e]
    exact h2.multipliable
  have key := IGBlueprint.E3Cells.chambers_product (E := fun _ => Curve) X hX hind h' hh' hb' hmul
  have hci : ∀ i, ∫ B, h' i (X i B) ∂ν = c i := fun i => by
    rw [← hc i]
    exact integral_congr_ae ((hF' i).mono fun B hB => hB.symm)
  have hPB : ∀ᵐ B ∂ν, ∏' i, h' i (X i B) = P B := by
    filter_upwards [hall, hP] with B h1 h2
    have e : (fun i => h' i (X i B)) = fun i => F i B := funext fun i => (h1 i).symm
    rw [e]
    exact h2.tprod_eq
  simp only [hci] at key
  rw [← key.unique hP₀]
  exact (integral_congr_ae hPB).symm

/-- The domain of a cell off a closed trace is open. -/
theorem isOpen_cut {U : Set ℂ} {g : ℂ → ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) (c : Curve) :
    IsOpen (U \ g ⁻¹' (pt ⁻¹' c.trace)) := by
  rw [Set.sdiff_eq, ← preimage_compl]
  exact hg.isOpen_inter_preimage hU (IGBlueprint.Lib.N9_8.isClosed_finiteTrace c).isOpen_compl

/-- The covariance of a cell off the trace of a curve is a measurable function of the curve. -/
theorem measurable_cut_cov {U : Set ℂ} {g : ℂ → ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) (ρ : ℂ → ℝ) :
    Measurable fun c : Curve => greenCov (U \ g ⁻¹' (pt ⁻¹' c.trace)) ρ ρ := by
  refine IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open
    (U := fun c : Curve => U \ g ⁻¹' (pt ⁻¹' c.trace)) (fun c => isOpen_cut hU hg c) (fun K hK => ?_) ρ ρ
  by_cases hKU : K ⊆ U
  · -- A compact `K` in the cell lies off the cut exactly when its image misses the trace.
    have e : {c : Curve | K ⊆ U \ g ⁻¹' (pt ⁻¹' c.trace)} = {c : Curve | Disjoint c.finiteTrace (g '' K)} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [Set.disjoint_left]
        rintro x hx ⟨z, hz, rfl⟩
        exact (h hz).2 hx
      · intro h z hz
        exact ⟨hKU hz, fun hx => Set.disjoint_left.1 h hx ⟨z, hz, rfl⟩⟩
    rw [e]
    exact IGBlueprint.Lib.N4_1.measurableSet_disjoint_finiteTrace (hK.image_of_continuousOn (hg.mono hKU)).isClosed
  · have e : {c : Curve | K ⊆ U \ g ⁻¹' (pt ⁻¹' c.trace)} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hKU (h.trans sdiff_subset)
    rw [e]
    exact MeasurableSet.empty

/-- The tests `χₙ` times the transported test lie in the half plane. -/
theorem cut_mem {f : ℂ → ℂ} {U : Set ℂ} (hf : QuantumZipper.K3.IsConformalOnto f QuantumZipper.H U)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (n : ℕ) :
    (fun w => E3Chart.chi n w * E3Chart.push f φ w) ∈ QuantumZipper.zeroSpace QuantumZipper.H := by
  have hzero : ∀ w ∉ E3Chart.box n, E3Chart.chi n w * E3Chart.push f φ w = 0 := fun w hw => by
    have : E3Chart.chi n w = 0 := by_contra fun h => hw (E3Chart.chi_box h)
    rw [this, zero_mul]
  have hsupp : Function.support (fun w => E3Chart.chi n w * E3Chart.push f φ w) ⊆ E3Chart.box n :=
    fun w hw => by_contra fun h => hw (hzero w h)
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (E3Chart.box_compact n) hsupp,
    (closure_minimal hsupp (E3Chart.box_compact n).isClosed).trans (E3Chart.box_H n)⟩
  exact QuantumZipper.K3.contDiff_of_contDiffOn_of_support_subset QuantumZipper.isOpen_H
    (E3Chart.box_compact n) (E3Chart.box_H n)
    ((E3Chart.chi_smooth n).contDiffOn.mul (E3Chart.contDiffOn_push hf hφ)) hzero

/-- Pairing with the cut transported tests converges to the integral over the cell. -/
theorem cut_lim {f g : ℂ → ℂ} {U : Set ℂ} (hf : QuantumZipper.K3.IsConformalOnto f QuantumZipper.H U)
    (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w) (φ F : ℂ → ℝ)
    (hF : IntegrableOn (fun z => F (g z) * φ z) U) :
    Tendsto (fun n : ℕ => ∫ w, F w * (E3Chart.chi n w * E3Chart.push f φ w)) atTop
      (𝓝 (∫ z in U, F (g z) * φ z)) := by
  have hFH : ∀ w ∈ QuantumZipper.H,
      ‖deriv f w‖ ^ 2 * (F (g (f w)) * φ (f w)) = F w * E3Chart.push f φ w := fun w hw => by
    rw [hgf w hw, E3Chart.push, indicator_of_mem hw]; ring
  have hout : ∀ w ∉ QuantumZipper.H, F w * E3Chart.push f φ w = 0 := fun w hw => by
    simp [E3Chart.push, indicator_of_notMem hw]
  have hint : Integrable fun w => F w * E3Chart.push f φ w := by
    have h1 : IntegrableOn (fun w => F w * E3Chart.push f φ w) QuantumZipper.H :=
      ((E3Chart.change_int hf _).1 hF).congr_fun hFH QuantumZipper.isOpen_H.measurableSet
    exact h1.integrable_of_forall_notMem_eq_zero hout
  have hval : ∫ z in U, F (g z) * φ z = ∫ w, F w * E3Chart.push f φ w := by
    rw [E3Chart.change hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    exact setIntegral_congr_fun QuantumZipper.isOpen_H.measurableSet hFH
  rw [hval]
  have e : ∀ (n : ℕ) w, F w * (E3Chart.chi n w * E3Chart.push f φ w) =
      E3Chart.chi n w * (F w * E3Chart.push f φ w) := fun n w => by ring
  refine tendsto_integral_of_dominated_convergence (fun w => ‖F w * E3Chart.push f φ w‖) (fun n => ?_)
    hint.norm (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · simp only [e]
    exact (E3Chart.chi_smooth n).continuous.aestronglyMeasurable.mul hint.1
  · rw [e, norm_mul, Real.norm_eq_abs, abs_of_nonneg (E3Chart.chi_nonneg n w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (E3Chart.chi_le_one n w)
  · by_cases hw : w ∈ QuantumZipper.H
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [E3Chart.chi_tendsto hw] with n hn
      rw [e, hn, one_mul]
    · simp only [e, hout w hw, mul_zero]
      exact tendsto_const_nhds

/-- Local integrability is unchanged by a change on a null set. -/
theorem locInt_congr {U : Set ℂ} {u v : ℂ → ℝ} (hu : LocallyIntegrableOn u U)
    (h : u =ᵐ[volume.restrict U] v) : LocallyIntegrableOn v U := by
  intro x hx
  obtain ⟨t, ht, hi⟩ := hu x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, ?_⟩
  exact (hi.mono_set inter_subset_left).congr_fun_ae
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h)

/-- Local integrability is carried from a cell to the half plane by the chart. -/
theorem chart_locInt {f g : ℂ → ℂ} {U : Set ℂ} (hf : QuantumZipper.K3.IsConformalOnto f QuantumZipper.H U)
    (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w) {F : ℂ → ℝ}
    (hF : LocallyIntegrableOn (fun z => F (g z)) U) : LocallyIntegrableOn F QuantumZipper.H := by
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  rw [locallyIntegrableOn_iff hH.isLocallyClosed]
  intro K hKH hK
  -- The image of a compact set of the half plane is a compact set of the cell; change variables there.
  have hfK : ContinuousOn f K := hf.diffOn.continuousOn.mono hKH
  have hKU : f '' K ⊆ U := by
    rw [← hf.image_eq]
    exact image_mono hKH
  have h1 : IntegrableOn (fun z => F (g z)) (f '' K) :=
    (locallyIntegrableOn_iff hf.isOpen_target.isLocallyClosed).1 hF _ hKU (hK.image_of_continuousOn hfK)
  have hd : ∀ w ∈ K, HasFDerivWithinAt f (fderiv ℝ f w) K w := fun w hw =>
    ((hf.diffOn.differentiableAt (hH.mem_nhds (hKH hw))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet hd
    (hf.injOn.mono hKH)] at h1
  have hne : ∀ w ∈ K, ‖deriv f w‖ ^ 2 ≠ 0 := fun w hw =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hf.deriv_ne w (hKH hw)))
  have hc : ContinuousOn (fun w => (‖deriv f w‖ ^ 2)⁻¹) K :=
    ((E3Chart.contDiffOn_dens hf).continuousOn.mono hKH).inv₀ hne
  refine (h1.continuousOn_mul hc hK).congr_fun (fun w hw => ?_) hK.measurableSet
  show (‖deriv f w‖ ^ 2)⁻¹ * (|(fderiv ℝ f w).det| • F (g (f w))) = F w
  rw [smul_eq_mul, QuantumZipper.abs_det_fderiv_eq_normSq (hf.diffOn.differentiableAt (hH.mem_nhds (hKH hw))),
    hgf w (hKH hw), ← mul_assoc, inv_mul_cancel₀ (hne w hw), one_mul]

/-- A bounded continuous function on the half plane, read through the chart, times an integrable function is
integrable on the cell. -/
theorem bdd_comp_int {g : ℂ → ℂ} {U : Set ℂ} (hg : QuantumZipper.K3.IsConformalOnto g U QuantumZipper.H)
    {n : ℂ → ℝ} (hn : ContinuousOn n QuantumZipper.H) {Cb : ℝ} (hb : ∀ z ∈ QuantumZipper.H, |n z| ≤ Cb)
    {φ : ℂ → ℝ} (hφ : Integrable φ) : IntegrableOn (fun z => n (g z) * φ z) U := by
  have hmaps : ∀ z ∈ U, g z ∈ QuantumZipper.H := fun z hz => by
    rw [← hg.image_eq]
    exact mem_image_of_mem g hz
  have hc : ContinuousOn (fun z => n (g z)) U := hn.comp hg.diffOn.continuousOn hmaps
  refine Integrable.bdd_mul (c := Cb) hφ.integrableOn (hc.aestronglyMeasurable hg.isOpen.measurableSet) ?_
  rw [ae_restrict_iff' hg.isOpen.measurableSet]
  refine Eventually.of_forall fun z hz => ?_
  rw [Real.norm_eq_abs]
  exact hb _ (hmaps z hz)

/-- When the mean `m'` is `m` plus `M - n` read through the chart, `M` is locally integrable in the half plane and
`M` read through the chart, times the test, is integrable on the cell. -/
theorem cell_good {f g : ℂ → ℂ} {U : Set ℂ} (hf : QuantumZipper.K3.IsConformalOnto f QuantumZipper.H U)
    (hg : QuantumZipper.K3.IsConformalOnto g U QuantumZipper.H) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (n M m m' : ℂ → ℝ) (hn : ContinuousOn n QuantumZipper.H) {Cb : ℝ}
    (hnb : ∀ z ∈ QuantumZipper.H, |n z| ≤ Cb) (hm : LocallyIntegrable m) (hm' : LocallyIntegrable m')
    (hmeans : ∀ᵐ z ∂volume.restrict U, m' z = m z + (M (g z) - n (g z)))
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    LocallyIntegrableOn M QuantumZipper.H ∧ IntegrableOn (fun z => M (g z) * φ z) U := by
  have hmaps : ∀ z ∈ U, g z ∈ QuantumZipper.H := fun z hz => by
    rw [← hg.image_eq]
    exact mem_image_of_mem g hz
  have hng : ContinuousOn (fun z => n (g z)) U := hn.comp hg.diffOn.continuousOn hmaps
  have hU : MeasurableSet U := hg.isOpen.measurableSet
  -- On the cell, `M` read through the chart is `m' - m + n` read through the chart.
  have hu : LocallyIntegrableOn (fun z => m' z - m z + n (g z)) U :=
    ((hm'.locallyIntegrableOn U).sub (hm.locallyIntegrableOn U)).add (hng.locallyIntegrableOn hU)
  have hae : (fun z => m' z - m z + n (g z)) =ᵐ[volume.restrict U] fun z => M (g z) :=
    hmeans.mono fun z hz => by
      show m' z - m z + n (g z) = M (g z)
      rw [hz]
      ring
  refine ⟨chart_locInt hf hgf (locInt_congr hu hae), ?_⟩
  have hi : IntegrableOn (fun z => m' z * φ z - m z * φ z + n (g z) * φ z) U :=
    ((int_mul hm' hφ hφs).integrableOn.sub (int_mul hm hφ hφs).integrableOn).add
      (bdd_comp_int hg hn hnb (hφ.integrable_of_hasCompactSupport hφs))
  refine hi.congr_fun_ae (hmeans.mono fun z hz => ?_)
  show m' z * φ z - m z * φ z + n (g z) * φ z = M (g z) * φ z
  rw [hz]
  ring

/-- A measurable version of the cell factor: a measurable function of the curve which is the cell factor at every
curve whose mean is locally integrable and integrable against the test on the cell. It is the limit of the pairings
with cut transported tests. -/
theorem cell_version {f g : ℂ → ℂ} {U : Set ℂ} (hf : QuantumZipper.K3.IsConformalOnto f QuantumZipper.H U)
    (hg : QuantumZipper.K3.IsConformalOnto g U QuantumZipper.H) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (M : Curve → ℂ → ℝ) (hM : Measurable fun c => regular hWin (M c)) (a : ℂ → ℝ)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hai : IntegrableOn (fun z => a z * φ z) U) :
    ∃ h : Curve → ℂ, Measurable h ∧ ∀ c : Curve, LocallyIntegrableOn (M c) QuantumZipper.H →
      IntegrableOn (fun z => M c (g z) * φ z) U →
      h c = charGaussian (∫ z in U, (M c (g z) - a z) * φ z) (greenCov (U \ g ⁻¹' (pt ⁻¹' c.trace)) φ φ) := by
  -- The cut transported tests, as tests of the half plane.
  let ψT : ℕ → Test hWin := fun n => ⟨fun w => E3Chart.chi n w * E3Chart.push f φ w,
    (cut_mem hf hφ n).1, (cut_mem hf hφ n).2.1, (cut_mem hf hφ n).2.2⟩
  -- The pairing of the cell mean with the test is the limit of the pairings with the cut tests.
  let L : Curve → ℝ := fun c => limUnder atTop (fun n => regular hWin (M c) (ψT n))
  have hL : Measurable L :=
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n c => regular hWin (M c) (ψT n))
      (fun n => ((LQGMetric.measurable_distOn_apply (ψT n)).comp hM).stronglyMeasurable)).measurable
  have hcg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian
    fun_prop
  refine ⟨fun c => charGaussian (L c - ∫ z in U, a z * φ z) (greenCov (U \ g ⁻¹' (pt ⁻¹' c.trace)) φ φ),
    hcg.measurable.comp ((hL.sub measurable_const).prodMk
      (measurable_cut_cov hg.isOpen hg.diffOn.continuousOn φ)), fun c hloc hint => ?_⟩
  have hlim : Tendsto (fun n => regular hWin (M c) (ψT n)) atTop (𝓝 (∫ z in U, M c (g z) * φ z)) := by
    refine (cut_lim hf hgf φ (M c) hint).congr fun n => ?_
    rw [IGBlueprint.Lib.N25_2.regular_apply (W := hWin) hloc (ψT n)]
    rfl
  have hLc : L c = ∫ z in U, M c (g z) * φ z := hlim.limUnder_eq
  show charGaussian (L c - ∫ z in U, a z * φ z) (greenCov (U \ g ⁻¹' (pt ⁻¹' c.trace)) φ φ) = _
  rw [hLc, ← integral_sub hint hai]
  simp only [sub_mul]

/-- The stopped mean gives the identity in the half plane: averaged over the stopped curve, the characteristic
function of the field off the curve with the stopped mean is that of the field of the word. -/
theorem stopped_identity {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ready) {S : Set Sph} (hS : IsClosed S)
    {M : Curve → ℂ → ℝ}
    (hM : StoppedMean q w S M) (ν : Measure Curve) [IsProbabilityMeasure ν] (X : Curve → Curve)
    (hX : Measurable X) (hlaw : ν.map X = (paired q w).map (fun x => x.1.through S))
    (hloc : ∀ᵐ B ∂ν, LocallyIntegrableOn (M (X B)) QuantumZipper.H)
    (ψ : ℂ → ℝ) (hψ : ψ ∈ QuantumZipper.zeroSpace QuantumZipper.H) :
    ∫ B, charGaussian (∫ z, M (X B) z * ψ z)
        (QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ pt ⁻¹' (X B).trace) ψ ψ) ∂ν =
      charGaussian (∫ z, w.mean q z * ψ z) (QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ) := by
  let ψT : Test hWin := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  have hcg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian
    fun_prop
  -- The integrand as a measurable function of the stopped curve.
  let G : Curve → ℂ := fun c => charGaussian (regular hWin (M c) ψT)
    (greenCov (QuantumZipper.H \ pt ⁻¹' c.trace) ψ ψ)
  have hG : Measurable G := hcg.measurable.comp
    (((LQGMetric.measurable_distOn_apply ψT).comp hM.1).prodMk
      (measurable_cut_cov (g := id) QuantumZipper.isOpen_H continuousOn_id ψ))
  have h1 : ∫ B, charGaussian (∫ z, M (X B) z * ψ z)
      (QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ pt ⁻¹' (X B).trace) ψ ψ) ∂ν = ∫ B, G (X B) ∂ν := by
    refine integral_congr_ae (hloc.mono fun B hB => ?_)
    show _ = charGaussian (regular hWin (M (X B)) ψT) _
    rw [IGBlueprint.Lib.N25_2.regular_apply (W := hWin) hB ψT]
    rfl
  -- Stopping at a closed set is measurable.
  have hT : AEMeasurable (fun x : Curve × HField => x.1.through S) (paired q w) :=
    ((IGBlueprint.Lib.N37_3.measurable_through hS).comp measurable_fst).aemeasurable
  have hst := hM.2.2 ψT univ MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ] at hst
  rw [h1, ← integral_map hX.aemeasurable hG.aestronglyMeasurable, hlaw,
    integral_map hT hG.aestronglyMeasurable]
  have h3 := char_word (κ := paired q w) measurable_snd (IGBlueprint.Lib.N4_1.paired_snd' hq hw.1) ψT
  exact hst.symm.trans h3

/-- One cell: its factor has a measurable version in its piece of the path, and its mean is the factor of the held
field on the cell. -/
theorem one_cell {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (Mf : Word → Set Sph → Curve → ℂ → ℝ)
    (hMf : ∀ w S, w.ready → IsClosed S → StoppedMean q w S (Mf w S))
    {V : Set ℂ} {W : Curve → Set ℂ} (ν : Measure Curve) [IsProbabilityMeasure ν] (C : Cells q V W ν) (i : C.ι)
    (m : ℂ → ℝ) (m' : Curve → ℂ → ℝ)
    (hmeans : ∀ᵐ B ∂ν, ∀ᵐ z ∂volume.restrict (C.U i),
      m' B z = m z + (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - (C.w i).mean q (C.g i z)))
    (int : LocallyIntegrable m) (int' : ∀ᵐ B ∂ν, LocallyIntegrable (m' B))
    (hfin : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ →
      IGBlueprint.E3Green.N (C.U i) (QuantumZipper.testMeasPos ρ) < ⊤)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφs : HasCompactSupport φ) :
    (∃ h : Curve → ℂ, Measurable h ∧ ∀ᵐ B ∂ν, charGaussian (∫ z in C.U i, m' B z * φ z)
        (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) = h (C.X i B)) ∧
      ∫ B, charGaussian (∫ z in C.U i, m' B z * φ z)
          (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) ∂ν =
        charGaussian (∫ z in C.U i, m z * φ z) (greenCov (C.U i) φ φ) := by
  have hSM := hMf (C.w i) (C.S i) (C.ready i) (C.closed i)
  have hφc : Continuous φ := hφ.continuous
  have hU : MeasurableSet (C.U i) := (C.isOpen i).measurableSet
  -- The mean of the word is continuous and bounded in the half plane.
  have hn : ContinuousOn ((C.w i).mean q) QuantumZipper.H := fun z hz =>
    ((IGBlueprint.Lib.N4_1.mean_spec' q (C.w i)).1 z hz).1.continuousAt.continuousWithinAt
  obtain ⟨Cb, hCb⟩ := (IGBlueprint.Lib.N4_1.mean_spec' q (C.w i)).2.1
  have hgood : ∀ᵐ B ∂ν, LocallyIntegrableOn (Mf (C.w i) (C.S i) (C.X i B)) QuantumZipper.H ∧
      IntegrableOn (fun z => Mf (C.w i) (C.S i) (C.X i B) (C.g i z) * φ z) (C.U i) := by
    filter_upwards [hmeans, int'] with B hB hB'
    exact cell_good (C.hf i) (C.hg i) (C.gf i) ((C.w i).mean q) (Mf (C.w i) (C.S i) (C.X i B)) m (m' B)
      hn hCb int hB' hB φ hφc hφs
  have hmi : IntegrableOn (fun z => (C.w i).mean q (C.g i z) * φ z) (C.U i) :=
    bdd_comp_int (C.hg i) hn hCb (hφc.integrable_of_hasCompactSupport hφs)
  have hai : IntegrableOn (fun z => ((C.w i).mean q (C.g i z) - m z) * φ z) (C.U i) :=
    (hmi.sub (int_mul int hφc hφs).integrableOn).congr_fun (fun z _ => by
      show (C.w i).mean q (C.g i z) * φ z - m z * φ z = ((C.w i).mean q (C.g i z) - m z) * φ z
      ring) hU
  obtain ⟨h, hhm, hh⟩ := cell_version (C.hf i) (C.hg i) (C.gf i) (Mf (C.w i) (C.S i)) hSM.1
    (fun z => (C.w i).mean q (C.g i z) - m z) φ hφ hai
  -- The mean on the cell, written through the chart.
  have hinner : ∀ B, (∀ᵐ z ∂volume.restrict (C.U i),
      m' B z = m z + (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - (C.w i).mean q (C.g i z))) →
      ∫ z in C.U i, m' B z * φ z = ∫ z in C.U i,
        (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - ((C.w i).mean q (C.g i z) - m z)) * φ z :=
    fun B hB => integral_congr_ae (hB.mono fun z hz => by simp only [hz]; ring)
  refine ⟨⟨h, hhm, ?_⟩, ?_⟩
  · filter_upwards [hgood, hmeans] with B hB hB'
    rw [hh (C.X i B) hB.1 hB.2, hinner B hB']
  · have hid : ∀ ψ ∈ QuantumZipper.zeroSpace QuantumZipper.H,
        ∫ B, charGaussian (∫ w, Mf (C.w i) (C.S i) (C.X i B) w * ψ w)
          (QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ pt ⁻¹' (C.X i B).trace) ψ ψ) ∂ν =
        charGaussian (∫ w, (C.w i).mean q w * ψ w) (QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ) :=
      fun ψ hψ => stopped_identity hq.1 (C.ready i) (C.closed i) hSM ν (C.X i) (C.meas i) (C.law i)
        (hgood.mono fun B hB => hB.1) ψ hψ
    have hci := IGBlueprint.E3Chart.chart_identity ν (C.hf i) (C.hg i) (C.gf i) (C.fg i) hfin
      (fun B => pt ⁻¹' (C.X i B).trace) (fun B => IGBlueprint.Lib.N9_8.isClosed_finiteTrace (C.X i B))
      (fun B => Mf (C.w i) (C.S i) (C.X i B)) ((C.w i).mean q) (fun z => (C.w i).mean q (C.g i z) - m z)
      hid φ hφ hφs (hgood.mono fun B hB => hB.2) hmi hai
    have hl : ∫ B, charGaussian (∫ z in C.U i, m' B z * φ z)
          (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) ∂ν =
        ∫ B, charGaussian (∫ z in C.U i,
          (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - ((C.w i).mean q (C.g i z) - m z)) * φ z)
          (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) ∂ν :=
      integral_congr_ae (hmeans.mono fun B hB => by simp only [hinner B hB])
    have hr : ∫ z in C.U i, ((C.w i).mean q (C.g i z) - ((C.w i).mean q (C.g i z) - m z)) * φ z =
        ∫ z in C.U i, m z * φ z :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [sub_sub_cancel])
    rw [hl, ← hr]
    exact hci

end Piece

theorem cells_identity {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (Mf : Word → Set Sph → Curve → ℂ → ℝ)
    (hMf : ∀ w S, w.ready → IsClosed S → StoppedMean q w S (Mf w S))
    {V : Set ℂ} {W : Curve → Set ℂ} (ν : Measure Curve) [IsProbabilityMeasure ν] (C : Cells q V W ν)
    (m : ℂ → ℝ) (m' : Curve → ℂ → ℝ) (hV : FieldData V m)
    (means : ∀ᵐ B ∂ν, (∀ i, ∀ᵐ z ∂volume.restrict (C.U i),
        m' B z = m z + (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - (C.w i).mean q (C.g i z))) ∧
      ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ⋃ i, C.U i → m' B z = m z)
    (int : LocallyIntegrable m) (int' : ∀ᵐ B ∂ν, LocallyIntegrable (m' B)) (φ : PlaneTest) :
    ∫ B, charGaussian (regular ⊤ (m' B) φ) (greenCov (W B) φ φ) ∂ν =
      charGaussian (regular ⊤ m φ) (greenCov V φ φ) := by
  classical
  obtain ⟨⟨hVo, hVa⟩, -⟩ := hV
  have :=C.countable
  have hφc : Continuous φ := φ.contDiff.continuous
  have hφs : HasCompactSupport φ := φ.hasCompactSupport
  have :=IGBlueprint.E3Cells.finite_pos φ hφc hφs
  have :=IGBlueprint.E3Cells.finite_neg φ hφc hφs
  -- Every open set inside `V` has finite energy against continuous tests of compact support.
  have hfin : ∀ A : Set ℂ, A ⊆ V → ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ →
      IGBlueprint.E3Green.N A (QuantumZipper.testMeasPos ρ) < ⊤ := fun A hA ρ hρ hs =>
    (IGBlueprint.E3Green.N_mono hA _).trans_lt (IGBlueprint.E3Cells.N_lt_top_adm hVo hVa ρ hρ hs)
  have hfin2 : ∀ A : Set ℂ, A ⊆ V → IGBlueprint.E3Green.N A (QuantumZipper.testMeasPos φ) < ⊤ ∧
      IGBlueprint.E3Green.N A (QuantumZipper.testMeasNeg φ) < ⊤ := fun A hA =>
    ⟨hfin A hA φ hφc hφs, by
      rw [IGBlueprint.E3Cells.testMeasNeg_eq]
      exact hfin A hA _ hφc.neg hφs.neg⟩
  have hnn : ∀ A : Set ℂ, A ⊆ V → 0 ≤ greenCov A φ φ := fun A hA =>
    IGBlueprint.E3Cells.cov_self_nonneg A φ (hfin2 A hA).1 (hfin2 A hA).2
  have hTV : (⋃ i, C.U i) ⊆ V := iUnion_subset C.sub
  -- The cells one by one.
  have hcell := fun i => Piece.one_cell hq Mf hMf ν C i m m' (means.mono fun B hB => hB.1 i) int int'
    (fun ρ hρ hs => hfin (C.U i) (C.sub i) ρ hρ hs) φ φ.contDiff hφs
  choose h hh hhv using fun i => (hcell i).1
  -- For almost every moving path, the integrand splits into the rest of `V` and the cells.
  have hA : ∀ᵐ B ∂ν, charGaussian (regular ⊤ (m' B) φ) (greenCov (W B) φ φ) =
      charGaussian (∫ z in (⋃ i, C.U i)ᶜ, m z * φ z) (greenCov (V \ ⋃ i, C.U i) φ φ) *
        charGaussian (∫ z in ⋃ i, C.U i, m' B z * φ z)
          (greenCov (⋃ i, C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) ∧
      HasProd (fun i => charGaussian (∫ z in C.U i, m' B z * φ z)
          (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ))
        (charGaussian (∫ z in ⋃ i, C.U i, m' B z * φ z)
          (greenCov (⋃ i, C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ)) := by
    filter_upwards [means, int', C.moved] with B hB hB' hmov
    rw [IGBlueprint.Lib.N25_2.regular_apply (W := ⊤) (hB'.locallyIntegrableOn _) φ, hmov]
    exact Piece.split_cells C.U C.isOpen C.disj C.sub C.rest
      (fun i => C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace))
      (fun i => Piece.isOpen_cut (C.isOpen i) (C.hg i).diffOn.continuousOn (C.X i B))
      (fun i => sdiff_subset) φ hφc hφs hfin2 m (m' B) (Piece.int_mul hB' hφc hφs) hB.2
  -- The same splitting for the held field.
  have hR := Piece.split_cells C.U C.isOpen C.disj C.sub C.rest C.U C.isOpen (fun i => subset_rfl) φ hφc hφs
    hfin2 m m (Piece.int_mul int hφc hφs) (Eventually.of_forall fun z _ => rfl)
  -- The product over the cells, by independence.
  have hP := Piece.glue_versions ν C.X C.meas C.indep h hh
    (fun i B => charGaussian (∫ z in C.U i, m' B z * φ z)
      (greenCov (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ)) hhv
    (fun i => Eventually.of_forall fun B => IGBlueprint.E3Cells.norm_charGaussian_le
      (hnn (C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) (sdiff_subset.trans (C.sub i))))
    (fun B => charGaussian (∫ z in ⋃ i, C.U i, m' B z * φ z)
      (greenCov (⋃ i, C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ)) (hA.mono fun B hB => hB.2)
    (fun i => charGaussian (∫ z in C.U i, m z * φ z) (greenCov (C.U i) φ φ)) (fun i => (hcell i).2)
    (charGaussian (∫ z in ⋃ i, C.U i, m z * φ z) (greenCov (⋃ i, C.U i) φ φ)) hR.2
  calc ∫ B, charGaussian (regular ⊤ (m' B) φ) (greenCov (W B) φ φ) ∂ν
      = ∫ B, charGaussian (∫ z in (⋃ i, C.U i)ᶜ, m z * φ z) (greenCov (V \ ⋃ i, C.U i) φ φ) *
          charGaussian (∫ z in ⋃ i, C.U i, m' B z * φ z)
            (greenCov (⋃ i, C.U i \ C.g i ⁻¹' (pt ⁻¹' (C.X i B).trace)) φ φ) ∂ν :=
        integral_congr_ae (hA.mono fun B hB => hB.1)
    _ = charGaussian (∫ z in (⋃ i, C.U i)ᶜ, m z * φ z) (greenCov (V \ ⋃ i, C.U i) φ φ) *
          charGaussian (∫ z in ⋃ i, C.U i, m z * φ z) (greenCov (⋃ i, C.U i) φ φ) := by
        rw [integral_const_mul, hP]
    _ = charGaussian (regular ⊤ m φ) (greenCov V φ φ) := by
        rw [IGBlueprint.Lib.N25_2.regular_apply (W := ⊤) (int.locallyIntegrableOn _) φ]
        conv_rhs => rw [← Set.sdiff_union_of_subset hTV]
        exact hR.1.symm

end IGBlueprint.E3
