import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N33_2_Cover
import IGBlueprint.Lib.N33_2_Cores
import IGBlueprint.Lib.N33_2_CursorBound

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 22: the lagged lower bound for the conditional character. -/

namespace IGBlueprint.Lib.N33_2

theorem LagBound {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U) (hh : GFF P h m) (ht : e.tested P h m) (hu : Greenian U) (hr : Recorded P hs.measurableSpace (e.atTime S)) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (hv : ∀ j, let T := e.cursor j
      let Q := P.restrict {x | T x < e.T x}
      let G := readSigma Q (e.raw T)
      ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂Q,
        tsupport φ ⊆ points (e.atTime T x) →
        condExp G Q (fun y => cis (h y φ)) x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ)) (d : ℝ≥0) (hd : 0 < d) (L : MeasurableSpace Ω)
    (hL : ∀ D : Set Ω, MeasurableSet[L] D ↔ MeasurableSet[mΩ] D ∧
      ∀ t : ℝ≥0, MeasurableSet[F (t+d)] (D ∩ {x | S x ≤ (t : ℝ≥0∞)})) (φ : Test U) :
    (∫ x in {x | tsupport φ ⊆ points (e.atTime S x)}, Real.exp (-greenCov (points (e.atTime S x)) φ φ) ∂P) ≤ ∫ x in {x | tsupport φ ⊆ points (e.atTime S x)}, ‖condExp L P (fun y => cis (h y φ)) x‖ ^ 2 ∂P := by
  letI : MeasurableSpace Ω := mΩ
  set C : Set Ω := {x | tsupport φ ⊆ points (e.atTime S x)} with hC
  set R : Ω → ℂ := condExp L P (fun y => cis (h y φ)) with hR
  set g : Ω → ℝ := fun x => greenCov (points (e.atTime S x)) φ φ with hg
  set D : ℕ → ℕ → Set Ω := fun N j => {x | (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ e.cursor j x < S x + (d : ℝ≥0∞) ∧
        tsupport φ ⊆ points (e.atTime (e.cursor j) x)} with hD
  have hLm : L ≤ mΩ := fun s hsL => ((hL s).1 hsL).1
  have hw : ∀ᵐ x ∂P, e.atTime S x ≤ U := by
    filter_upwards [he.2, hl] with x hx hlx
    have hS : (((S x).toNNReal : ℝ≥0) : ℝ≥0∞) = S x := ENNReal.coe_toNNReal (ne_top_of_lt hlx)
    exact (hx.2 (S x).toNNReal (by rw [hS]; exact hlx)).1
  -- the variance at the stop has a measurable version
  obtain ⟨dim, v, r, -, hrm, -, hlim⟩ :=
    Cores P U m h hs.measurableSpace (e.atTime S) hs.measurableSpace_le hw hr hu
  set gt : Ω → ℝ := fun x => limUnder atTop (fun n : ℕ => ∑ i, (against (v (r n x) i) φ)^2) with hgt
  have hgtm : Measurable gt := by
    have h1 : ∀ n : ℕ, StronglyMeasurable fun x => ∑ i, (against (v (r n x) i) φ)^2 := fun n => by
      have : Measurable[hs.measurableSpace] ((fun k : ℕ => ∑ i, (against (v k i) φ)^2) ∘ r n) :=
        (measurable_from_nat (f := fun k : ℕ => ∑ i, (against (v k i) φ)^2)).comp (hrm n)
      exact (this.mono hs.measurableSpace_le le_rfl).stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun (n : ℕ) x => ∑ i, (against (v (r n x) i) φ)^2) h1).measurable
  have hgae : gt =ᵐ[P] g := by
    filter_upwards [hlim φ] with x hx
    exact hx.limUnder_eq
  have hg0 : ∀ᵐ x ∂P, 0 ≤ g x := by
    filter_upwards [hlim φ] with x hx
    exact ge_of_tendsto' hx fun n => Finset.sum_nonneg fun i _ => sq_nonneg _
  set f : Ω → ℝ := fun x => Real.exp (-g x) with hfdef
  have hfm : AEStronglyMeasurable f P :=
    (Real.measurable_exp.comp hgtm.neg).aestronglyMeasurable.congr
      (hgae.mono fun x hx => by simp only [hfdef, Function.comp_apply, Pi.neg_apply, hx])
  have hfb : ∀ᵐ x ∂P, ‖f x‖ ≤ 1 := hg0.mono fun x hx => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have hfi : Integrable f P := Integrable.of_bound hfm 1 hfb
  set q : Ω → ℝ := fun x => ‖R x‖ ^ 2 with hq
  have hRm : StronglyMeasurable R := stronglyMeasurable_condExp.mono hLm
  have hRb : ∀ᵐ x ∂P, ‖R x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := L) (.of_forall fun x => (norm_cis _).le)
  have hqi : Integrable q P := by
    refine Integrable.of_bound (hRm.aestronglyMeasurable.norm.pow 2) 1 (hRb.mono fun x hx => ?_)
    change ‖‖R x‖ ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hx
  -- the selected events
  have hDn : ∀ N j, j < N → NullMeasurableSet (D N j) P := by
    intro N j hj
    obtain ⟨B, ⟨B₀, hB₀, hBB⟩, hae⟩ := RawLag U P e he F hf S hs hl d hd N j hj (tsupport φ)
      φ.hasCompactSupport
    have hraw : AEMeasurable (e.raw (e.cursor j)) P := he.1.2.2.2.1 j
    refine (hraw.nullMeasurableSet_preimage hB₀).congr ?_
    rw [hBB]
    exact (eventuallyEq_set.2 hae).symm
  have hdisj : ∀ N, Pairwise (Function.onFun (AEDisjoint P) fun j : Fin N => D N j) := by
    intro N j k hjk
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hxj hxk => hjk (Fin.ext ?_))
    obtain ⟨⟨hSj, -, hminj, hfirstj⟩, -⟩ := hxj
    obtain ⟨⟨hSk, -, hmink, hfirstk⟩, -⟩ := hxk
    have he' : e.cursor j x = e.cursor k x :=
      le_antisymm (hminj k k.2 hSk) (hmink j j.2 hSj)
    rcases lt_trichotomy (j : ℕ) k with h1 | h1 | h1
    · exact absurd he' (hfirstk j h1)
    · exact h1
    · exact absurd he'.symm (hfirstj k h1)
  set E : ℕ → Set Ω := fun N => ⋃ j : Fin N, D N j with hE
  have hEn : ∀ N, NullMeasurableSet (E N) P := fun N =>
    NullMeasurableSet.iUnion fun j => hDn N j j.2
  have hsum : ∀ N (F' : Ω → ℝ), Integrable F' P →
      (∫ x in E N, F' x ∂P) = ∑ j : Fin N, ∫ x in D N j, F' x ∂P := by
    intro N F' hF'
    rw [integral_iUnion_ae (fun j : Fin N => hDn N j j.2) (hdisj N) hF'.integrableOn,
      tsum_fintype]
  have hEC : ∀ᵐ x ∂P, ∀ N, x ∈ E N → x ∈ C := by
    filter_upwards [he.2, hl] with x hx hlx N hxE
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxE
    obtain ⟨⟨hSc, hcT, -, -⟩, -, hsupp⟩ := hj
    have hTc : (((e.cursor j x).toNNReal : ℝ≥0) : ℝ≥0∞) = e.cursor j x :=
      ENNReal.coe_toNNReal (ne_top_of_lt hcT)
    obtain ⟨-, hanti, -, -⟩ := hx.2 (e.cursor j x).toNNReal (by rw [hTc]; exact hcT)
    exact hsupp.trans (hanti _ (ENNReal.toNNReal_mono (ne_top_of_lt hcT) hSc.le))
  have hCE : ∀ᵐ x ∂P, x ∈ C → ∀ᶠ N in atTop, x ∈ E N := by
    filter_upwards [he.2, hl, Cover U P e he F hf S hs hl (tsupport φ) φ.hasCompactSupport]
      with x hx hlx hcov hxC
    have hS : (((S x).toNNReal : ℝ≥0) : ℝ≥0∞) = S x := ENNReal.coe_toNNReal (ne_top_of_lt hlx)
    obtain ⟨-, hanti, hright, hvis⟩ := hx.2 (S x).toNNReal (by rw [hS]; exact hlx)
    obtain ⟨t, hSt, htT, htK⟩ := hright (tsupport φ) hxC φ.hasCompactSupport
    set t' : ℝ≥0 := min t ((S x).toNNReal + d / 2) with ht'
    have hSt' : (S x).toNNReal < t' :=
      lt_min hSt (lt_add_of_pos_right _ (half_pos hd))
    have ht'T : (t' : ℝ≥0∞) < e.T x :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) htT
    obtain ⟨j, hSj, hjt⟩ := hvis t' hSt' ht'T
    have hjd : e.cursor j x < S x + (d : ℝ≥0∞) := by
      refine lt_of_lt_of_le hjt ?_
      refine le_trans (ENNReal.coe_le_coe.2 (min_le_right _ _)) ?_
      rw [ENNReal.coe_add, hS]
      exact add_le_add le_rfl (ENNReal.coe_le_coe.2 (half_le_self zero_le))
    filter_upwards [hcov, eventually_gt_atTop j] with N hN hjN
    obtain ⟨k, hkN, hsel, hsupp⟩ := hN.1 hxC
    refine mem_iUnion.2 ⟨⟨k, hkN⟩, hsel, ?_, hsupp⟩
    exact lt_of_le_of_lt (hsel.2.2.1 j hjN (by rw [hS] at hSj; exact hSj)) hjd
  have hCn : NullMeasurableSet C P := by
    obtain ⟨B, hB, hae⟩ := hr.2 _ (CompactWindow (tsupport φ) φ.hasCompactSupport)
    exact (hs.measurableSpace_le _ hB).nullMeasurableSet.congr (eventuallyEq_set.2 hae).symm
  have hbound : ∀ N, (∫ x in E N, f x ∂P) ≤ ∫ x in C, q x ∂P := by
    intro N
    have h1 : (∫ x in E N, f x ∂P) ≤ ∫ x in E N, q x ∂P := by
      rw [hsum N f hfi, hsum N q hqi]
      exact Finset.sum_le_sum fun j _ =>
        CursorBound U P e he F hf S hs hl m h hh ht hu hr hk hv d hd L hL φ N j j.2
    refine h1.trans (setIntegral_mono_set hqi.integrableOn
      (.of_forall fun x => sq_nonneg _) ?_)
    exact hEC.mono fun x hx hxE => hx N hxE
  have htend : Tendsto (fun N => ∫ x in E N, f x ∂P) atTop (𝓝 (∫ x in C, f x ∂P)) := by
    have h1 : ∀ N, (∫ x in E N, f x ∂P) = ∫ x, (E N).indicator f x ∂P := fun N =>
      (integral_indicator₀ (hEn N)).symm
    rw [← integral_indicator₀ hCn]
    simp only [h1]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun N => hfm.indicator₀ (hEn N)) hfi.norm
      (fun N => .of_forall fun x => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [hEC, hCE] with x h2 h3
    refine tendsto_const_nhds.congr' ?_
    by_cases hxC : x ∈ C
    · filter_upwards [h3 hxC] with N hN
      rw [indicator_of_mem hN, indicator_of_mem hxC]
    · refine .of_forall fun N => ?_
      beta_reduce
      rw [indicator_of_notMem hxC, indicator_of_notMem fun h => hxC (h2 N h)]
  exact le_of_tendsto' htend hbound

end IGBlueprint.Lib.N33_2
