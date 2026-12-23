import IGBlueprint.Lib.N25_1FinSrv

/-!
# Node 25.1: vectors chosen from the germ

A Hilbert-space vector off the wall, chosen among countably many ones by a variable known from the
germ, is read by the isometry as a conditionally Gaussian variable (`cg_count`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

theorem germ_le : germ b P h Z A ≤ mΩ := by
  refine (iInf_le _ 0).trans ?_
  rw [readSigma_eq]; exact cmp_le

theorem known_inter {S T : Set Ω} (hS : Known P L S) (hT : Known P L T) : Known P L (S ∩ T) :=
  @MeasurableSet.inter Ω (Com L P) _ _ hS hT

theorem known_univ : Known P L univ := ⟨univ, @MeasurableSet.univ _ L, ae_of_all _ fun _ => Iff.rfl⟩

/-- Events of the record belong to the germ. -/
theorem known_record (hR : Recovers P Z A) {C : Set E} (hC : MeasurableSet C) :
    Known P (germ b P h Z A) {x | Z x ∈ C} := by
  obtain ⟨g, hg, hgZ⟩ := hR.1
  refine ⟨g ⁻¹' C, ?_, hgZ.mono fun x hx => by show Z x ∈ C ↔ g x ∈ C; rw [hx]⟩
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  rw [readSigma_eq]
  refine ⟨hg hC, (fun x => (Z x, germPatch b (h x) (A x) n)) ⁻¹' (C ×ˢ univ),
    ⟨_, hC.prod MeasurableSet.univ, rfl⟩, hgZ.mono fun x hx => ?_⟩
  show g x ∈ C ↔ Z x ∈ C ∧ True
  rw [hx, and_true]

theorem known_pk_germ (hR : Recovers P Z A) (n : ℕ) (D : Fam) :
    Known P (germ b P h Z A) {x | pk (b.wall (A x)) n = D} := by
  obtain ⟨C, hC, hCA⟩ := known_pk (b := b) hR n D
  exact known_congr hCA (known_record hR hC)

theorem out_eq {V : Window} {n : ℕ} {D : Fam} (hD : pk (b.wall V) n = D) :
    out b.U V n = offc b.U n D.1 := by
  have : picks (b.wall V) n = D.1 := congrArg Subtype.val hD
  show offc b.U n (picks (b.wall V) n) = _
  rw [this]

theorem cis_smul_L [IsProbabilityMeasure P] (L : HH →L[ℝ] Lp ℝ 2 P) (s : ℝ) (v : HH) :
    ∀ᵐ x ∂P, cis (s * L v x) = cis (L (s • v) x) := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul s (L v)] with x hx
  rw [hx]; rfl

/-- **Vectors chosen from the germ.** -/
theorem cg_count [IsProbabilityMeasure P] (F : Fd b P h r) (sv : Srv b P h Z A) {I : Type}
    [Countable I] {κ : Ω → I} (hκ : ∀ i, Known P (germ b P h Z A) {x | κ x = i}) (V : I → HH)
    (m : ℕ) (hV : ∀ᵐ x ∂P, V (κ x) ∈ rg (out b.U (A x) m)) :
    CG P (germ b P h Z A) (fun x => F.iso.L (V (κ x)) x) fun x => ‖V (κ x)‖ ^ 2 := by
  have hG : germ b P h Z A ≤ mΩ := germ_le
  have hmeas : AEMeasurable (fun x => F.iso.L (V (κ x)) x) P := by
    refine aem_of_com (L := mΩ) le_rfl (com_glue (L := mΩ)
      (fun i => com_mono hG _ (hκ i)) (f := fun i x => F.iso.L (V i) x) fun i => ?_)
    exact measurable_com_of_aesm (aemeasurable_Lp _).aestronglyMeasurable
  have hvm : AEStronglyMeasurable[germ b P h Z A] (fun x => ‖V (κ x)‖ ^ 2) P :=
    aesm_of_com hG (com_glue hκ (f := fun i _ => ‖V i‖ ^ 2) fun i => measurable_const)
  refine ⟨hmeas, hvm, ae_of_all _ fun x => sq_nonneg _, fun s S hS => ?_⟩
  -- the pieces
  let T : I × Fam → Set Ω := fun j => {x | pk (b.wall (A x)) m = j.2 ∧ x ∈ S ∩ {x | κ x = j.1}}
  have hSi : ∀ i, Known P (germ b P h Z A) (S ∩ {x | κ x = i}) := fun i =>
    known_inter ⟨S, hS, ae_of_all _ fun _ => Iff.rfl⟩ (hκ i)
  have hT : ∀ j, NullMeasurableSet (T j) P := fun j =>
    nullMeasurable_of_known hG (known_inter (known_pk_germ sv.red m j.2) (hSi j.1))
  have hU : S = ⋃ j, T j := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨(κ x, pk (b.wall (A x)) m), rfl, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : Pairwise (Function.onFun (AEDisjoint P) T) := fun i j hij => by
    refine Disjoint.aedisjoint (disjoint_left.2 fun x hx hx' => hij (Prod.ext ?_ ?_))
    · exact hx.2.2.symm.trans hx'.2.2
    · exact hx.1.symm.trans hx'.1
  have hi1 : Integrable (fun x => cis (s * F.iso.L (V (κ x)) x)) P :=
    integrable_cis (hmeas.const_mul s)
  have hi2 : Integrable (fun x => ((Real.exp (-(s ^ 2 * ‖V (κ x)‖ ^ 2 / 2)) : ℝ) : ℂ)) P := by
    have hc : Continuous fun y : ℝ => ((Real.exp (-(s ^ 2 * y / 2)) : ℝ) : ℂ) := by fun_prop
    refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hvm.mono hG)) 1
      (ae_of_all _ fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have : 0 ≤ s ^ 2 * ‖V (κ x)‖ ^ 2 := by positivity
                                    linarith)
  rw [hU, integral_iUnion_ae hT hd hi1.integrableOn, integral_iUnion_ae hT hd hi2.integrableOn]
  refine tsum_congr fun j => ?_
  by_cases hj : V j.1 ∈ rg (offc b.U m j.2.1)
  · have h1 : ∫ x in T j, cis (s * F.iso.L (V (κ x)) x) ∂P =
        ∫ x in T j, cis (F.iso.L (s • V j.1) x) ∂P := by
      refine setIntegral_congr_ae₀ (hT j) ?_
      filter_upwards [cis_smul_L F.iso.L s (V j.1)] with x hx hxT
      have h2 : κ x = j.1 := hxT.2.2
      rw [h2, hx]
    have h3 : ∫ x in T j, ((Real.exp (-(s ^ 2 * ‖V (κ x)‖ ^ 2 / 2)) : ℝ) : ℂ) ∂P =
        ∫ x in T j, egau (‖s • V j.1‖ ^ 2) ∂P := by
      refine setIntegral_congr_ae₀ (hT j) (ae_of_all _ fun x hxT => ?_)
      have h2 : κ x = j.1 := hxT.2.2
      rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; rfl
    rw [h1, h3, setIntegral_const]
    exact star F sv (hSi j.1) m j.2 (Submodule.smul_mem _ s hj)
  · have h0 : P (T j) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hV)
      show ¬ V (κ x) ∈ rg (out b.U (A x) m)
      have h2 : κ x = j.1 := hx.2.2
      rw [h2, out_eq hx.1]; exact hj
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, integral_zero_measure]

end IGBlueprint.Lib.N25_1Fin
