import IGBlueprint.Lib.N32_3FinSpB

/-!
# Node 32.3: `halfStep`

`zero_seen`: a function whose integrals against the events of the record and the characters of the readings on the window `A`
vanish has conditional mean zero given the record and the field on `A`. `halfStep`: the law of the field on the other side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N32_3FinSp
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric N30_4FinFld N2_3
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker HalfStep)

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}

/-! ### Records -/

theorem sig_le (F : Ω → X) : readSigma P F ≤ mΩ := IGBlueprint.Lib.N21_3.readSigma_le P F

theorem sig_mono {Q : Ω → Y} {Z : Ω → X} (h : Recovers P Q Z) : readSigma P Z ≤ readSigma P Q := by
  obtain ⟨-, f, hf, h1⟩ := h
  intro S hS
  obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hS
  exact N22_1Fin.mem_readSigma.2 ⟨h2, f ⁻¹' C, hf hC, by filter_upwards [h1, h3] with x a b; rw [b, ← a]; rfl⟩

/-- The σ-algebra of the record. -/
theorem known_fun {Z : Ω → X} (hZ : AEMeasurable Z P) {C : Set X} (hC : MeasurableSet C) :
    Known P (readSigma P Z) (Z ⁻¹' C) := known_of hZ hC (ae_of_all _ fun _ => Iff.rfl)

theorem known_win {Z : Ω → X} {A : Ω → Window} (h : Recovers P Z A) (i : PlaneTest) :
    Known P (readSigma P Z) {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)} := by
  obtain ⟨hZ, a, ha, h1⟩ := h
  refine known_of hZ (ha (measurableSet_subset_window i.hasCompactSupport.isCompact)) (h1.mono fun x hx => ?_)
  show _ ↔ tsupport (i : ℂ → ℝ) ⊆ points (a (Z x))
  rw [hx]; exact Iff.rfl

theorem aesm_rec {Z : Ω → X} {y : Ω → ℝ} [IsProbabilityMeasure P] (h : Recovers P Z y) :
    AEStronglyMeasurable[readSigma P Z] y P := by
  obtain ⟨hZ, g, hg, h1⟩ := h
  refine (N22_1Fin.aesm_of_known (hg.comp_aemeasurable hZ) fun B hB => ?_).congr h1
  exact known_of hZ (hg hB) (ae_of_all _ fun _ => Iff.rfl)

theorem aesm_gc [IsProbabilityMeasure P] {Z : Ω → X} {A : Ω → Window} (h : Recovers P Z A) (φ : PlaneTest) :
    AEStronglyMeasurable[readSigma P Z] (fun x => greenCov (points (A x)) φ φ) P := by
  obtain ⟨hZ, a, ha, h1⟩ := h
  exact aesm_rec ⟨hZ, fun z => greenCov (points (a z)) φ φ, (N25_4Fin.measurable_gc φ).comp ha, h1.mono fun x hx => by
    show greenCov (points (a (Z x))) φ φ = _
    rw [hx]⟩

/-! ### The record and the field on a window -/

theorem seen_aem {Z : Ω → X} {A : Ω → Window} {H : Ω → PlaneField} (h : Recovers P Z A) (hH : AEMeasurable H P) :
    AEMeasurable (Seen Z A H) P := by
  obtain ⟨hZ, a, ha, h1⟩ := h
  exact aem_off hZ ha (h1.mono fun x hx => hx.symm) (ae_of_all _ fun x => le_top) hH

omit mΩ in
theorem read_rd (A : Ω → Window) (H : Ω → PlaneField) (x : Ω) (i : PlaneTest) :
    (⟨A x, restrictField (A x) (H x)⟩ : Patch).read i = rd A H x i := by
  unfold rd
  by_cases h : tsupport (i : ℂ → ℝ) ⊆ points (A x)
  · rw [read_cut le_top _ _ h, asTest_self, ite_eq_left h]
  · rw [ite_eq_right h]; exact ite_eq_right h

theorem rd_known [IsProbabilityMeasure P] {Z : Ω → X} {A : Ω → Window} {H : Ω → PlaneField} (h : Recovers P Z A)
    (hH : AEMeasurable H P) (i : PlaneTest) :
    AEStronglyMeasurable[readSigma P (Seen Z A H)] (fun x => rd A H x i) P :=
  aesm_rec ⟨seen_aem h hH, fun q => q.2.read i, (measurable_patch_read i).comp measurable_snd,
    ae_of_all _ fun x => read_rd A H x i⟩

theorem seen_fst {Z : Ω → X} {A : Ω → Window} {H : Ω → PlaneField} (h : Recovers P Z A) (hH : AEMeasurable H P) :
    Recovers P (Seen Z A H) Z :=
  ⟨seen_aem h hH, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩

theorem cut_meas {α : Type} [MeasurableSpace α] {a : X → Window} (ha : Measurable a) {z : α → X} {k : α → PlaneField}
    (h : Measurable fun x => (z x, rd (fun x => a (z x)) k x)) : Measurable fun x => (z x, cutP ⊤ (a (z x), k x)) := by
  have b2 := measurable_fst.comp h
  refine Measurable.prodMk b2 (measurable_patch_iff.2 ⟨(measurable_inf ⊤).comp (ha.comp b2), fun i => ?_⟩)
  have e : (fun x => (cutP ⊤ (a (z x), k x)).read i) = fun x => rd (fun x => a (z x)) k x i := by
    funext x
    rw [cutP_eq le_top]
    exact read_rd (fun x => a (z x)) k x i
  rw [e]
  exact (measurable_pi_apply i).comp (measurable_snd.comp h)

/-- **Conditional mean zero given the record and the field on a window.** -/
theorem zero_seen [IsProbabilityMeasure P] {Z : Ω → X} {A : Ω → Window} {H : Ω → PlaneField} (h : Recovers P Z A)
    (hH : AEMeasurable H P) {q : Ω → ℂ} (hq : Integrable q P)
    (h0 : ∀ B, MeasurableSet B → ∀ (J : Finset PlaneTest) (a : PlaneTest → ℝ),
      ∫ x, wt (Z ⁻¹' B) x * q x * cis (∑ i ∈ J, a i * rd A H x i) ∂P = 0) :
    P[q | readSigma P (Seen Z A H)] =ᵐ[P] 0 := by
  obtain ⟨hZ, a, ha, h1⟩ := h
  have hs := seen_aem ⟨hZ, a, ha, h1⟩ hH
  let Z' := hZ.mk Z
  let H' := hH.mk H
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hH' : Measurable H' := hH.measurable_mk
  let W : Ω → PlaneTest → ℝ := rd (fun x => a (Z' x)) H'
  have hW : Measurable W := measurable_pi_iff.2 fun i =>
    Measurable.ite ((ha.comp hZ') (measurableSet_subset_window i.hasCompactSupport.isCompact))
      ((measurable_distOn_apply i).comp hH') measurable_const
  have hall : ∀ᵐ x ∂P, Z x = Z' x ∧ H x = H' x ∧ A x = a (Z' x) := by
    filter_upwards [hZ.ae_eq_mk, hH.ae_eq_mk, h1] with x b1 b2 b3
    exact ⟨b1, b2, by rw [← b3, b1]⟩
  have hWe : ∀ᵐ x ∂P, ∀ i, rd A H x i = W x i := hall.mono fun x ⟨_, b2, b3⟩ i => by
    show (if _ then _ else _) = if _ then _ else _
    simp only [b2, b3]
  -- the integrals on the events of the raw observation
  have key : ∀ D, MeasurableSet[observed fun x => (Z' x, W x)] D → ∫ x in D, q x ∂P = 0 := fun D hD => by
    refine zeroC hZ' hW (fun (p : Finset PlaneTest × (PlaneTest → ℝ)) w => cis (∑ i ∈ p.1, p.2 i * w i)) (fun p => ?_)
      (fun p w => (norm_cis _).le) (fun p => ⟨(p.1, fun i => -p.2 i), fun w => ?_⟩) (fun μ ν _ _ h => law_reads h) hq
      (fun B hB p => ?_) hD
    · exact measurable_cis.comp (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      unfold cis
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    · rw [← h0 B hB p.1 p.2]
      refine integral_congr_ae ?_
      filter_upwards [hall, hWe] with x b1 b2
      simp only [b2]
      rw [show wt (Z' ⁻¹' B) x = wt (Z ⁻¹' B) x from by
        show wt B (Z' x) = wt B (Z x)
        rw [b1.1]]
  -- the record and the patch are functions of the raw observation
  have hobs : Measurable[observed fun x => (Z' x, W x)] fun x => (Z' x, cutP ⊤ (a (Z' x), H' x)) :=
    @cut_meas X _ Ω (observed fun x => (Z' x, W x)) a ha Z' H' (comap_measurable _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sig_le _) hq (fun _ _ _ => integrableOn_zero) (fun D hD _ => ?_)
    aestronglyMeasurable_zero).symm
  obtain ⟨-, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hD
  have e : D =ᵐ[P] (fun x => (Z' x, cutP ⊤ (a (Z' x), H' x))) ⁻¹' C := by
    filter_upwards [h2, hall] with x b1 ⟨b2, b3, b4⟩
    refine propext (b1.trans ?_)
    show Seen Z A H x ∈ C ↔ (Z' x, cutP ⊤ (a (Z' x), H' x)) ∈ C
    rw [cutP_eq le_top]
    unfold Seen
    rw [b2, b3, b4]
  refine Eq.trans ?_ ((setIntegral_congr_set e).trans (key _ (hobs hC))).symm
  exact integral_zero _ _

/-- **The law of the field on the other side.** -/
theorem halfStep : HalfStep := by
  intro Ω X _ _ P _ Z H M O A B hH hA hB hK hP φ
  have hZ := hA.1
  have hG := sig_le (P := P) Z
  let S := {x | tsupport (φ : ℂ → ℝ) ⊆ points (B x)}
  have hS : Wgt P (readSigma P Z) (wt S) := Wgt.event (known_win hB φ)
  let f : Ω → ℂ := fun x => cis ((H x - M x) φ)
  let g : Ω → ℂ := fun x => ev (greenCov (points (B x)) φ φ)
  have hf : Integrable f P :=
    (Wgt.char (G := inferInstance) (((pair_aem hH φ).sub (pair_aem hK.law.1 φ)).aestronglyMeasurable)).int
  have hg : Wgt P (readSigma P Z) g := Wgt.var (aesm_gc hB φ)
  have hZG := sig_mono (seen_fst hA hH)
  have h1 : P[fun x => wt S x * (f x - g x) | readSigma P (Seen Z A H)] =ᵐ[P] 0 := by
    refine zero_seen hA hH ((hS.mono hG).int_mul (hf.sub (hg.mono hG).int)) fun C hC J a => ?_
    rw [← half_many hG hH hK.law hK.adm hP (φ := φ) (aesm_gc hB φ) (known_win hA) a J
      (fun x => wt (Z ⁻¹' C) x * wt S x) 0 ((Wgt.event (known_fun hZ hC)).mul hS) ?_ ?_]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show _ = _ * (f x - g x) * _
      simp only [map_zero]
      rw [show cis 0 = 1 by simp [cis]]
      ring
    · refine ae_of_all _ fun x h => ?_
      by_contra h'
      exact right_ne_zero_of_mul h (wt_not h')
    · refine ae_of_all _ fun x _ => ?_
      rw [show ((0 : PlaneTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := readSigma P (Seen Z A H))
    (ContinuousLinearMap.mul ℝ ℂ) (hS.mono hZG).1 ((hS.mono hG).int_mul (hf.sub (hg.mono hG).int)) (hf.sub (hg.mono hG).int)
  have h3 := condExp_sub hf (hg.mono hG).int (readSigma P (Seen Z A H))
  have h4 := condExp_of_aestronglyMeasurable' (sig_le (P := P) (Seen Z A H)) (hg.mono hZG).1 (hg.mono hG).int
  filter_upwards [h1, h2, h3, h4, hK.adm, hP] with x a1 a2 a3 a4 a5 a6 hx
  have b1 : wt S x * (P[f - g | readSigma P (Seen Z A H)]) x = 0 := a2.symm.trans a1
  rw [wt_mem (show x ∈ S from hx), one_mul, a3, Pi.sub_apply, a4, sub_eq_zero] at b1
  refine b1.trans ?_
  show ev _ = _
  rw [char_ev _ (gc_nonneg (adm_parts a5 a6).2 φ), show cis 0 = 1 by simp [cis], one_mul]

end IGBlueprint.Lib.N32_3FinSp
