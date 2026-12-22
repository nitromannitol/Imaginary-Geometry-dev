import IGBlueprint.Lib.N22_1Kern

/-!
# Node 22.1: the conditional law of the ray is unchanged by shifts off the trace

* `proper_shift`: a bounded function of the proper field whose weighted characters transform under
  all `t Lθ` as those of the field is unchanged by the shift by `θ`;
* `shift_null`: the shift by `θ` keeps the null sets of the proper field;
* `cond_ray_shift`: at a stop `τ`, the conditional mean of a function `v` of the record given the
  field on `O` is unchanged by the shift by a smooth `θ` whose support avoids the trace where `v`
  does not vanish.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin LQGMetric.MarkovHarm

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

section Law

variable {W : Measure (Fld U)}

theorem tilt_map (hU : properData U m) (hG : GFF W id m) (θ : zsSub (U : Set ℂ)) (t : ℝ) :
    (W.withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m θ t g)).map
      (fun g => g + (-t) • regular U θ.1) = W := by
  have h1 := gff_map_eq hU (N26_1Fin.gff_tilt hU.1.2 (locallyIntegrableOn_of_proper hU) hG θ t)
  have h2 := gff_map_eq hU hG
  rw [Measure.map_id] at h2
  exact h1.trans h2.symm

theorem measurable_dens (θ : zsSub (U : Set ℂ)) (t : ℝ) :
    Measurable fun g : Fld U => N26_1Fin.dens m θ t g :=
  Real.measurable_exp.comp (((measurable_distOn_apply _).const_mul t).add_const _)

/-- **Null sets are kept by the shift.** -/
theorem shift_null (hU : properData U m) (hG : GFF W id m) (θ : zsSub (U : Set ℂ))
    {q : Fld U → Prop} (h : ∀ᵐ g ∂W, q g) : ∀ᵐ g ∂W, q (g + regular U θ.1) := by
  have h1 := tilt_map hU hG θ (-1)
  have hm : Measurable fun g : Fld U => g + (-(-1 : ℝ)) • regular U θ.1 := N25_2.measurable_add_fld _
  rw [← h1] at h
  have h2 := ae_of_ae_map hm.aemeasurable h
  have hac : W ≪ W.withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m θ (-1) g) :=
    withDensity_absolutelyContinuous' (measurable_dens θ _).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun g => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  filter_upwards [hac.ae_le h2] with g hg
  rwa [neg_neg, one_smul] at hg

/-- **Invariance under the shift by `θ`.** -/
theorem proper_shift (hU : properData U m) (hG : GFF W id m) {b : Fld U → ℂ} (hb : Measurable b)
    {C : ℝ} (hC : ∀ g, ‖b g‖ ≤ C) (θ : zsSub (U : Set ℂ))
    (h : ∀ (t : ℝ) (χ : Test U), ∫ g, cis (g (χ + t • cmTestOn θ)) * b g ∂W =
      (Real.exp (-(t ^ 2 * gradEnergy θ.1 / 2) - t * ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ g, cis (g χ) * b g ∂W) :
    ∀ᵐ g ∂W, b (g + regular U θ.1) = b g := by
  have hP : IsProbabilityMeasure W := hG.1
  have hS : Measurable fun g : Fld U => g + regular U θ.1 := N25_2.measurable_add_fld _
  have hbS : Measurable fun g => b (g + regular U θ.1) := hb.comp hS
  have hi : ∀ (φ : Test U) (f : Fld U → ℂ), Measurable f → (∀ x, ‖f x‖ ≤ C) →
      Integrable (fun x => cis (x φ) * f x) W := fun φ f hf hfC =>
    Integrable.of_bound ((measurable_cisp φ).mul hf).aestronglyMeasurable C
      (Eventually.of_forall fun x => by
        rw [norm_mul, N22_1Fin.norm_cis, one_mul]; exact hfC x)
  have h0 := ae_zero_of_char (W := W) (f := fun g => b (g + regular U θ.1) - b g)
    (Integrable.of_bound (hbS.sub hb).aestronglyMeasurable (C + C) (Eventually.of_forall fun g =>
      (norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))) fun χ => ?_
  · filter_upwards [h0] with g hg using sub_eq_zero.1 hg
  simp only [mul_sub]
  rw [integral_sub (hi χ _ hbS fun x => hC _) (hi χ _ hb hC), sub_eq_zero]
  set c := ∫ g, cis (g χ) * b g ∂W with hc
  set I := ∫ z, χ z * θ.1 z with hI
  have hXm : Measurable fun g : Fld U => g (cmTestOn θ) := measurable_distOn_apply _
  have hreg : regular U θ.1 χ = I := by
    rw [N26_1Fin.regular_zs θ.2.1.continuous]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  -- the real direction
  have hreal := exp_of_imag (μ := W) (X := fun g : Fld U => g (cmTestOn θ))
    (f := fun g => cis (g χ) * b g) hXm.aemeasurable
    (fun a => N26_1Fin.gff_exp hG (cmTestOn θ) a) ((measurable_cisp χ).mul hb).aestronglyMeasurable
    (C := C) (Eventually.of_forall fun g => by
      rw [norm_mul, N22_1Fin.norm_cis, one_mul]; exact hC g)
    (c := c) (a := gradEnergy θ.1 / 2) (b := Complex.I * I) (fun t => ?_) 1
  · -- change of variables
    have hm : Measurable fun g : Fld U => g + (-1 : ℝ) • regular U θ.1 :=
      N25_2.measurable_add_fld _
    have e1 : ∫ g, cis (g χ) * b (g + regular U θ.1) ∂W =
        ∫ g, cis ((g + (-1 : ℝ) • regular U θ.1) χ) *
          b (g + (-1 : ℝ) • regular U θ.1 + regular U θ.1)
          ∂W.withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m θ 1 g) := by
      refine Eq.trans (congrArg (fun μ : Measure (Fld U) =>
        ∫ g, cis (g χ) * b (g + regular U θ.1) ∂μ) (tilt_map hU hG θ 1).symm) ?_
      exact integral_map (f := fun g : Fld U => cis (g χ) * b (g + regular U θ.1)) hm.aemeasurable
        ((measurable_cisp χ).mul hbS).aestronglyMeasurable
    have e2 : ∀ g : Fld U, cis ((g + (-1 : ℝ) • regular U θ.1) χ) *
        b (g + (-1 : ℝ) • regular U θ.1 + regular U θ.1) = cis (-I) * (cis (g χ) * b g) := fun g => by
      have : g + (-1 : ℝ) • regular U θ.1 + regular U θ.1 = g := by
        rw [neg_one_smul, neg_add_cancel_right]
      rw [this]
      show cis (g χ + (-1) * regular U θ.1 χ) * _ = _
      rw [hreg, cis_add', neg_one_mul]; ring
    have hm0 : ∫ z, m z * cmTestOn θ z = 0 :=
      LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hU.2.2.2.2 (zsTest θ.2) θ.2.2.2
    have e3 : ∀ g : Fld U, N26_1Fin.dens m θ 1 g =
        Real.exp (g (cmTestOn θ)) * Real.exp (-(gradEnergy θ.1 / 2)) := fun g => by
      unfold N26_1Fin.dens
      rw [← Real.exp_add, hm0, show energy (points U) θ.1 = gradEnergy θ.1 from en_eq_grad θ.2]
      congr 1; ring
    have e4 : (W.withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m θ 1 g)) =
        W.withDensity fun g => ((N26_1Fin.dens m θ 1 g).toNNReal : ℝ≥0∞) := rfl
    rw [e1]
    simp only [e2]
    rw [integral_const_mul, e4, integral_withDensity_eq_integral_smul
      (measurable_dens θ 1).real_toNNReal]
    have e5 : ∀ g : Fld U, (N26_1Fin.dens m θ 1 g).toNNReal • (cis (g χ) * b g) =
        cis (g χ) * b g * Complex.exp (1 * (g (cmTestOn θ) : ℂ)) *
          (Real.exp (-(gradEnergy θ.1 / 2)) : ℂ) := fun g => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (by rw [e3]; positivity), Complex.real_smul, e3]
      push_cast; ring_nf
    simp only [e5]
    rw [integral_mul_const, hreal]
    have e6 : cis (-I) * (c * Complex.exp (gradEnergy θ.1 / 2 * (1 : ℂ) ^ 2 + Complex.I * I * 1) *
        (Real.exp (-(gradEnergy θ.1 / 2)) : ℂ)) = c * (cis (-I) *
        Complex.exp (gradEnergy θ.1 / 2 * (1 : ℂ) ^ 2 + Complex.I * I * 1) *
        (Real.exp (-(gradEnergy θ.1 / 2)) : ℂ)) := by ring
    rw [e6]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    have : ((-I : ℝ) : ℂ) * Complex.I + (gradEnergy θ.1 / 2 * (1 : ℂ) ^ 2 + Complex.I * I * 1) +
        ((-(gradEnergy θ.1 / 2) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  · have h2 := h t χ
    rw [mul_comm] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g => ?_)) (h2.trans ?_)
    · show cis (g χ) * b g * Complex.exp (t * Complex.I * g (cmTestOn θ)) = _
      rw [map_add, map_smul, smul_eq_mul, cis_add']
      have e : Complex.exp (t * Complex.I * g (cmTestOn θ)) = cis (t * g (cmTestOn θ)) := by
        unfold cis; congr 1; push_cast; ring
      rw [e]; ring
    · congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring

end Law

/-- The kernel does not see a null set of rays. -/
theorem km_congr {J : Measure (ExitPair U)} [IsProbabilityMeasure J] (hOU : O ≤ U)
    (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) {v w : PlaneRay → ℂ} (h : ∀ᵐ e ∂J.map Prod.fst, v e = w e) :
    ∀ᵐ g ∂J.map Prod.snd, km J O v (restrictField O g) = km J O w (restrictField O g) := by
  have hX : Measurable fun x : ExitPair U => restrictField O x.2 :=
    (N2_3R.measurable_restrictField hOU).comp measurable_snd
  have hY : Measurable fun x : ExitPair U => rayCode x.1 := measurable_rayCode.comp measurable_fst
  have hjoint := compProd_map_condDistrib (μ := J) hX.aemeasurable hY.aemeasurable
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hNm' : MeasurableSet {q : Fld O × RayPath | rayDecode q.2 ∉ N} :=
    (measurable_rayDecode.comp measurable_snd) hNm.compl
  have h1 : ∀ᵐ x ∂J, x.1 ∉ N :=
    ae_of_ae_map measurable_fst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0)
  have h2 : ∀ᵐ q ∂J.map fun x : ExitPair U => (restrictField O x.2, rayCode x.1),
      rayDecode q.2 ∉ N := (ae_map_iff (hX.prodMk hY).aemeasurable hNm').2 (by
    filter_upwards [h1, hgood] with x hx hg
    show rayDecode (rayCode x.1) ∉ N
    rwa [rayDecode_rayCode hg])
  rw [← hjoint] at h2
  have h3 := Measure.ae_ae_of_ae_compProd h2
  have hR := N2_3R.measurable_restrictField hOU
  rw [show (J.map fun x : ExitPair U => restrictField O x.2) =
    (J.map Prod.snd).map (restrictField O) from (Measure.map_map hR measurable_snd).symm] at h3
  filter_upwards [ae_of_ae_map hR.aemeasurable h3] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with s hs
  by_contra hne
  exact hs (hN hne)

theorem restrict_shift (hOU : O ≤ U) (g : Fld U) (θ' : zsSub (U : Set ℂ))
    (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (h : ∀ z ∈ points O, θ'.1 z = θ.1 z) :
    restrictField O (g + regular U θ'.1) = restrictField O g + regular O θ.1 := by
  refine N25_2.fld_ext fun φ => ?_
  show _ = restrictField O g φ + regular O θ.1 φ
  rw [N2_3R.restrictField_apply hOU, N2_3R.restrictField_apply hOU]
  show g _ + regular U θ'.1 _ = _
  rw [N26_1Fin.regular_zs θ'.2.1.continuous, N26_1Fin.regular_zs θ.2.1.continuous]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show θ'.1 z * asTest U φ z = θ.1 z * φ z
  rw [N4_7.asTest_apply hOU φ z]
  by_cases hz : z ∈ points O
  · rw [h z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (φ.tsupport_subset hh), mul_zero, mul_zero]

/-- **The conditional law of the ray is unchanged by shifts off the trace.** -/
theorem cond_ray_shift (hp : p.good) (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) {J : Measure (ExitPair U)} [IsProbabilityMeasure J]
    (hJ : ExitPrescription p m V J) {τ : PlaneRay → ℝ} (hτ : exitStop V J τ)
    {v : ℝ × PlaneRay → ℂ} (hv : Measurable v) (hvb : ∀ y, ‖v y‖ ≤ 1)
    (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (hθ : ∀ᵐ x ∂J, v (τ x.1, x.1.absolute (τ x.1)) ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1)) :
    ∀ᵐ x ∂J, ∫ s, v (τ (rayDecode s), (rayDecode s).absolute (τ (rayDecode s)))
        ∂rayCond J O (restrictField O x.2 + regular O θ.1) =
      ∫ s, v (τ (rayDecode s), (rayDecode s).absolute (τ (rayDecode s)))
        ∂rayCond J O (restrictField O x.2) := by
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hR := N2_3R.measurable_restrictField hOU
  have hW : J.map Prod.snd = gffLaw U m := gff_map_eq hU hJ.1
  have hG := N25_2.gff_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  rw [← hW] at hG
  -- a measurable version of the function of the record
  let w : PlaneRay → ℂ := fun e => v (τ e, e.absolute (τ e))
  have hw : AEMeasurable w (J.map Prod.fst) := hv.comp_aemeasurable
    (hτ.1.1.prodMk (aemeasurable_absolute (N26_1Fin.ae_ray hJ) hτ.1.1))
  let v₁ : PlaneRay → ℂ := fun e => if ‖hw.mk w e‖ ≤ 1 then hw.mk w e else 0
  have hv₁ : Measurable v₁ := Measurable.ite
    (measurableSet_le hw.measurable_mk.norm measurable_const) hw.measurable_mk measurable_const
  have hb₁ : ∀ e, ‖v₁ e‖ ≤ 1 := fun e => by
    by_cases he : ‖hw.mk w e‖ ≤ 1
    · rw [show v₁ e = hw.mk w e from ite_eq_left he]; exact he
    · rw [show v₁ e = 0 from ite_eq_right he, norm_zero]; exact zero_le_one
  have hvw : ∀ᵐ e ∂J.map Prod.fst, v₁ e = w e := by
    filter_upwards [hw.ae_eq_mk] with e he
    rw [show v₁ e = hw.mk w e from ite_eq_left (by rw [← he]; exact hvb _), he]
  have hvw' : ∀ᵐ x ∂J, v₁ x.1 = v (rec τ x) := ae_of_ae_map measurable_fst.aemeasurable hvw
  -- a compactly supported direction in `U`
  obtain ⟨η, hη, -, hηU, W', -, hKW, hη1⟩ := exists_mult hO.2.2.1 U.isOpen hO.2.2.2
  let θ' : zsSub (U : Set ℂ) := ⟨fun z => η z * θ.1 z,
    mul_mem_zs hη.smooth θ.2 fun z hz => hηU hz.1⟩
  have hθO : ∀ z ∈ points O, θ'.1 z = θ.1 z := fun z hz => by
    show η z * _ = _
    rw [hη1 z (hKW (subset_closure hz)), one_mul]
  have hθs : tsupport θ'.1 ⊆ tsupport θ.1 := tsupport_mul_subset_right
  -- the kernel mean is unchanged
  let b : Fld U → ℂ := fun g => km J O v₁ (restrictField O g)
  have hb : Measurable b := (measurable_km hv₁).comp hR
  have hcb : ∀ φ : Test U, ∫ g, cis (g φ) * b g ∂J.map Prod.snd =
      ∫ x, cis (x.2 φ) * v₁ x.1 ∂J := fun φ => by
    rw [map_snd (F := fun g => cis (g φ) * b g) ((measurable_cisp φ).mul hb)]
    exact (cond_rec hU hV hO hVO hJ hτ hv₁ hb₁ hv hvw' (measurable_cisp φ) (C := 1)
      fun h => (N22_1Fin.norm_cis _).le).symm
  have hinv := proper_shift hU hG hb (C := 1) (fun g => norm_km_le hb₁ _) θ' fun t χ => by
    rw [hcb, hcb]
    refine kern_dir hU hV hJ hτ (known_rec hv₁ hv hvw') (C := 1)
      (Eventually.of_forall fun x => hb₁ x.1) θ' ?_ t χ
    filter_upwards [hθ, hvw'] with x h1 h2 h3
    exact hθs.trans (h1 (by rw [← show v₁ x.1 = v (τ x.1, x.1.absolute (τ x.1)) from h2]; exact h3))
  -- the version of the function
  have hcong := km_congr (O := O) hOU (ae_good hJ) hvw
  have hcong' := shift_null hU hG θ' hcong
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hinv,
    ae_of_ae_map measurable_snd.aemeasurable hcong,
    ae_of_ae_map measurable_snd.aemeasurable hcong'] with x h1 h2 h3
  change km J O v₁ (restrictField O (x.2 + regular U θ'.1)) =
    km J O v₁ (restrictField O x.2) at h1
  rw [restrict_shift hOU x.2 θ' θ hθO] at h1 h3
  exact h3.symm.trans (h1.trans h2)

end IGBlueprint.Lib.N22_1Kern
