import IGBlueprint.Lib.N22_1KernLocB
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N26_1FinLabel

/-!
# Node 22.1: the conditional law of the ray depends on the field near the exit window

Under an exit law `J` for `V`, the conditional mean of a bounded function of the ray given the
proper field on `U` is the integral of that function against `rayCond J O`, the conditional law
given the field on a window `O` around the closure of `V` (`cond_ray`). The same holds for functions
of the record at a stop (`cond_rec`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- the mean of a function of the ray given the field on `O` -/
def km (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) (v : PlaneRay → ℂ) (y : Fld O) :
    ℂ := ∫ s, v (rayDecode s) ∂rayCond J O y

section Kernel

variable {J : Measure (ExitPair U)} [IsProbabilityMeasure J] {v : PlaneRay → ℂ}

theorem measurable_km (hv : Measurable v) : Measurable (km J O v) := by
  have h : StronglyMeasurable fun q : Fld O × RayPath => v (rayDecode q.2) :=
    (hv.comp (measurable_rayDecode.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := rayCond J O)).measurable

theorem norm_km_le (hvb : ∀ e, ‖v e‖ ≤ 1) (y : Fld O) : ‖km J O v y‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun s => hvb _)).trans ?_
  simp

/-- **Integration against the conditional law.** -/
theorem integral_km (hOU : O ≤ U) (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) (hv : Measurable v)
    (hvb : ∀ e, ‖v e‖ ≤ 1) {f : Fld O → ℂ} (hf : Measurable f) {C : ℝ} (hfb : ∀ y, ‖f y‖ ≤ C) :
    ∫ x, f (restrictField O x.2) * v x.1 ∂J =
      ∫ x, f (restrictField O x.2) * km J O v (restrictField O x.2) ∂J := by
  have hX : Measurable fun x : ExitPair U => restrictField O x.2 :=
    (N2_3R.measurable_restrictField hOU).comp measurable_snd
  have hY : Measurable fun x : ExitPair U => rayCode x.1 := measurable_rayCode.comp measurable_fst
  have hjoint := compProd_map_condDistrib (μ := J) hX.aemeasurable hY.aemeasurable
  let F : Fld O × RayPath → ℂ := fun q => f q.1 * v (rayDecode q.2)
  have hF : Measurable F := (hf.comp measurable_fst).mul
    (hv.comp (measurable_rayDecode.comp measurable_snd))
  have hFi : Integrable F ((J.map fun x : ExitPair U => restrictField O x.2) ⊗ₘ rayCond J O) := by
    have : IsProbabilityMeasure (J.map fun x : ExitPair U => restrictField O x.2) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    refine Integrable.of_bound hF.aestronglyMeasurable (C * 1) (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul (hfb _) (hvb _) (norm_nonneg _) ((norm_nonneg _).trans (hfb q.1))
  have e1 : ∫ x, f (restrictField O x.2) * v x.1 ∂J =
      ∫ q, F q ∂((J.map fun x : ExitPair U => restrictField O x.2) ⊗ₘ rayCond J O) := by
    refine Eq.trans ?_ (congrArg (fun μ => ∫ q, F q ∂μ) hjoint).symm
    rw [integral_map (hX.prodMk hY).aemeasurable hF.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hgood] with x hx
    show _ = f _ * v (rayDecode (rayCode x.1))
    rw [rayDecode_rayCode hx]
  rw [e1, Measure.integral_compProd hFi, integral_map hX.aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact integral_const_mul (f (restrictField O x.2)) fun s => v (rayDecode s)
  · exact (hF.stronglyMeasurable.integral_kernel_prod_right'
      (κ := rayCond J O)).aestronglyMeasurable

omit [IsProbabilityMeasure J] in
theorem map_snd {F : Fld U → ℂ} (hF : Measurable F) :
    ∫ h, F h ∂J.map Prod.snd = ∫ x, F x.2 ∂J :=
  integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable

end Kernel

/-- A function of the ray which is a function of the record is known from the record. -/
theorem known_rec {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ} {v₁ : PlaneRay → ℂ}
    (hv₁ : Measurable v₁) {v₂ : ℝ × PlaneRay → ℂ} (hv₂ : Measurable v₂)
    (he : ∀ᵐ x ∂J, v₁ x.1 = v₂ (rec τ x)) :
    AEStronglyMeasurable[readSigma J (rec τ)] (fun x : ExitPair U => v₁ x.1) J := by
  have h : Measurable[readSigma J (rec (U := U) τ)] fun x : ExitPair U => v₁ x.1 := fun B hB =>
    mem_readSigma.2 ⟨(hv₁.comp measurable_fst) hB, v₂ ⁻¹' B, hv₂ hB, by
      filter_upwards [he] with x hx
      show v₁ x.1 ∈ B ↔ v₂ (rec τ x) ∈ B
      rw [hx]⟩
  exact h.stronglyMeasurable.aestronglyMeasurable

/-- **The conditional mean of a function of the record.** -/
theorem cond_rec (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) {J : Measure (ExitPair U)} [IsProbabilityMeasure J]
    (hJ : ExitPrescription p m V J) {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) {v₁ : PlaneRay → ℂ}
    (hv₁ : Measurable v₁) (hb₁ : ∀ e, ‖v₁ e‖ ≤ 1) {v₂ : ℝ × PlaneRay → ℂ} (hv₂ : Measurable v₂)
    (he : ∀ᵐ x ∂J, v₁ x.1 = v₂ (rec τ x)) {g : Fld U → ℂ} (hg : Measurable g) {C : ℝ}
    (hgb : ∀ h, ‖g h‖ ≤ C) :
    ∫ x, g x.2 * v₁ x.1 ∂J = ∫ x, g x.2 * km J O v₁ (restrictField O x.2) ∂J := by
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hR := N2_3R.measurable_restrictField hOU
  have hW : J.map Prod.snd = gffLaw U m := gff_map_eq hU hJ.1
  have hG := N25_2.gff_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  rw [← hW] at hG
  have hw := known_rec hv₁ hv₂ he
  have hwm : Measurable fun x : ExitPair U => v₁ x.1 := hv₁.comp measurable_fst
  obtain ⟨b, hb, ⟨B, hB⟩, hbw⟩ := exists_cond (P := J) (measurable_snd (α := PlaneRay) (β := Fld U))
    hwm.aestronglyMeasurable (C := 1) (Eventually.of_forall fun x => hb₁ x.1)
  have hprob : IsProbabilityMeasure (J.map (Prod.snd : ExitPair U → Fld U)) := hG.1
  have hbd : ∀ f : Fld U → ℂ, Measurable f → (∃ C, ∀ h, ‖f h‖ ≤ C) →
      ∫ x, f x.2 * v₁ x.1 ∂J = ∫ h, f h * b h ∂J.map Prod.snd := fun f hf ⟨C, hC⟩ => by
    rw [hbw f (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)),
      map_snd (F := fun h => f h * b h) (hf.mul hb)]
  have hloc := proper_local (O := O) hU hG hV.2.2.1 hVO.2 hOU (b := b)
    (MemLp.of_bound hb.aestronglyMeasurable B (Eventually.of_forall hB)) fun θ hθ χ => by
      rw [← hbd _ (measurable_cisp _) ⟨1, fun h => (N22_1Fin.norm_cis _).le⟩,
        ← hbd _ (measurable_cisp _) ⟨1, fun h => (N22_1Fin.norm_cis _).le⟩]
      have h1 := kern_dir hU hV hJ hτ hw (C := 1) (Eventually.of_forall fun x => hb₁ x.1) θ (by
        filter_upwards [trace_facts hV hJ hτ] with x hx _
        exact hθ.trans (compl_subset_compl.2 hx.2)) 1 χ
      simpa only [one_smul, one_pow, one_mul] using h1
  obtain ⟨b', hb', hbb'⟩ := hloc
  obtain ⟨β, hβ, hβe⟩ := hb'.exists_eq_measurable_comp
  have hβb : ∀ᵐ x ∂J, β (restrictField O x.2) = b x.2 := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hbb'] with x hx
    rw [hx, hβe]; rfl
  -- the kernel mean is `b`
  have hk := measurable_km (J := J) (O := O) hv₁
  have hX : Measurable fun x : ExitPair U => restrictField O x.2 := hR.comp measurable_snd
  let d : Fld O → ℂ := fun y => if ‖β y‖ ≤ B then km J O v₁ y - β y else 0
  have hd : Measurable d := Measurable.ite (measurableSet_le hβ.measurable.norm measurable_const)
    (hk.sub hβ.measurable) measurable_const
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdb : ∀ y, ‖d y‖ ≤ 1 + B := fun y => by
    by_cases hy : ‖β y‖ ≤ B
    · rw [show d y = km J O v₁ y - β y from ite_eq_left hy]
      exact (norm_sub_le _ _).trans (add_le_add (norm_km_le hb₁ y) hy)
    · rw [show d y = 0 from ite_eq_right hy, norm_zero]; positivity
  have hde : ∀ᵐ x ∂J, d (restrictField O x.2) = km J O v₁ (restrictField O x.2) - b x.2 := by
    filter_upwards [hβb] with x hx
    rw [show d (restrictField O x.2) = km J O v₁ (restrictField O x.2) - β (restrictField O x.2) from
      ite_eq_left (by rw [hx]; exact hB _), hx]
  let f : Fld O → ℂ := fun y => starRingEnd ℂ (d y)
  have hf : Measurable f := Complex.continuous_conj.measurable.comp hd
  have hfb : ∀ y, ‖f y‖ ≤ 1 + B := fun y => by
    show ‖starRingEnd ℂ (d y)‖ ≤ _
    rw [RCLike.norm_conj]; exact hdb y
  have h1 := integral_km (J := J) hOU (ae_good hJ) hv₁ hb₁ hf hfb
  have h2 := hbd (fun h => f (restrictField O h)) (hf.comp hR) ⟨_, fun h => hfb _⟩
  rw [map_snd (F := fun h => f (restrictField O h) * b h) ((hf.comp hR).mul hb), h1] at h2
  have hbi : ∀ (F : ExitPair U → ℂ) (D : ℝ), Measurable F → (∀ x, ‖F x‖ ≤ D) → Integrable F J :=
    fun F D hF hD => Integrable.of_bound hF.aestronglyMeasurable D (Eventually.of_forall hD)
  have h3 : ∫ x, ((‖d (restrictField O x.2)‖ ^ 2 : ℝ) : ℂ) ∂J = 0 := by
    rw [← sub_eq_zero, ← integral_sub] at h2
    · rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hde] with x hx
      show _ = f _ * km J O v₁ _ - f _ * b x.2
      rw [← mul_sub, ← hx]
      show _ = starRingEnd ℂ (d _) * d _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · refine hbi _ ((1 + B) * 1) ((hf.comp hX).mul (hk.comp hX)) fun x => ?_
      rw [norm_mul]
      exact mul_le_mul (hfb _) (norm_km_le hb₁ _) (norm_nonneg _) (by positivity)
    · refine hbi _ ((1 + B) * B) ((hf.comp hX).mul (hb.comp measurable_snd)) fun x => ?_
      rw [norm_mul]
      exact mul_le_mul (hfb _) (hB _) (norm_nonneg _) (by positivity)
  have h4 : ∀ᵐ x ∂J, d (restrictField O x.2) = 0 := by
    have h5 : ∫ x, ‖d (restrictField O x.2)‖ ^ 2 ∂J = 0 := by
      refine Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ)).symm.trans h3)
    rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)] at h5
    · filter_upwards [h5] with x hx
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
    · refine Integrable.of_bound ((hd.comp hX).norm.pow_const 2).aestronglyMeasurable ((1 + B) ^ 2)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdb _) 2
  rw [hbd g hg ⟨C, hgb⟩, map_snd (F := fun h => g h * b h) (hg.mul hb)]
  refine integral_congr_ae ?_
  filter_upwards [hde, h4] with x h5 h6
  rw [h6] at h5
  rw [← sub_eq_zero.1 h5.symm]

/-- **The conditional law of the ray given the field is read on `O`.** -/
theorem cond_ray (hp : p.good) (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) {J : Measure (ExitPair U)} [IsProbabilityMeasure J]
    (hJ : ExitPrescription p m V J) {v : PlaneRay → ℂ} (hv : Measurable v) (hvb : ∀ e, ‖v e‖ ≤ 1)
    {g : Fld U → ℂ} (hg : Measurable g) (hgb : ∀ h, ‖g h‖ ≤ 1) :
    ∫ x, g x.2 * v x.1 ∂J =
      ∫ x, g x.2 * ∫ s, v (rayDecode s) ∂rayCond J O (restrictField O x.2) ∂J :=
  cond_rec hU hV hO hVO hJ (N26_1Fin.exitStop_exit hV hJ) hv hvb (hv.comp measurable_snd)
    ((ae_adm hJ).mono fun x hx => by
      show v x.1 = v (x.1.absolute (x.1.exitTime V))
      rw [hx.fixed]) hg hgb

end IGBlueprint.Lib.N22_1Kern
