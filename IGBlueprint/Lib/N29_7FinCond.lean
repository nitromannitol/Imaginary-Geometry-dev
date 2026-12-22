import IGBlueprint.Lib.N29_7FinFil

/-! The conditional characters of the grounded field given the whole canonical ray are the limits of
the Green characters at the integer times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N21_3Fin LQGMetric

variable {p : Seed}

/-- The lift of the field selected by the integer `I`. -/
def gfield (I : PlanePair p → ℤ) (x : PlanePair p) : PlaneField := shift x.2.rep (-(I x : ℝ) * p.r)

theorem gfield_apply (I : PlanePair p → ℤ) (x : PlanePair p) (φ : TestC) :
    gfield I x φ = x.2.rep φ - I x * p.r * mass φ := by
  unfold gfield; rw [N25_2Pin.shift_apply]; ring

/-- The characters of a Gaussian variable with a known mean. -/
theorem condExp_mean {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {W v m : Ω → ℝ} (h : CG P G W v)
    (hm : AEStronglyMeasurable[G] m P) :
    P[fun x => cis (m x + W x) | G] =ᵐ[P] fun x => charGaussian (m x) (v x) := by
  have hum : AEStronglyMeasurable[G] (fun x => cis (m x)) P := continuous_cis'.comp_aestronglyMeasurable hm
  have hWi := h.integrable 1
  have hprod : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (cis (m x)) (cis (1 * W x))) P := by
    refine Integrable.of_bound ((hum.mono hG).mul hWi.1) 1 (Eventually.of_forall fun x => ?_)
    show ‖cis _ * cis _‖ ≤ 1
    rw [norm_mul, norm_cis1, norm_cis1, mul_one]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hum hprod hWi
  have e1 : (fun x => cis (m x + W x)) = fun x => ContinuousLinearMap.mul ℝ ℂ (cis (m x)) (cis (1 * W x)) := by
    funext x
    show _ = cis _ * cis _
    rw [← N24_5.cis_add, one_mul]
  rw [e1]
  filter_upwards [hpull, h.condExp hG 1] with x h1 h2
  rw [h1, h2]
  show cis _ * _ = _
  unfold cis charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

section Step

variable {ν : Measure (PlanePair p)} (hp : p.good) (hJ : PlanePrescription p ν)
include hp hJ

omit hp in
/-- The integer of the mean is read from the record. -/
theorem aesm_int {T : ℝ} {M n} (h : StopData ν (fun _ => T) M n)
    (hU : AEStronglyMeasurable[Fst ν fun _ => T] (fun x => x.1.U T) ν)
    (hX : AEStronglyMeasurable[Fst ν fun _ => T] (fun x => x.1.X T) ν) :
    AEStronglyMeasurable[Fst ν fun _ => T] (fun x => (n x : ℝ) * p.r) ν := by
  have := hJ.1
  obtain ⟨ψ, hψ⟩ := exists_center p T
  have h1 : AEStronglyMeasurable[Fst ν fun _ => T]
      (fun x => M x ψ - (p.C + dco p * x.1.U T + uco p * x.1.X T + p.b * T - π * p.σ)) ν :=
    (mean_aesm h.green ψ).sub (((((hU.const_mul (dco p)).const_add p.C).add (hX.const_mul (uco p))).add
      aestronglyMeasurable_const).sub aestronglyMeasurable_const)
  refine h1.congr ?_
  filter_upwards [h.rep, hJ.2.2.1] with x h2 h3
  have h4 := hψ.mean x.1 h3 T le_rfl (M x) (n x) h2.2
  show M x ψ - _ = _
  rw [h4, centerValue_eq]; ring

omit hp in
theorem aesm_stop {T : ℝ} {M n} (h : StopData ν (fun _ => T) M n)
    (hn : AEStronglyMeasurable[Fst ν fun _ => T] (fun x => (n x : ℝ) * p.r) ν) (φ : TestC) :
    AEStronglyMeasurable[Fst ν fun _ => T] (fun x => M x φ - n x * p.r * mass φ) ν := by
  have := hJ.1
  have h1 : AEStronglyMeasurable[Fst ν fun _ => T] (fun x => (n x : ℝ) * p.r * mass φ) ν := hn.mul_const _
  exact (mean_aesm h.green φ).sub h1

theorem cg_stop {T : ℝ} {M n} (h : StopData ν (fun _ => T) M n) (φ : TestC) :
    CG ν (Fst ν fun _ => T) (fun x => N22_1Fin.dif Prod.snd M φ x -
      p.r * nIdx p.r (fun n => N22_1Fin.dif Prod.snd M (nearTest n) x) * mass φ) fun x => greenCov (x.1.outside T) φ φ := by
  have := hJ.1
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have h1 := cg_index (F := hist fun _ => T) hr measurable_snd.aemeasurable h.green
    (ae_pit hp hJ fun _ => T) φ
  exact h1

omit hp hJ in
theorem gfield_split (M : PlanePair p → PlaneField) (n : PlanePair p → ℤ) (φ : TestC) (x : PlanePair p) :
    gfield (idx M n) x φ = (M x φ - n x * p.r * mass φ) + (N22_1Fin.dif Prod.snd M φ x -
      p.r * nIdx p.r (fun n => N22_1Fin.dif Prod.snd M (nearTest n) x) * mass φ) := by
  rw [gfield_apply]
  simp only [N22_1Fin.dif, idx]
  push_cast; ring

/-- The conditional characters at one stop. -/
theorem condExp_stop {T : ℝ} {M n} (h : StopData ν (fun _ => T) M n)
    (hn : AEStronglyMeasurable[Fst ν fun _ => T] (fun x => (n x : ℝ) * p.r) ν) (φ : TestC) :
    ν[fun x => cis (gfield (idx M n) x φ) | Fst ν fun _ => T] =ᵐ[ν]
      fun x => charGaussian (M x φ - n x * p.r * mass φ) (greenCov (x.1.outside T) φ φ) := by
  have := hJ.1
  have hG := fst_le (ν := ν) fun _ => T
  have h1 := condExp_mean hG (cg_stop hp hJ h φ) (aesm_stop hJ h hn φ)
  have e : (fun x => cis (gfield (idx M n) x φ)) = fun x => cis ((M x φ - n x * p.r * mass φ) +
      (N22_1Fin.dif Prod.snd M φ x - p.r * nIdx p.r (fun n => N22_1Fin.dif Prod.snd M (nearTest n) x) * mass φ)) :=
    funext fun x => congrArg cis (gfield_split M n φ x)
  rw [e]
  exact h1

omit hp hJ in
theorem aem_gfield (hr : 0 < p.r) {I : PlanePair p → ℤ} (hI : AEMeasurable (fun x => (I x : ℝ) * p.r) ν) :
    AEMeasurable (gfield I) ν := by
  refine ⟨fun x => shift x.2.rep (-(hI.mk _ x)), ?_, ?_⟩
  · refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [N25_2Pin.shift_apply]
    exact ((LQGMetric.GFFInv.measurable_pair φ).comp ((N21_2.measurable_rep hr).comp measurable_snd)).add
      (hI.measurable_mk.neg.mul_const _)
  · filter_upwards [hI.ae_eq_mk] with x hx
    unfold gfield
    rw [← hx, neg_mul]

end Step

instance : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤

/-- **The conditional law of the grounded field given the ray, by characters.** -/
theorem exists_reading (hp : p.good) (hk : p.q < 4) : ∃ (I : PlanePair p → ℤ) (κ : Kernel PlaneRay PlaneField),
    IsMarkovKernel κ ∧ AEMeasurable (gfield I) (entrance p) ∧
    p.rayLaw ⊗ₘ κ = (entrance p).map (fun x => (x.1, gfield I x)) ∧
    (∀ᵐ x ∂entrance p, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) → i = I x + m) ∧
    ∀ φ : TestC, ∀ᵐ x ∂entrance p, (∀ k : ℕ, tsupport φ ⊆ x.1.outside k) →
      Tendsto (fun k : ℕ => charGaussian (∫ z, x.1.mean p k z * φ z) (greenCov (x.1.outside k) φ φ)) atTop
        (𝓝 (∫ g : PlaneField, cis (g φ) ∂κ x.1)) := by
  have := N24_5.Closed.isProb_entrance hp
  have hJ := (N24_5.Closed.isEntrance hp).2.1
  have hr := r_pos hp
  choose M n hM using fun k : ℕ => exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) (k : ℝ))
  have hn : ∀ k, _ := fun k => aesm_int hJ (hM k) (aesm_U hp hk k) (aesm_X k)
  have hidx : ∀ᵐ x ∂entrance p, ∀ k, idx (M 0) (n 0) x = idx (M k) (n k) x :=
    ae_all_iff.2 fun k => idx_const hp hJ (hM 0) (hM k) (ae_of_all _ fun _ => Nat.cast_le.2 (Nat.zero_le k))
  set I := idx (M 0) (n 0) with hI
  have hIm : AEMeasurable (fun x => (I x : ℝ) * p.r) (entrance p) := by
    have h1 := (measurable_nIdx p.r).comp_aemeasurable (aemeasurable_pi_iff.2 fun j =>
      aemeasurable_dif hr measurable_snd.aemeasurable (hM 0).green (nearTest j))
    have h2 : AEMeasurable (fun x => (nIdx p.r (fun j => N22_1Fin.dif Prod.snd (M 0) (nearTest j) x) : ℝ)) (entrance p) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp_aemeasurable h1
    refine ((h2.mul_const p.r).add ((hn 0).mono (fst_le _)).aemeasurable).congr (ae_of_all _ fun x => ?_)
    show _ * p.r + _ * p.r = _
    rw [hI]; unfold idx; push_cast; ring
  have hgm := aem_gfield hr hIm
  refine ⟨I, condDistrib (gfield I) Prod.fst (entrance p), inferInstance, hgm, ?_, ?_, fun φ => ?_⟩
  · rw [← N24_5.Closed.map_fst_entrance hp]
    exact compProd_map_condDistrib measurable_fst.aemeasurable hgm
  · have h0 := hM 0
    simp only [Nat.cast_zero] at h0
    exact align_idx hp hJ h0
  obtain ⟨X', hX', hXX⟩ := exists_ray_records hp hk
  have hlim := tendsto_condLaw (P := entrance p) (fst_monotone hp) (fun k => fst_le _) (X := Prod.fst) measurable_fst
    (fst_le_seen hp) hX' hXX hgm (f := fun g : PlaneField => cis (g φ))
    (continuous_cis'.measurable.comp (LQGMetric.GFFInv.measurable_pair φ)) fun g => (norm_cis1 _).le
  have hstop : ∀ᵐ x ∂entrance p, ∀ k : ℕ, ((entrance p)[fun x => cis (gfield I x φ) | Fst (entrance p) fun _ => (k : ℝ)]) x =
      charGaussian (M k x φ - n k x * p.r * mass φ) (greenCov (x.1.outside k) φ φ) := by
    refine ae_all_iff.2 fun k => ?_
    have h1 : (fun x => cis (gfield I x φ)) =ᵐ[entrance p] fun x => cis (gfield (idx (M k) (n k)) x φ) := by
      filter_upwards [hidx] with x hx
      unfold gfield; rw [hx k]
    exact (condExp_congr_ae h1).trans (condExp_stop hp hJ (hM k) (hn k) φ)
  filter_upwards [hlim, hstop, ae_all_iff.2 fun k => (hM k).rep] with x h1 h2 h3 hs
  refine h1.congr fun k => ?_
  rw [h2 k]
  congr 1
  rw [(h3 k).2 φ (hs k)]
  have hφi : Integrable (fun z => φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hmi : Integrable fun z => x.1.mean p k z * φ z := by
    have hc : ContinuousOn (x.1.mean p k) (x.1.outside k) := N25_2.continuousOn_of_harmonic (h3 k).1.1
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun z hz => ?_).1 ?_
    · exact subset_tsupport _ fun h0 => hz (by simp [h0])
    · exact ((hc.mono (hs k)).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact
  have e : (fun z => (x.1.mean p k z + n k x * p.r) * φ z) =
      fun z => x.1.mean p k z * φ z + n k x * p.r * φ z := by funext z; ring
  rw [e, integral_add hmi (hφi.const_mul _), integral_const_mul]
  unfold mass; ring

end IGBlueprint.Lib.N29_7Fin
