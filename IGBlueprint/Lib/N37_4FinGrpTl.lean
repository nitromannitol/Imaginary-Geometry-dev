import IGBlueprint.Lib.N37_4FinGrpFam

/-!
# Node 37.4, `LocalStep`: functions of the field which do not depend on the other faces

`ν` is the law of a field on `U` with Gaussian characters and the Green form of `A ⊆ U`, and `C` is an open part of `A` with `A \ C` open.
`zero_of_inv`: a bounded function which is unchanged by the shifts of the countable group with supports in `A \ C`, and which is orthogonal to the
characters of the field in `C`, vanishes. `tail`: if `r` is unchanged by these shifts as long as the field stays in the event `E`, then on `E`
it is almost surely a function of the field in `C`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply cis_add' norm_cis)
open IGBlueprint.Lib.N30_2AmbientCov
open InteractingSLE.GFF (testIncl coe_testIncl)

/-! ### A function on a union of two disjoint open sets -/

/-- The part of a smooth function in one of two disjoint open sets. -/
theorem split_part {θ : ℂ → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (h2 : HasCompactSupport θ) {O₁ O₂ : Set ℂ} (o1 : IsOpen O₁)
    (o2 : IsOpen O₂) (hd : Disjoint O₁ O₂) (hs : tsupport θ ⊆ O₁ ∪ O₂) :
    ∃ θ₁ : zsSub ((⊤ : Opens ℂ) : Set ℂ), tsupport θ₁.1 ⊆ O₁ ∧ (∀ z ∈ O₁, θ₁.1 z = θ z) ∧ ∀ z ∉ O₁, θ₁.1 z = 0 := by
  classical
  have hK : tsupport θ ∩ O₁ = tsupport θ \ O₂ := by
    ext z; constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun c => disjoint_left.1 hd b c⟩
    · rintro ⟨a, b⟩; exact ⟨a, (hs a).resolve_right b⟩
  have hcl : IsClosed (tsupport θ ∩ O₁) := by rw [hK]; exact (isClosed_tsupport θ).sdiff o2
  have hsub : tsupport (O₁.indicator θ) ⊆ tsupport θ ∩ O₁ := closure_minimal (fun z hz => by
    by_cases h : z ∈ O₁
    · exact ⟨subset_tsupport _ fun h0 => hz (by rw [indicator_of_mem h, h0]), h⟩
    · exact absurd (indicator_of_notMem h _) hz) hcl
  refine ⟨⟨O₁.indicator θ, contDiff_iff_contDiffAt.2 fun z => ?_, h2.of_isClosed_subset (isClosed_tsupport _) (hsub.trans inter_subset_left),
    fun _ _ => trivial⟩, hsub.trans inter_subset_right, fun z hz => indicator_of_mem hz _, fun z hz => indicator_of_notMem hz _⟩
  by_cases h : z ∈ O₁
  · refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [o1.mem_nhds h] with w hw using indicator_of_mem hw _
  · have h3 : z ∉ tsupport θ ∩ O₁ := fun h4 => h h4.2
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds h3] with w hw
    exact image_eq_zero_of_notMem_tsupport fun h4 => hw (hsub h4)

variable {U A C : Window} {ν : Measure (Fld U)} [IsProbabilityMeasure ν] {M : Fld U}
  (hU : ZBAdmissible U) (hAU : A ≤ U) (hc : Gau A ν (fun T => T) M) (hCA : C ≤ A) (hsp : IsOpen (points A \ points C))

include hU hAU hc in
/-- The mean distance of two tests. -/
theorem dev_dist (φ φ' : Test U) : ∫ T, |dev (fun T => T) M φ T - dev (fun T => T) M φ' T| ∂ν ≤ ‖ambientRiesz A φ - ambientRiesz A φ'‖ := by
  have h1 : ∀ T : Fld U, dev (fun T => T) M φ T - dev (fun T => T) M φ' T = dev (fun T => T) M (φ - φ') T := fun T => by
    unfold dev; rw [map_sub, map_sub]; ring
  simp only [h1]
  have hL := dev_memLp hU hAU (h := fun T => T) measurable_id hc (φ - φ')
  have h2 : ambientRiesz A φ - ambientRiesz A φ' = ambientRiesz A (φ - φ') := by
    have h3 : φ = (φ - φ') + φ' := by abel
    conv_lhs => rw [h3, N26_1Fin.ambientRiesz_add hU hAU]
    abel
  have h3 : ∫ T, dev (fun T => T) M (φ - φ') T ^ 2 ∂ν = ‖ambientRiesz A (φ - φ')‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← N26_1Fin.greenCov_eq hU hAU, ← dev_var hU hAU (h := fun T => T) measurable_id hc,
      variance_eq_integral hL.1.aemeasurable, dev_mean hU hAU (h := fun T => T) measurable_id hc]
    simp only [sub_zero]
  rw [h2]
  have h4 : (∫ T, |dev (fun T => T) M (φ - φ') T| ∂ν) ^ 2 ≤ ∫ T, |dev (fun T => T) M (φ - φ') T| ^ 2 ∂ν := by
    have h5 : 0 ≤ Var[|dev (fun T => T) M (φ - φ')|; ν] := variance_nonneg _ _
    rw [variance_eq_sub hL.abs] at h5
    exact sub_nonneg.1 h5
  simp only [sq_abs] at h4
  rw [h3] at h4
  exact le_of_sq_le_sq h4 (norm_nonneg _)

theorem lapOf_apply {W : Window} {f : ℂ → ℝ} (h : f ∈ zeroSpace (W : Set ℂ)) (z : ℂ) : lapOf W f z = negLap f z := by
  have h1 : lapOf W f = cmTestOn (⟨f, h⟩ : zsSub (W : Set ℂ)) := N26_1Fin.asTest_negLap (⟨f, h⟩ : zsSub (W : Set ℂ))
  rw [h1, N26_1Fin.coe_cmTestOn]

include hU hAU in
theorem riesz_lapOf {f : ℂ → ℝ} (h : f ∈ zeroSpace (A : Set ℂ)) : ambientRiesz A (lapOf U f) = gradFeat A f := by
  have h1 : lapOf U f = cmTestOn (⟨f, N26_1Fin.zs_mono hAU h⟩ : zsSub (U : Set ℂ)) :=
    N26_1Fin.asTest_negLap (⟨f, N26_1Fin.zs_mono hAU h⟩ : zsSub (U : Set ℂ))
  rw [h1]; exact N26_1Fin.ambientRiesz_lap hU hAU ⟨f, h⟩

include hU hAU hCA hsp in
/-- **Approximation of a test** by a potential of the part `C` and a potential of the group. -/
theorem test_approx (φ : Test U) {ε : ℝ} (hε : 0 < ε) : ∃ (χ : Test C) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (c : ℕ → Ix →₀ ℤ),
    tsupport ψ.1 ⊆ points A \ points C ∧ (∀ n, sm (c n) = (1 / ((n : ℝ) + 1)) • ψ ∧ ∀ j ∈ (c n).support, (disc j.1 : Set ℂ) ⊆ points A \ points C) ∧
      ‖ambientRiesz A φ - ambientRiesz A (testIncl C U χ + lapOf U ψ.1)‖ < ε := by
  have hCU : C ≤ U := hCA.trans hAU
  obtain ⟨θ, hθ⟩ := (denseRange_gradLin A).exists_dist_lt ⟨ambientRiesz A φ, ambientRiesz_mem A φ⟩ (half_pos hε)
  have hun : points A = points C ∪ (points A \ points C) := (union_sdiff_cancel (show points C ⊆ points A from hCA)).symm
  obtain ⟨θ₁, a1, a2, a3⟩ := split_part θ.2.1 θ.2.2.1 C.isOpen hsp disjoint_sdiff_right (θ.2.2.2.trans hun.subset)
  obtain ⟨θ₂, b1, b2, b3⟩ := split_part θ.2.1 θ.2.2.1 hsp C.isOpen disjoint_sdiff_left (θ.2.2.2.trans (hun.trans (union_comm _ _)).subset)
  obtain ⟨ψ, c, h1, h2⟩ := apx_all hsp b1 _ (half_pos hε)
  have hψ : tsupport ψ.1 ⊆ points A \ points C := by
    have h3 : sm (c 0) = ψ := by rw [(h2 0).1]; simp
    rw [← h3]
    exact (supp_sm _).trans (iUnion₂_subset fun j hj => (supp_fam j).trans ((h2 0).2 j hj))
  have m1 : θ₁.1 ∈ zeroSpace (C : Set ℂ) := ⟨θ₁.2.1, θ₁.2.2.1, a1⟩
  have m1A : θ₁.1 ∈ zeroSpace (A : Set ℂ) := N26_1Fin.zs_mono hCA m1
  have mψ : ψ.1 ∈ zeroSpace (A : Set ℂ) := ⟨ψ.2.1, ψ.2.2.1, hψ.trans sdiff_subset⟩
  have e1 : testIncl C U (lapOf C θ₁.1) = lapOf U θ₁.1 := DFunLike.ext _ _ fun z => by
    rw [coe_testIncl hCU, lapOf_apply m1, lapOf_apply (N26_1Fin.zs_mono hCU m1)]
  refine ⟨lapOf C θ₁.1, ψ, c, hψ, h2, ?_⟩
  rw [e1, N26_1Fin.ambientRiesz_add hU hAU, riesz_lapOf hU hAU m1A, riesz_lapOf hU hAU mψ]
  let ψA : zsSub (A : Set ℂ) := ⟨ψ.1, mψ⟩
  let θA : zsSub (A : Set ℂ) := ⟨θ₁.1, m1A⟩
  have h4 : ‖gradLin A (θ - (θA + ψA))‖ < ε / 2 := by
    rw [lin_eq (W' := ⊤) (g := θ₂ - ψ)]
    · exact h1
    · funext z
      show θ.1 z - (θ₁.1 z + ψ.1 z) = θ₂.1 z - ψ.1 z
      by_cases hz : z ∈ points C
      · rw [a2 z hz, b3 z fun h => h.2 hz]; ring
      · by_cases hzA : z ∈ points A
        · rw [a3 z hz, b2 z ⟨hzA, hz⟩]; ring
        · rw [a3 z hz, b3 z fun h => hzA h.1, image_eq_zero_of_notMem_tsupport fun h => hzA (θ.2.2.2 h)]; ring
  have h5 : ambientRiesz A φ - (gradFeat A θ₁.1 + gradFeat A ψ.1) =
      ((⟨ambientRiesz A φ, ambientRiesz_mem A φ⟩ - gradLin A θ + gradLin A (θ - (θA + ψA)) : gradClosure (A : Set ℂ) (zeroSpace (A : Set ℂ))) :
        GradSpace (A : Set ℂ)) := by
    rw [map_sub, map_add]
    show _ = ambientRiesz A φ - gradFeat A θ.1 + (gradFeat A θ.1 - (gradFeat A θ₁.1 + gradFeat A ψ.1))
    abel
  rw [h5]
  refine (norm_add_le (_ : gradClosure (A : Set ℂ) (zeroSpace (A : Set ℂ))) _).trans_lt ?_
  rw [dist_eq_norm] at hθ
  linarith

theorem cis_lip (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have h1 : cis x - cis y = cis y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h1, norm_mul, norm_cis, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

include hU hAU hc hCA hsp in
/-- **An invariant function orthogonal to the field in `C` vanishes.** -/
theorem zero_of_inv {Z : Fld U → ℝ} (hZ : Measurable Z) {B : ℝ} (hB : ∀ T, |Z T| ≤ B)
    (hinv : ∀ c : Ix →₀ ℤ, (∀ j ∈ c.support, (disc j.1 : Set ℂ) ⊆ points A \ points C) → ∀ T, Z (T + dirFld U (sm c) 1) = Z T)
    (h0 : ∀ χ : Test C, ∫ T, (Z T : ℂ) * cis (T (testIncl C U χ)) ∂ν = 0) : ∀ᵐ T ∂ν, Z T = 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hbm : Measurable fun T => (Z T : ℂ) := Complex.measurable_ofReal.comp hZ
  have hbn : ∀ T, ‖(Z T : ℂ)‖ ≤ B := fun T => by rw [Complex.norm_real]; exact hB T
  have hdm : ∀ φ : Test U, Measurable (dev (fun T : Fld U => T) M φ) := fun φ => measurable_dev measurable_id φ
  have hcm : ∀ φ : Test U, Measurable fun T => cis (dev (fun T : Fld U => T) M φ T) := fun φ =>
    (by unfold cis; fun_prop : Measurable cis).comp (hdm φ)
  have hi : ∀ φ : Test U, Integrable (fun T => (Z T : ℂ) * cis (dev (fun T => T) M φ T)) ν := fun φ =>
    Integrable.of_bound (hbm.mul (hcm φ)).aestronglyMeasurable B (ae_of_all _ fun T => by rw [norm_mul, norm_cis, mul_one]; exact hbn T)
  have key : ∀ φ : Test U, ∫ T, (Z T : ℂ) * cis (dev (fun T => T) M φ T) ∂ν = 0 := fun φ => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨χ, ψ, c, h1, h2, h3⟩ := test_approx hU hAU hCA hsp φ (div_pos hε (by positivity : 0 < B + 1))
    set φ' := testIncl C U χ + lapOf U ψ.1 with hφ'
    have e1 : ∫ T, (Z T : ℂ) * cis (dev (fun T => T) M φ' T) ∂ν = 0 := by
      have h4 := char_shift hU hAU hc ψ (h1.trans sdiff_subset) hbm hbn (fun n => ae_of_all _ fun T => by
        have h5 := hinv (c n) (h2 n).2 T
        rw [(h2 n).1, dir_smul] at h5
        show (Z _ : ℂ) = Z T
        rw [h5]) (testIncl C U χ)
      rw [h0 χ, zero_mul] at h4
      have h6 : ∀ T : Fld U, (Z T : ℂ) * cis (dev (fun T => T) M φ' T) =
          (Z T * cis (T (testIncl C U χ)) * cis (dev (fun T => T) M (lapOf U ψ.1) T)) * cis (-(M (testIncl C U χ))) := fun T => by
        have h7 : dev (fun T => T) M φ' T = T (testIncl C U χ) + dev (fun T => T) M (lapOf U ψ.1) T + -(M (testIncl C U χ)) := by
          unfold dev; rw [hφ', map_add, map_add]; ring
        rw [h7, cis_add', cis_add']; ring
      simp only [h6]
      rw [integral_mul_const, h4, zero_mul]
    calc ‖∫ T, (Z T : ℂ) * cis (dev (fun T => T) M φ T) ∂ν‖
        = ‖∫ T, ((Z T : ℂ) * cis (dev (fun T => T) M φ T) - (Z T : ℂ) * cis (dev (fun T => T) M φ' T)) ∂ν‖ := by
          rw [integral_sub (hi φ) (hi φ'), e1, sub_zero]
      _ ≤ ∫ T, B * |dev (fun T => T) M φ T - dev (fun T => T) M φ' T| ∂ν := by
          refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun T => ?_)
          · exact (((dev_memLp hU hAU (h := fun T => T) measurable_id hc φ).integrable one_le_two).sub
              ((dev_memLp hU hAU (h := fun T => T) measurable_id hc φ').integrable one_le_two)).abs.const_mul B
          · rw [← mul_sub, norm_mul]
            exact mul_le_mul (hbn T) (cis_lip _ _) (norm_nonneg _) hB0
      _ ≤ B * (ε / (B + 1)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((dev_dist hU hAU hc φ φ').trans h3.le) hB0
      _ ≤ 0 + ε := by
          rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
  have h1 := N22_1Kern.ae_zero_of_char (W := ν) (f := fun T => (Z T : ℂ))
    (Integrable.of_bound hbm.aestronglyMeasurable B (ae_of_all _ hbn)) fun φ => ?_
  · exact h1.mono fun T hT => Complex.ofReal_eq_zero.1 hT
  · have h6 : ∀ T : Fld U, cis (T φ) * (Z T : ℂ) = ((Z T : ℂ) * cis (dev (fun T => T) M φ T)) * cis (M φ) := fun T => by
      have h7 : T φ = dev (fun T => T) M φ T + M φ := by unfold dev; ring
      conv_lhs => rw [h7, cis_add']
      ring
    simp only [h6]
    rw [integral_mul_const, key, zero_mul]

/-! ### Functions which are invariant on an event -/

/-- The indices whose discs are in `O`. -/
def ixIn (O : Set ℂ) : AddSubgroup (Ix →₀ ℤ) where
  carrier := {c | ∀ j ∈ c.support, (disc j.1 : Set ℂ) ⊆ O}
  add_mem' := fun {a b} ha hb j hj => by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hj) with h | h
    · exact ha j h
    · exact hb j h
  zero_mem' := fun j hj => absurd hj (by simp)
  neg_mem' := fun {a} ha j hj => ha j (by rwa [Finsupp.support_neg] at hj)

/-- The largest value of `r` on the points of `E` in the orbit. -/
def orb (O : Set ℂ) (E : Set (Fld U)) (r : Fld U → ℝ≥0∞) (T : Fld U) : ℝ≥0∞ := ⨆ c : ixIn O, E.indicator r (T + dirFld U (sm c.1) 1)

theorem dir_sm_add (c c' : Ix →₀ ℤ) : dirFld U (sm (c + c')) 1 = dirFld U (sm c) 1 + dirFld U (sm c') 1 := by rw [map_add, dir_add]

theorem orb_inv (O : Set ℂ) (E : Set (Fld U)) (r : Fld U → ℝ≥0∞) (T : Fld U) {c : Ix →₀ ℤ} (h : c ∈ ixIn O) :
    orb O E r (T + dirFld U (sm c) 1) = orb O E r T := by
  unfold orb
  refine Eq.trans ?_ (Equiv.iSup_comp (g := fun d : ixIn O => E.indicator r (T + dirFld U (sm d.1) 1)) (Equiv.addLeft (⟨c, h⟩ : ixIn O)))
  refine iSup_congr fun d => ?_
  show _ = E.indicator r (T + dirFld U (sm (c + d.1)) 1)
  rw [dir_sm_add, add_assoc]

theorem measurable_orb (O : Set ℂ) {E : Set (Fld U)} (hE : MeasurableSet E) {r : Fld U → ℝ≥0∞} (hr : Measurable r) : Measurable (orb O E r) :=
  Measurable.iSup fun _ => (hr.indicator hE).comp (N25_2.measurable_add_fld _)

/-- The mean of a bounded function given the field in `C`. -/
theorem exists_mean (hCU : C ≤ U) {b : Fld U → ℝ} (hbm : Measurable b) (hb : ∀ T, |b T| ≤ 1) : ∃ G : Fld C → ℝ, Measurable G ∧ (∀ T, |G T| ≤ 1) ∧
    ∀ w : Fld C → ℂ, Measurable w → (∀ T, ‖w T‖ ≤ 1) → ∫ T, ((b T - G (restrictField C T) : ℝ) : ℂ) * w (restrictField C T) ∂ν = 0 := by
  have hres : Measurable (restrictField C : Fld U → Fld C) := N2_3R.measurable_restrictField hCU
  have hm : MeasurableSpace.comap (restrictField C) (DistOn.measurableSpace C) ≤ DistOn.measurableSpace U := hres.comap_le
  have hbi : Integrable b ν := Integrable.of_bound hbm.aestronglyMeasurable 1 (ae_of_all _ hb)
  obtain ⟨G₀, hG, hGe⟩ := (stronglyMeasurable_condExp (μ := ν)
    (m := MeasurableSpace.comap (restrictField C) (DistOn.measurableSpace C)) (f := b)).measurable.exists_eq_measurable_comp
  have hG1 : ∀ᵐ T ∂ν, |G₀ (restrictField C T)| ≤ 1 := by
    have h1 := ae_bdd_abs_condExp_of_ae_bdd_abs (m := MeasurableSpace.comap (restrictField C) (DistOn.measurableSpace C)) (μ := ν) (R := (1 : ℝ)) (f := b)
      (ae_of_all _ hb)
    filter_upwards [h1] with T hT
    rw [hGe] at hT
    exact hT
  let G : Fld C → ℝ := fun T => max (-1) (min 1 (G₀ T))
  have hG' : Measurable G := measurable_const.max (measurable_const.min hG)
  have hG'1 : ∀ T, |G T| ≤ 1 := fun T => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨G, hG', hG'1, fun w hw hw1 => ?_⟩
  have hwr : Measurable fun T : Fld U => w (restrictField C T) := hw.comp hres
  have hwm : StronglyMeasurable[MeasurableSpace.comap (restrictField C) (DistOn.measurableSpace C)] fun T : Fld U => w (restrictField C T) :=
    (hw.comp (comap_measurable _)).stronglyMeasurable
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL : ∀ (z : ℂ) (r : ℝ), L z r = (r : ℂ) * z := fun z r => Complex.real_smul
  have i1 : Integrable (fun T => L (w (restrictField C T)) (b T)) ν := by
    simp only [hL]
    exact Integrable.of_bound ((Complex.measurable_ofReal.comp hbm).mul hwr).aestronglyMeasurable (1 * 1) (ae_of_all _ fun T => by
      rw [norm_mul]; exact mul_le_mul (by rw [Complex.norm_real]; exact hb T) (hw1 _) (norm_nonneg _) zero_le_one)
  have h1 := condExp_bilin_of_stronglyMeasurable_left L hwm i1 hbi
  have h2 := integral_condExp (μ := ν) (f := fun T => L (w (restrictField C T)) (b T)) hm
  rw [integral_congr_ae h1] at h2
  have h3 : ∫ T, L (w (restrictField C T)) ((ν[b | MeasurableSpace.comap (restrictField C) (DistOn.measurableSpace C)]) T) ∂ν =
      ∫ T, (G (restrictField C T) : ℂ) * w (restrictField C T) ∂ν := by
    refine integral_congr_ae (hG1.mono fun T hT => ?_)
    show L _ _ = _
    rw [hL, hGe]
    congr 2
    show G₀ (restrictField C T) = max (-1) (min 1 _)
    rw [min_eq_right (abs_le.1 hT).2, max_eq_right (abs_le.1 hT).1]
  rw [h3] at h2
  simp only [hL] at h2 i1
  have i2 : Integrable (fun T => (G (restrictField C T) : ℂ) * w (restrictField C T)) ν :=
    Integrable.of_bound ((Complex.measurable_ofReal.comp (hG'.comp hres)).mul hwr).aestronglyMeasurable (1 * 1) (ae_of_all _ fun T => by
      rw [norm_mul]; exact mul_le_mul (by rw [Complex.norm_real]; exact hG'1 _) (hw1 _) (norm_nonneg _) zero_le_one)
  have h4 : ∀ T, ((b T - G (restrictField C T) : ℝ) : ℂ) * w (restrictField C T) =
      (b T : ℂ) * w (restrictField C T) - (G (restrictField C T) : ℂ) * w (restrictField C T) := fun T => by push_cast; ring
  simp only [h4]
  rw [integral_sub i1 i2, h2, sub_self]

/-- The shifts off `C` do not change the field in `C`. -/
theorem restrict_shift_off (hCU : C ≤ U) {O : Set ℂ} (hO : ∀ z ∈ O, z ∉ points C) {c : Ix →₀ ℤ} (hc : c ∈ ixIn O) (T : Fld U) :
    restrictField C (T + dirFld U (sm c) 1) = restrictField C T := by
  refine N25_2.fld_ext fun φ => ?_
  rw [part_apply hCU, part_apply hCU]
  show T _ + dirFld U (sm c) 1 _ = _
  rw [dirFld_apply, one_mul, integral_eq_zero_of_ae, add_zero]
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ points C
  · have h2 : (sm c).1 z = 0 := image_eq_zero_of_notMem_tsupport fun h3 => by
      obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (supp_sm c h3)
      exact hO z (hc j hj (supp_fam j h4)) hz
    show _ * _ = 0
    rw [h2, mul_zero]
  · show _ * _ = 0
    rw [part_zero hCU φ hz, zero_mul]

include hU hAU hc hCA hsp in
/-- **A function which is unchanged by the shifts off `C` as long as the field is in `E`** is on `E` a function of the field in `C`. -/
theorem tail {r : Fld U → ℝ≥0∞} (hr : Measurable r) (hr1 : ∀ T, r T ≤ 1) {E : Set (Fld U)} (hE : MeasurableSet E)
    (h : ∀ c ∈ ixIn (points A \ points C), ∀ᵐ T ∂ν, T ∈ E → T + dirFld U (sm c) 1 ∈ E → r (T + dirFld U (sm c) 1) = r T) :
    ∃ G : Fld C → ℝ≥0∞, Measurable G ∧ ∀ᵐ T ∂ν, T ∈ E → r T = G (restrictField C T) := by
  have hCU : C ≤ U := hCA.trans hAU
  set O := points A \ points C with hOdef
  have hR1 : ∀ T, orb O E r T ≤ 1 := fun T => iSup_le fun c => (indicator_le_self _ _ _).trans (hr1 _)
  have hRE : ∀ᵐ T ∂ν, T ∈ E → orb O E r T = r T := by
    have h1 : ∀ᵐ T ∂ν, ∀ c : ixIn O, T ∈ E → T + dirFld U (sm c.1) 1 ∈ E → r (T + dirFld U (sm c.1) 1) = r T :=
      ae_all_iff.2 fun c => h c.1 c.2
    filter_upwards [h1] with T hT hTE
    refine le_antisymm (iSup_le fun c => ?_) ?_
    · by_cases h2 : T + dirFld U (sm c.1) 1 ∈ E
      · rw [indicator_of_mem h2, hT c hTE h2]
      · rw [indicator_of_notMem h2]; exact zero_le
    · refine le_trans (le_of_eq ?_) (le_iSup (fun c : ixIn O => E.indicator r (T + dirFld U (sm c.1) 1)) 0)
      have h3 : dirFld U (sm ((0 : ixIn O) : Ix →₀ ℤ)) 1 = 0 := by
        have h4 := dir_sm_add (U := U) 0 0
        rw [add_zero] at h4
        exact left_eq_add.1 h4
      show r T = E.indicator r (T + dirFld U (sm ((0 : ixIn O) : Ix →₀ ℤ)) 1)
      rw [h3, add_zero, indicator_of_mem hTE]
  let b : Fld U → ℝ := fun T => (orb O E r T).toReal
  have hbm : Measurable b := (measurable_orb O hE hr).ennreal_toReal
  have hb0 : ∀ T, |b T| ≤ 1 := fun T => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hR1 T)
  have hres : Measurable (restrictField C : Fld U → Fld C) := N2_3R.measurable_restrictField hCU
  obtain ⟨G, hG, hG1, hG0⟩ := exists_mean (ν := ν) hCU hbm hb0
  have h0 := zero_of_inv hU hAU hc hCA hsp (Z := fun T => b T - G (restrictField C T)) (hbm.sub (hG.comp hres)) (B := 1 + 1)
    (fun T => (abs_sub _ _).trans (add_le_add (hb0 T) (hG1 _))) (fun c hc' T => ?_) fun χ => ?_
  · refine ⟨fun T => ENNReal.ofReal (G T), hG.ennreal_ofReal, ?_⟩
    filter_upwards [h0, hRE] with T h1 h2 hT
    rw [← sub_eq_zero.1 h1, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hR1 T)), h2 hT]
  · show (orb O E r _).toReal - _ = _
    rw [orb_inv O E r T hc', restrict_shift_off hCU (fun z hz => hz.2) hc']
  · have h1 := hG0 (fun T => cis (T χ)) (N22_1Kern.measurable_cisp χ) fun T => (norm_cis _).le
    simp only [part_apply hCU] at h1
    exact h1

end IGBlueprint.Lib.N37_4Fin
