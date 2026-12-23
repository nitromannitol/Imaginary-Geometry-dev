import IGBlueprint.Lib.N22_1FinLiftDir

/-!
# Node 22.1, uniqueness: the characters of the flat field given the stopped record

`lift_charAt`: under the lifted exit law the flat field is Gaussian given the record at a stopped
time, with the Green covariance off the trace. `plane_char`: the lifted law satisfies `PlaneChar`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {t : ℝ} {φ : TestC}

theorem measurable_pick {α E : Type} [MeasurableSpace α] [MeasurableSpace E] {ι : α → ℕ}
    (hι : Measurable ι) {f : ℕ → α → E} (hf : ∀ j, Measurable (f j)) :
    Measurable fun x => f (ι x) x := fun B hB => by
  have e : (fun x => f (ι x) x) ⁻¹' B = ⋃ j, ι ⁻¹' {j} ∩ f j ⁻¹' B := by
    ext x; simp
  rw [e]
  exact MeasurableSet.iUnion fun j => (hι (measurableSet_singleton j)).inter (hf j hB)

/-- the proper mean at the test chosen at step `k` -/
def Pick.val (P : Pick p V O t φ) (g : ℝ × PlaneRay → Fld U) (k : ℕ) (r : ℝ × PlaneRay) : ℝ :=
  g r (toW U (P.χ k (P.ι k r)))

/-- the plane mean as a function of the record -/
def Pick.mhat (P : Pick p V O t φ) (g : ℝ × PlaneRay → Fld U) (r : ℝ × PlaneRay) : ℝ :=
  limsup (fun k => P.val g k r) atTop

theorem Pick.measurable_mhat (P : Pick p V O t φ) {g : ℝ × PlaneRay → Fld U} (hg : Measurable g) :
    Measurable (P.mhat g) :=
  Measurable.limsup fun k => measurable_pick (P.mι k)
    (f := fun j r => g r (toW U (P.χ k j))) fun _ => (measurable_distOn_apply _).comp hg

variable {J : Measure (ExitPair U)} [IsProbabilityMeasure J]

section Main

variable (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
  (hVO : insideCompactly V O) (hJ : ExitPrescription p m V J) (P : Pick p V O t φ)
  {g : ℝ × PlaneRay → Fld U} (hgr : ∀ᵐ x ∂J, x.1.grounded p m (cap V t x.1) (g (capRec V t x.1)))
include hU hV hO hVO hJ hgr

theorem lift_mean_lim (hd : MeanDual p) (c : Cuts O U) : ∀ᵐ y ∂flatLift J O,
    Tendsto (fun k => P.val g k (recP V t y.1)) atTop
      (𝓝 (c.pm (rayDecode y.1) p (cap V t (rayDecode y.1)) m (g (recP V t y.1)) φ)) := by
  refine ae_lift_ray hU hO hJ (q := fun e => Tendsto (fun k => P.val g k (capRec V t e)) atTop
    (𝓝 (c.pm e p (cap V t e) m (g (capRec V t e)) φ))) ?_
  filter_upwards [hgr, ae_adm hJ] with x h1 h2
  exact P.mean_lim hd c hU hV hO hVO h2 h1

theorem mhat_eq (hd : MeanDual p) (c : Cuts O U) : ∀ᵐ y ∂flatLift J O, P.mhat g (recP V t y.1) =
    c.pm (rayDecode y.1) p (cap V t (rayDecode y.1)) m (g (recP V t y.1)) φ :=
  (lift_mean_lim hU hV hO hVO hJ P hgr hd c).mono fun _ h => h.limsup_eq

omit hVO hgr in
theorem lift_chi_lim (hcg : ∀ φ : Test U, CG J (Rec J V t)
      (fun x => x.2 φ - g (capRec V t x.1) φ) fun x => greenCov (slitU U V t x.1) φ φ) :
    ∀ᵐ y ∂flatLift J O, Tendsto (fun k => y.2 (P.χ k (P.ι k (recP V t y.1))) -
      P.val g k (recP V t y.1)) atTop (𝓝 0) := by
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  have key : ∀ᵐ y ∂flatLift J O, Tendsto (fun k => restrictField O y.2
      (toW O (P.χ k (P.i k (rayDecode y.1)))) -
        g (recP V t y.1) (toW U (P.χ k (P.i k (rayDecode y.1))))) atTop (𝓝 0) := by
    refine ae_lift hU hO hJ (q := fun s h => Tendsto (fun k => h
      (toW O (P.χ k (P.i k (rayDecode s)))) -
        g (recP V t s) (toW U (P.χ k (P.i k (rayDecode s))))) atTop (𝓝 0)) ?_
    filter_upwards [P.chi_lim hU hV hO hJ hcg, ae_good hJ] with x h1 h2
    unfold recP
    rw [rayDecode_rayCode h2]
    refine h1.congr fun k => ?_
    congr 1
    rw [N2_3R.restrictField_apply hOU]
    congr 1
    refine TestFunction.ext fun z => ?_
    rw [N4_7.asTest_apply hOU]
    exact (congrFun (coe_toW ((P.sχ k _).trans hOU)) z).trans (congrFun (coe_toW (P.sχ k _)) z).symm
  filter_upwards [key] with y hy
  refine hy.congr fun k => ?_
  show _ - _ = y.2 (P.χ k (P.i k (rayDecode y.1))) - _
  congr 1
  rw [N2_3R.restrictField_apply le_top]
  congr 1
  refine TestFunction.ext fun z => ?_
  rw [N4_7.asTest_apply le_top]
  exact congrFun (coe_toW (P.sχ k _)) z

/-- **The characters of the flat field given the stopped record.** -/
theorem lift_charAt (hp : p.good) (hd : MeanDual p) (c : Cuts O U)
    (hcg : ∀ φ : Test U, CG J (Rec J V t)
      (fun x => x.2 φ - g (capRec V t x.1) φ) fun x => greenCov (slitU U V t x.1) φ φ) :
    CharAt V (flatLift J O) t (P.mhat g) φ := by
  intro w hw ⟨C, hC⟩ hi
  have hadm : ∀ᵐ y ∂flatLift J O, Adm p V (rayDecode y.1) := ae_lift_ray hU hO hJ (ae_adm hJ)
  have hrm : Measurable fun y : RayPath × Fld ⊤ => recP V t y.1 :=
    (measurable_recP V t).comp measurable_fst
  have hwm : Measurable fun y : RayPath × Fld ⊤ => w (recP V t y.1) := hw.comp hrm
  have hcis : ∀ ψ : TestC, Measurable fun y : RayPath × Fld ⊤ => cis (y.2 ψ) := fun ψ =>
    continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)
  have hιm : ∀ k, Measurable fun y : RayPath × Fld ⊤ => P.ι k (recP V t y.1) := fun k =>
    (P.mι k).comp hrm
  let R : ℕ → RayPath × Fld ⊤ → ℂ := fun k y =>
    (Real.exp (P.ex k (P.ι k (recP V t y.1))) : ℂ) *
      cis (y.2 (P.χ k (P.ι k (recP V t y.1)) + P.ξ k (P.ι k (recP V t y.1))))
  have hRm : ∀ k, Measurable (R k) := fun k => measurable_pick (hιm k)
    (f := fun j y => (Real.exp (P.ex k j) : ℂ) * cis (y.2 (P.χ k j + P.ξ k j)))
    fun j => (hcis _).const_mul _
  have hRb : ∀ k, ∀ᵐ y ∂flatLift J O, ‖R k y * w (recP V t y.1)‖ ≤
      Real.exp 1 * ‖w (recP V t y.1)‖ := fun k => by
    filter_upwards [hadm] with y hy
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    show ‖_ * _‖ ≤ _
    rw [norm_mul, norm_cis1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (P.ex_le hy k)
  have hRi : ∀ k, Integrable (fun y => R k y * w (recP V t y.1)) (flatLift J O) := fun k =>
    (hi.norm.const_mul (Real.exp 1)).mono' ((hRm k).mul hwm).aestronglyMeasurable (hRb k)
  have hφi : Integrable (fun y : RayPath × Fld ⊤ => cis (y.2 φ) * w (recP V t y.1))
      (flatLift J O) := hi.bdd_mul (c := 1) (hcis φ).aestronglyMeasurable
        (Eventually.of_forall fun y => (norm_cis1 _).le)
  -- the direction of the splitting
  have claim1 : ∀ k, ∫ y, cis (y.2 φ) * w (recP V t y.1) ∂flatLift J O =
      ∫ y, R k y * w (recP V t y.1) ∂flatLift J O := fun k => by
    refine integral_fibers (hιm k) hφi (hRi k) fun j => ?_
    have hm := hιm k (measurableSet_singleton j)
    let v : ℝ × PlaneRay → ℂ := (P.ι k ⁻¹' {j}).indicator w
    have hvm : Measurable v := hw.indicator (P.mι k (measurableSet_singleton j))
    have hv : ∀ r, ‖v r‖ ≤ C := fun r => (norm_indicator_le_norm_self _ _).trans (hC r)
    have hvi : Integrable (fun y => v (recP V t y.1)) (flatLift J O) :=
      hi.mono (hvm.comp hrm).aestronglyMeasurable
        (Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
    have h1 := lift_dir hp hU hV hO hVO hJ hvm hv hvi (P.θ k j) (fun e he h0 => by
      have h2 : P.ι k (capRec V t e) = j := by
        by_contra hne
        exact h0 (indicator_of_notMem (s := P.ι k ⁻¹' {j}) hne w)
      have h3 := (P.good e he k).1
      rwa [h2] at h3) (P.χ k j + P.ξ k j)
    rw [← P.sum k j] at h1
    rw [← integral_indicator hm, ← integral_indicator hm]
    have e1 : ∀ y : RayPath × Fld ⊤, ((fun y : RayPath × Fld ⊤ => P.ι k (recP V t y.1)) ⁻¹' {j}).indicator
        (fun y => cis (y.2 φ) * w (recP V t y.1)) y = cis (y.2 φ) * v (recP V t y.1) := fun y => by
      by_cases hy : P.ι k (recP V t y.1) = j
      · rw [indicator_of_mem (show y ∈ _ from hy)]
        show _ = _ * (P.ι k ⁻¹' {j}).indicator w _
        rw [indicator_of_mem (show recP V t y.1 ∈ _ from hy)]
      · rw [indicator_of_notMem (show y ∉ _ from hy)]
        show _ = _ * (P.ι k ⁻¹' {j}).indicator w _
        rw [indicator_of_notMem (show recP V t y.1 ∉ _ from hy), mul_zero]
    have e2 : ∀ y : RayPath × Fld ⊤, ((fun y : RayPath × Fld ⊤ => P.ι k (recP V t y.1)) ⁻¹' {j}).indicator
        (fun y => R k y * w (recP V t y.1)) y =
          (Real.exp (P.ex k j) : ℂ) * (cis (y.2 (P.χ k j + P.ξ k j)) * v (recP V t y.1)) := fun y => by
      by_cases hy : P.ι k (recP V t y.1) = j
      · rw [indicator_of_mem (show y ∈ _ from hy)]
        show _ * _ * _ = _ * (_ * (P.ι k ⁻¹' {j}).indicator w _)
        rw [indicator_of_mem (show recP V t y.1 ∈ _ from hy), hy, mul_assoc]
      · rw [indicator_of_notMem (show y ∉ _ from hy)]
        show _ = _ * (_ * (P.ι k ⁻¹' {j}).indicator w _)
        rw [indicator_of_notMem (show recP V t y.1 ∉ _ from hy), mul_zero, mul_zero]
    simp only [e1, e2]
    rw [integral_const_mul]
    exact h1
  -- the limit
  have hlim : ∀ᵐ y ∂flatLift J O, Tendsto (fun k => R k y * w (recP V t y.1)) atTop
      (𝓝 (w (recP V t y.1) *
        charGaussian (P.mhat g (recP V t y.1)) (greenCov (outP V t y.1) φ φ))) := by
    filter_upwards [hadm, lift_mean_lim hU hV hO hVO hJ P hgr hd c, lift_chi_lim hU hV hO hJ P hcg,
      ae_lift_fld J P.xi_lim] with y h1 h2 h3 h4
    have h5 : Tendsto (fun k => P.val g k (recP V t y.1)) atTop (𝓝 (P.mhat g (recP V t y.1))) := by
      rw [show P.mhat g (recP V t y.1) = _ from h2.limsup_eq]; exact h2
    have h6 := (h3.add h5).add (h4 fun k => P.ι k (recP V t y.1))
    simp only [sub_add_cancel, zero_add, add_zero] at h6
    have h7 : Tendsto (fun k => cis (y.2 (P.χ k (P.ι k (recP V t y.1)) +
        P.ξ k (P.ι k (recP V t y.1))))) atTop (𝓝 (cis (P.mhat g (recP V t y.1)))) := by
      refine ((continuous_cis.tendsto _).comp h6).congr fun k => ?_
      show cis (_ + _) = _
      rw [map_add]
    have h8 : Tendsto (fun k => (Real.exp (P.ex k (P.ι k (recP V t y.1))) : ℂ)) atTop
        (𝓝 (Real.exp (-(greenCov (outP V t y.1) φ φ / 2)) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (P.ex_lim h1))
    have h9 := (h8.mul h7).mul_const (w (recP V t y.1))
    have e : w (recP V t y.1) *
        charGaussian (P.mhat g (recP V t y.1)) (greenCov (outP V t y.1) φ φ) =
        (Real.exp (-(greenCov (outP V t y.1) φ φ / 2)) : ℂ) * cis (P.mhat g (recP V t y.1)) *
          w (recP V t y.1) := by
      rw [mul_comm]
      congr 1
      unfold charGaussian cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [e]
    exact h9
  have h10 := tendsto_integral_of_dominated_convergence (μ := flatLift J O)
    (fun y => Real.exp 1 * ‖w (recP V t y.1)‖)
    (fun k => ((hRm k).mul hwm).aestronglyMeasurable) (hi.norm.const_mul _) hRb hlim
  have h11 := tendsto_nhds_unique h10
    (tendsto_const_nhds.congr fun k => claim1 k)
  rw [h11]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

end Main

/-- **The lifted exit law is a coupling with the flat field in the sense of `PlaneChar`.** -/
theorem plane_char (hp : p.good) (hd : MeanDual p) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O) (hJ : ExitPrescription p m V J)
    (hfin : ∀ S, FinAt V (flatLift J O) S) :
    ∃ Mh : ℝ → TestC → ℝ × PlaneRay → ℝ, PlaneChar p V (flatLift J O) Mh := by
  obtain ⟨c⟩ := exists_cuts hO.2.2
  choose g hg hgr hcg using fun t => exists_mean hU hV hJ t
  let P : ∀ (t : ℝ) (φ : TestC), Pick p V O t φ := fun t φ =>
    Classical.choice (exists_pick p hV.1 hVO t φ)
  have hadm : ∀ᵐ y ∂flatLift J O, Adm p V (rayDecode y.1) := ae_lift_ray hU hO hJ (ae_adm hJ)
  have hgl : ∀ t, ∀ᵐ y ∂flatLift J O, (rayDecode y.1).grounded p m (cap V t (rayDecode y.1))
      (g t (recP V t y.1)) := fun t => ae_lift_ray hU hO hJ
        (q := fun e => e.grounded p m (cap V t e) (g t (capRec V t e))) (hgr t)
  have hK : ∀ {e : PlaneRay}, Adm p V e → ∀ t, IsClosed (e.trace (cap V t e)) ∧
      e.trace (cap V t e) ⊆ points O := fun h t => ⟨(h.compact_trace _).isClosed,
        (h.trace_subset hV.1 (cap_le V t _)).trans hVO.2⟩
  refine ⟨fun t φ => (P t φ).mhat (g t), lift_snd J, hadm, hfin,
    fun t φ => (P t φ).measurable_mhat (hg t), fun t a b φ χ => ?_, fun t φ => ?_, fun t φ => ?_⟩
  · filter_upwards [mhat_eq hU hV hO hVO hJ (P t (a • φ + b • χ)) (hgr t) hd c,
      mhat_eq hU hV hO hVO hJ (P t φ) (hgr t) hd c, mhat_eq hU hV hO hVO hJ (P t χ) (hgr t) hd c,
      hadm, hgl t] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    exact Cuts.pm_lin hU.1.2 (hK h4 t).1 hU.2.2.2.2 h5.1.1 (hK h4 t).2 a b φ χ
  · filter_upwards [mhat_eq hU hV hO hVO hJ (P t φ) (hgr t) hd c, hadm, hgl t] with y h1 h4 h5 h6
    rw [h1]
    exact Cuts.pm_off hU.1.2 (hK h4 t).1 hU.2.2.2.2 (hK h4 t).2 h5 h6
  · exact lift_charAt hU hV hO hVO hJ (P t φ) (hgr t) hp hd c (hcg t)

end IGBlueprint.Lib.N22_1Fin
