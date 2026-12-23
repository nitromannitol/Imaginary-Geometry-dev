import IGBlueprint.Lib.N22_1FinLims
import IGBlueprint.Lib.N22_1FinCharDef
import IGBlueprint.Lib.N22_1KernShift

/-!
# Node 22.1, uniqueness: directions of the flat field under the lifted law

`lift_dir`: a weight read from the stopped record, supported where `θ` avoids the trace, does not
feel the shift of the flat field by `θ`; hence characters transform under `Lθ` as Gaussian ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {t : ℝ}

variable {J : Measure (ExitPair U)} [IsProbabilityMeasure J]

instance : SFinite (flatLift J O) := by unfold flatLift; infer_instance

/-- the conditional mean of a weight given the field on `O` -/
def bk (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) (v : RayPath → ℂ)
    (y : Fld O) : ℂ := ∫ s, v s ∂rayCond J O y

theorem measurable_bk {v : RayPath → ℂ} (hv : Measurable v) : Measurable (bk J O v) := by
  have h : StronglyMeasurable fun q : Fld O × RayPath => v q.2 :=
    (hv.comp measurable_snd).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := rayCond J O)).measurable

theorem mres : Measurable (restrictField (U := ⊤) O) := N2_3R.measurable_restrictField le_top

/-- the kernel of the lifted law -/
def kp (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) : Kernel (Fld ⊤) RayPath :=
  (rayCond J O).comap (restrictField O) mres

instance : IsMarkovKernel (kp J O) := by unfold kp; infer_instance

theorem flatLift_eq : flatLift J O = (flat ⊗ₘ kp J O).map Prod.swap := rfl

theorem integrable_lift {F : RayPath × Fld ⊤ → ℂ} (hF : Measurable F)
    (hi : Integrable F (flatLift J O)) : Integrable (fun x : Fld ⊤ × RayPath => F x.swap)
      (flat ⊗ₘ kp J O) := by
  rw [flatLift_eq, integrable_map_measure hF.aestronglyMeasurable measurable_swap.aemeasurable] at hi
  exact hi

/-- **Fubini for the lifted law.** -/
theorem integral_flatLift {F : RayPath × Fld ⊤ → ℂ} (hF : Measurable F)
    (hi : Integrable F (flatLift J O)) :
    ∫ y, F y ∂flatLift J O = ∫ x, ∫ s, F (s, x) ∂rayCond J O (restrictField O x) ∂flat := by
  have h1 := integrable_lift hF hi
  rw [flatLift_eq, integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable]
  exact Measure.integral_compProd h1

theorem integrable_bk {v : RayPath → ℂ} (hv : Measurable v)
    (hi : Integrable (fun y => v y.1) (flatLift J O)) :
    Integrable (fun x => bk J O v (restrictField O x)) flat := by
  have h1 := integrable_lift (hv.comp measurable_fst) hi
  exact h1.integral_compProd

theorem integral_weight {v : RayPath → ℂ} (hv : Measurable v)
    (hi : Integrable (fun y => v y.1) (flatLift J O)) {g : Fld ⊤ → ℂ} (hg : Measurable g)
    (hgb : ∀ x, ‖g x‖ ≤ 1) :
    ∫ y, g y.2 * v y.1 ∂flatLift J O = ∫ x, g x * bk J O v (restrictField O x) ∂flat := by
  have hm : Measurable fun y : RayPath × Fld ⊤ => g y.2 * v y.1 :=
    (hg.comp measurable_snd).mul (hv.comp measurable_fst)
  have hi' : Integrable (fun y : RayPath × Fld ⊤ => g y.2 * v y.1) (flatLift J O) :=
    hi.bdd_mul (c := 1) (hg.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => hgb _)
  rw [integral_flatLift hm hi']
  exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul (g x) v)

/-- **Weights of the record transform under the directions off the trace.** -/
theorem lift_dir (hp : p.good) (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hJ : ExitPrescription p m V J) {v : ℝ × PlaneRay → ℂ}
    (hv : Measurable v) {C : ℝ} (hC : ∀ y, ‖v y‖ ≤ C)
    (hi : Integrable (fun y => v (recP V t y.1)) (flatLift J O)) (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (hθ : ∀ e, Adm p V e → v (capRec V t e) ≠ 0 → tsupport θ.1 ⊆ e.outside (cap V t e))
    (χ : TestC) :
    ∫ y, cis (y.2 (χ + lapT θ)) * v (recP V t y.1) ∂flatLift J O =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ y, cis (y.2 χ) * v (recP V t y.1) ∂flatLift J O := by
  have hvm : Measurable fun s : RayPath => v (recP V t s) := hv.comp (measurable_recP V t)
  have hcis : ∀ ψ : TestC, Measurable fun x : Fld ⊤ => cis (x ψ) := fun ψ =>
    continuous_cis.measurable.comp (measurable_distOn_apply _)
  rw [integral_weight hvm hi (hcis _) fun x => (norm_cis1 _).le,
    integral_weight hvm hi (hcis _) fun x => (norm_cis1 _).le]
  have hbm := measurable_bk (J := J) (O := O) hvm
  refine flat_dir θ (hbm.comp mres) (integrable_bk hvm hi) (fun s => ?_) χ
  -- the shift
  set C' : ℝ := max C 1 with hC'
  have hC0 : 0 < C' := lt_max_of_lt_right one_pos
  have hsup : tsupport (s • θ).1 ⊆ tsupport θ.1 := by
    show tsupport (fun z => s * θ.1 z) ⊆ _
    exact tsupport_mul_subset_right
  have h1 := N22_1Kern.cond_ray_shift hp hU hV hO hVO hJ (exitStop_cap hJ t)
    (v := fun y => ((C'⁻¹ : ℝ) : ℂ) * v y) (hv.const_mul _) (fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hC0)]
      rw [inv_mul_le_iff₀ hC0, mul_one]
      exact (hC y).trans (le_max_left _ _)) (s • θ) (by
      filter_upwards [ae_adm hJ] with x hx h0
      exact hsup.trans (hθ x.1 hx (right_ne_zero_of_mul h0)))
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  have hrU : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hOU
  have h2 : ∀ᵐ x ∂J, bk J O (fun s => v (recP V t s)) (restrictField O x.2 + regular O (s • θ).1) =
      bk J O (fun s => v (recP V t s)) (restrictField O x.2) := by
    filter_upwards [h1] with x hx
    have hcc : ((C'⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 hC0).ne'
    have e1 : ∀ y : Fld O, ∫ s, ((C'⁻¹ : ℝ) : ℂ) * v (cap V t (rayDecode s),
        (rayDecode s).absolute (cap V t (rayDecode s))) ∂rayCond J O y =
        ((C'⁻¹ : ℝ) : ℂ) * bk J O (fun s => v (recP V t s)) y := fun y => integral_const_mul _ _
    rw [e1, e1] at hx
    exact mul_left_cancel₀ hcc hx
  have hset : MeasurableSet {f : Fld O | bk J O (fun s => v (recP V t s)) (f + regular O (s • θ).1) =
      bk J O (fun s => v (recP V t s)) f} :=
    measurableSet_eq_fun (hbm.comp (N25_2.measurable_add_fld _)) hbm
  have hXm : Measurable fun x : ExitPair U => restrictField O x.2 := hrU.comp measurable_snd
  have h3 := (ae_map_iff hXm.aemeasurable hset).2 h2
  have h4 : (J.map fun x : ExitPair U => restrictField O x.2) =
      (gffLaw U m).map (restrictField O) := by
    rw [← gff_map_eq hU hJ.1, Measure.map_map hrU measurable_snd]; rfl
  rw [h4] at h3
  have h5 := ae_of_ae_map mres.aemeasurable ((flat_equiv hU hO.2.2 hO.1).1.ae_le h3)
  filter_upwards [h5] with x hx
  have e2 : restrictField O (x + regular ⊤ (s • θ).1) =
      restrictField O x + regular O (s • θ).1 := by
    refine N25_2.fld_ext fun φ => ?_
    have hc : ∀ W : Window, LocallyIntegrableOn (s • θ).1 (points W) := fun W =>
      (s • θ).2.1.continuous.locallyIntegrable.locallyIntegrableOn _
    rw [N2_3R.restrictField_apply le_top]
    show x (asTest ⊤ φ) + regular ⊤ (s • θ).1 (asTest ⊤ φ) =
      restrictField O x φ + regular O (s • θ).1 φ
    rw [N2_3R.restrictField_apply le_top, N25_2.regular_apply (hc _), N25_2.regular_apply (hc _)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => by
      show _ * asTest ⊤ φ z = _
      rw [N4_7.asTest_apply le_top])
  show bk J O _ (restrictField O (x + regular ⊤ (s • θ).1)) = _
  rw [e2]
  exact hx

end IGBlueprint.Lib.N22_1Fin
