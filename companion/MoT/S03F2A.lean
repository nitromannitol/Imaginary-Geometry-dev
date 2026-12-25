import LQGMetric.Papers.CONF.S3D112M2
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N76_1FinRefl
import Mathlib

/-!
# F2, part A: the Green form of a bounded open set, on tests of the plane

`rz V φ` is the vector of `H₀¹(V)` which represents `f ↦ ∫ φ f`; `gq V φ ψ = ∬ φ G_V ψ`. Tests
`-Δf/2π`, `f ∈ C_c^∞(V)`, are dense for this form (`exists_approx`); it is invariant under conjugation
(`gq_conj`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovExt LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S03F2

variable {V : Window}

/-- the Riesz vector of `φ 1_V` -/
def rz (V : Window) (φ : PlaneTest) : GradSpace V := rieszFun V ((V : Set ℂ).indicator φ)

/-- the Green form `∬ φ G_V ψ` -/
def gq (V : Window) (φ ψ : PlaneTest) : ℝ :=
  zeroGFFTestCov V ((V : Set ℂ).indicator φ) ((V : Set ℂ).indicator ψ)

theorem rz_mem (φ : PlaneTest) : rz V φ ∈ gradClosure V (zeroSpace V) := rieszFun_mem V _

theorem gq_eq (hV : Bornology.IsBounded (V : Set ℂ)) (φ ψ : PlaneTest) :
    gq V φ ψ = ⟪rz V φ, rz V ψ⟫ :=
  (inner_rieszFun (admissible_bddOn hV (extZeroTest V φ)) (admissible_bddOn hV (extZeroTest V ψ))).symm

/-- the representing property -/
theorem rz_inner (hV : Bornology.IsBounded (V : Set ℂ)) (φ : PlaneTest) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (V : Set ℂ)) : ⟪rz V φ, gradFeat V f⟫ = ∫ x, φ x * f x := by
  have hD := isDNSpace_zeroSpace (V : Set ℂ)
  by_cases hne : (V : Set ℂ).Nonempty
  · have hpos : ∃ g ∈ zeroSpace (V : Set ℂ), 0 < dirichletEnergyOn V g :=
      exists_pos_energy_zeroSpace_m7d V.isOpen hne
    have hadm := admissible_bddOn hV (extZeroTest V φ)
    obtain ⟨hm, ⟨C, hC⟩, -⟩ := (extZeroTest V φ).2
    rw [rz, rieszFun, inner_sub_left]
    change ⟪rieszVec V (zeroSpace V) (testMeasPos (extZeroTest V φ).1), gradFeat V f⟫ -
      ⟪rieszVec V (zeroSpace V) (testMeasNeg (extZeroTest V φ).1), gradFeat V f⟫ = _
    rw [pair_rieszVec hD hadm.1 hpos f hf, pair_rieszVec hD hadm.2 hpos f hf,
      MarkovNorm.integral_testMeas_sub hm hC hf]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (V : Set ℂ).indicator φ x * f x = φ x * f x
    by_cases hx : x ∈ (V : Set ℂ)
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hf.2.2 h'), mul_zero, mul_zero]
  · have h0 : f = 0 := funext fun x =>
      image_eq_zero_of_notMem_tsupport fun h => hne ⟨x, hf.2.2 h⟩
    have h1 : gradFeat (V : Set ℂ) f = 0 := by
      refine gradFeat_eq_zero_of_energy hD hf ?_
      rw [not_nonempty_iff_eq_empty.1 hne]; simp [dirichletEnergyOn]
    rw [h1, inner_zero_right, h0]; simp

theorem rz_unique (hV : Bornology.IsBounded (V : Set ℂ)) {φ : PlaneTest} {v : GradSpace V}
    (hv : v ∈ gradClosure V (zeroSpace V))
    (h : ∀ f ∈ zeroSpace (V : Set ℂ), ⟪v, gradFeat V f⟫ = ∫ x, φ x * f x) : rz V φ = v :=
  LQGMetric.eq_of_mem_gradClosure (rz_mem φ) hv fun f hf => by rw [rz_inner hV φ hf, h f hf]

theorem integrable_mul_zs (φ : PlaneTest) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (V : Set ℂ)) :
    Integrable fun x => φ x * f x :=
  (φ.continuous.mul hf.1.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

theorem rz_sub (hV : Bornology.IsBounded (V : Set ℂ)) (φ ψ : PlaneTest) :
    rz V (φ - ψ) = rz V φ - rz V ψ := by
  refine rz_unique hV (sub_mem (rz_mem _) (rz_mem _)) fun f hf => ?_
  rw [inner_sub_left, rz_inner hV φ hf, rz_inner hV ψ hf,
    ← integral_sub (integrable_mul_zs φ hf) (integrable_mul_zs ψ hf)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = (φ x - ψ x) * f x
  ring

/-- the test `-Δf/2π`, `f ∈ C_c^∞(V)` -/
def lp (f : zsSub (V : Set ℂ)) : PlaneTest := cmTest (zsTest f.2)

theorem lp_eq (f : zsSub (V : Set ℂ)) (x : ℂ) : lp f x = cmTestOn f x := rfl

theorem rz_lp (hV : Bornology.IsBounded (V : Set ℂ)) (f : zsSub (V : Set ℂ)) :
    rz V (lp f) = gradFeat V f.1 := by
  have hadm := zbAdmissible_of_isBounded hV
  refine rz_unique hV (gradFeat_mem_gradClosure f.2) fun g hg => ?_
  have h1 := rz_inner hV (LQGMetric.GM.testIncl V ⊤ (cmTestOn f)) hg
  have e : ⇑(LQGMetric.GM.testIncl V ⊤ (cmTestOn f)) = cmTestOn f := LQGMetric.GM.coe_testIncl le_top _
  have h2 : rz V (LQGMetric.GM.testIncl V ⊤ (cmTestOn f)) = gradFeat V f.1 := by
    rw [← DFGPS.zbRiesz_cmTestOn' hadm f, rz, e]
    have : (V : Set ℂ).indicator (cmTestOn f : ℂ → ℝ) = cmTestOn f := by
      funext x
      by_cases hx : x ∈ (V : Set ℂ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, (cmTestOn f).zero_on_compl hx]; rfl
    rw [this]; rfl
  rw [← h2, h1, e]
  rfl

theorem rz_zero {φ : PlaneTest} (h : ∀ x ∈ (V : Set ℂ), φ x = 0) : rz V φ = 0 := by
  have : (V : Set ℂ).indicator (φ : ℂ → ℝ) = 0 := by
    funext x
    by_cases hx : x ∈ (V : Set ℂ)
    · rw [indicator_of_mem hx, h x hx, Pi.zero_apply]
    · rw [indicator_of_notMem hx, Pi.zero_apply]
  rw [rz, this, rieszFun_zero]

/-- The tests `-Δf/2π` are dense for the Green form. -/
theorem exists_approx (hV : Bornology.IsBounded (V : Set ℂ)) (φ : PlaneTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : zsSub (V : Set ℂ), ‖rz V φ - gradFeat V f.1‖ < ε ∧ gq V (φ - lp f) (φ - lp f) < ε ^ 2 := by
  obtain ⟨f, hf⟩ := (Metric.denseRange_iff.1 (denseRange_gradLin V))
    ⟨rz V φ, rz_mem φ⟩ ε hε
  have h1 : ‖rz V φ - gradFeat V f.1‖ < ε := by
    rw [dist_eq_norm] at hf; exact hf
  refine ⟨f, h1, ?_⟩
  rw [gq_eq hV, rz_sub hV, rz_lp hV, real_inner_self_eq_norm_sq]
  exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero

/-! ## Conjugation -/

theorem top_star : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)

/-- `φ ∘ conj` -/
def cj (φ : PlaneTest) : PlaneTest := Lib.N76_1Reflection.conjTest top_star φ

theorem cj_apply (φ : PlaneTest) (z : ℂ) : cj φ z = φ (star z) := rfl

theorem cj_sub (φ ψ : PlaneTest) : cj (φ - ψ) = cj φ - cj ψ := map_sub _ _ _

theorem zcov_conj (A : Window) (φ ψ : PlaneTest) {B : Window}
    (hB : ∀ z, z ∈ (B : Set ℂ) ↔ star z ∈ (A : Set ℂ)) :
    gq B (cj φ) (cj ψ) = gq A φ ψ := by
  have h1 := CONF.zeroGFFTestCov_affine_ind (r := -1) (z := 0) (by norm_num) A φ ψ
  have h2 := InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_image_reflectC_comp
    (affOpens (-1) 0 A : Set ℂ)
    ((affOpens (-1) 0 A : Set ℂ).indicator (testAffinePull (-1) 0 φ))
    ((affOpens (-1) 0 A : Set ℂ).indicator (testAffinePull (-1) 0 ψ))
  have ha : ∀ x : ℂ, affMap (-1) 0 (InteractingSLE.LP.reflectC x) = star x := fun x => by
    simp [affMap, InteractingSLE.LP.reflectC]
  have hs : InteractingSLE.LP.reflectC '' (affOpens (-1) 0 A : Set ℂ) = B := by
    ext z
    rw [hB]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h3 : affMap (-1) 0 w ∈ (A : Set ℂ) := hw
      rwa [← InteractingSLE.LP.reflectC_reflectC w, ha] at h3
    · intro hz
      refine ⟨InteractingSLE.LP.reflectC z, ?_, InteractingSLE.LP.reflectC_reflectC z⟩
      show affMap (-1) 0 _ ∈ (A : Set ℂ)
      rw [ha]; exact hz
  have he : ∀ χ : PlaneTest, (fun z => (affOpens (-1) 0 A : Set ℂ).indicator (testAffinePull (-1) 0 χ)
      (InteractingSLE.LP.reflectC z)) = (B : Set ℂ).indicator (cj χ) := fun χ => by
    funext z
    have h4 : InteractingSLE.LP.reflectC z ∈ (affOpens (-1) 0 A : Set ℂ) ↔ z ∈ (B : Set ℂ) := by
      rw [hB, ← ha]; rfl
    by_cases hz : z ∈ (B : Set ℂ)
    · rw [indicator_of_mem hz, indicator_of_mem (h4.2 hz), CONF.coe_testAffinePull_eq (by norm_num),
        Function.comp_apply, ha]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (h4.1 h)]
  rw [he, he, hs, h1] at h2
  rw [gq, h2, gq]; norm_num

end MoT.S03F2
