import IGBlueprint.Lib.N12_2FinInp
import IGBlueprint.Lib.N9_4Fin
import IGBlueprint.Lib.N7_4Proof

/-!
# Node 12.2: the comparison law

`Wt`: the total weight of the compatible copies, finite. `q_le`, `le_q`: the comparison law and the reference law.
`domStep : DomStep S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem stat_Q (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : p.stationary k (p.Q k) :=
  (N9_4Fin.n9_4_of N7_4Proof.n7_4 k p hk hp hw).2.1

theorem prob_Q (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : IsProbabilityMeasure (p.Q k) := by
  obtain ⟨J, ⟨h1, h2, -, h3, -⟩, -⟩ := stat_Q hk hp hw
  rw [← h2]; exact (Measure.isProbabilityMeasure_map_iff h3.1).2 h1

/-! ### Weights -/

/-- The total weight of the compatible copies. -/
def Wt (S : Sys k p) : ℝ≥0∞ := ∑' C : {C : Copy S.A // C.compatible}, ENNReal.ofReal (Real.exp (-idx C.1))

theorem geo_fin : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(n : ℝ))) ≠ ⊤ := by
  have h : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-(n : ℝ))) = ENNReal.ofReal (Real.exp (-1)) ^ n := fun n => by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
  simp only [h, ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  rw [ENNReal.ofReal_lt_one]
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)

theorem wt_fin (S : Sys k p) : Wt S ≠ ⊤ := by
  have := finite_end
  have := Fintype.ofFinite (((e : End) → Fin (S.A e).m) × ((e : End) → Fin (S.A e).w) × ((e : End) → Fin (S.A e).m) × (End → Fin 3))
  set φ : {C : Copy S.A // C.compatible} → (((e : End) → Fin (S.A e).m) × ((e : End) → Fin (S.A e).w) × ((e : End) → Fin (S.A e).m) × (End → Fin 3)) × ℕ × ℕ := fun C =>
    ((C.1.i, C.1.h, C.1.j, fun e => ⟨C.1.y e + 1 - C.1.x e, by have := C.2 e; omega⟩), C.1.x .bottom, C.1.x .top) with hφ
  have hi : Function.Injective φ := by
    rintro ⟨⟨i, h, j, x, y⟩, hC⟩ ⟨⟨i', h', j', x', y'⟩, hC'⟩ e
    simp only [hφ, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2, e3, e4⟩, e5, e6⟩ := e
    subst e1 e2 e3
    obtain rfl : x = x' := funext fun a => by cases a <;> assumption
    have e7 : y = y' := funext fun a => by
      have h1 := Fin.mk.inj_iff.1 (congrFun e4 a)
      have h2 := hC a
      have h3 := hC' a
      simp only at h2 h3
      omega
    subst e7; rfl
  set g : (((e : End) → Fin (S.A e).m) × ((e : End) → Fin (S.A e).w) × ((e : End) → Fin (S.A e).m) × (End → Fin 3)) × ℕ × ℕ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(t.2.1 : ℝ))) * ENNReal.ofReal (Real.exp (-(t.2.2 : ℝ))) with hg
  have h1 : Wt S = ∑' C, g (φ C) := tsum_congr fun C => by
    show ENNReal.ofReal (Real.exp (-((C.1.x .bottom + C.1.x .top : ℕ) : ℝ))) = _
    simp only [hg]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [h1]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective hi g)
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun t _ => ?_
  rw [ENNReal.tsum_prod']
  simp only [hg, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top geo_fin geo_fin

/-! ### The comparison law on one copy -/

section One

variable (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)
  (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {P : Measure Chain} (hP : StripChain p k P)
include hC hD

theorem ref_ae {B : Set Update} (hB : MeasurableSet B) (h : ∀ᵐ X ∂S.inp P D C, ∀ᵐ z ∂(S.F C D).reference X, (X, z) ∈ B) :
    ∀ᵐ z ∂S.ref P D C, z ∈ B := by
  rw [ae_iff]
  show S.ref P D C Bᶜ = 0
  rw [← lintegral_indicator_one hB.compl]
  refine (lint_ref' (ff S hC hD) (measurable_one.indicator hB.compl)).trans ?_
  refine (lintegral_congr_ae (h.mono fun X hX => ?_)).trans lintegral_zero
  refine (lintegral_congr_ae (hX.mono fun z hz => ?_)).trans lintegral_zero
  exact indicator_of_notMem (fun h' => (h' : ¬ _) hz) _

include hk hp hw hP

theorem den_bd : ∀ᵐ z ∂S.ref P D C, ENNReal.ofReal (1 / S.M ^ 2) ≤ S.den D C z ∧ S.den D C z ≤ ENNReal.ofReal S.M := by
  have hQ := prob_Q hk hp hw
  have md := meas_den S hC hD hQ
  exact ref_ae S hC hD (B := {z | ENNReal.ofReal (1 / S.M ^ 2) ≤ S.den D C z ∧ S.den D C z ≤ ENNReal.ofReal S.M})
    ((measurableSet_le measurable_const md).inter (measurableSet_le md measurable_const))
    ((inp_ac S hC hD hk hp hw hP).ae_le (den_bd' S hC hD hQ))

theorem q_le {G : Set Update} (hG : MeasurableSet G) : S.qOne P D C G ≤
    ENNReal.ofReal (Real.exp (-idx C)) * (ENNReal.ofReal S.M * S.ref P D C G) := by
  unfold Sys.qOne
  rw [withDensity_apply _ hG, ← mul_assoc, ← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [den_bd S hC hD hk hp hw hP] with z hz using mul_le_mul' le_rfl hz.2

theorem le_q {G : Set Update} (hG : MeasurableSet G) : S.ref P D C G ≤
    ENNReal.ofReal (S.M ^ 2 * Real.exp (idx C)) * S.qOne P D C G := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  unfold Sys.qOne
  rw [withDensity_apply _ hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [den_bd S hC hD hk hp hw hP] with z hz
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (S.M ^ 2 * Real.exp (idx C)) * (ENNReal.ofReal (Real.exp (-idx C)) * ENNReal.ofReal (1 / S.M ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.exp_neg]
        have := Real.exp_pos (idx C : ℝ)
        rw [show S.M ^ 2 * Real.exp (idx C) * ((Real.exp (idx C))⁻¹ * (1 / S.M ^ 2)) = 1 by field_simp, ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hz.1)

end One

theorem qLaw_apply (S : Sys k p) (P : Measure Chain) (D : ℝ) {G : Set (Copy S.A × Update)} (hG : MeasurableSet G) :
    S.qLaw P D G = ∑' C : {C : Copy S.A // C.compatible}, S.qOne P D C.1 {u | (C.1, u) ∈ G} := by
  unfold Sys.qLaw
  rw [Measure.sum_apply _ hG]
  exact tsum_congr fun C => Measure.map_apply measurable_prodMk_left hG

theorem ev_le (S : Sys k p) {A : Measure Update} {P : Measure Chain} (hP : ChainOf k p A P) {C : Copy S.A} (hC : C.compatible)
    {D : ℝ} (hD : Adm S D) {G : Set Update} (hG : MeasurableSet G) : Ev S P D C G ≤ A {u | u ∈ S.fit D C ∧ S.obs D C u ∈ G} := by
  have hm : MeasurableSet {u | u ∈ S.fit D C ∧ S.obs D C u ∈ G} :=
    ((ms S hC hD _ _).prod (os S hC hD)).inter (meas_obs S C D hG)
  rw [← hP.2.2, Measure.map_apply_of_aemeasurable hP.2.1 hm]
  exact measure_mono fun X hX => hX.2

/-- **The step `DomStep`.** -/
theorem domStep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : DomStep S := by
  intro A P hP
  obtain ⟨D₁, h1⟩ := adm_ev S
  have hM : 0 < S.M := one_pos.trans_le S.hM
  refine ⟨S.M ^ 2 * ((Wt S).toReal + 1), D₁, by positivity, fun D hD G t hG ht => ?_⟩
  have hA := h1 D hD
  rw [qLaw_apply S P D (measurable_snd hG)]
  calc _ ≤ ∑' C : {C : Copy S.A // C.compatible}, ENNReal.ofReal (Real.exp (-idx C.1)) * (ENNReal.ofReal (S.M ^ 2) * t) := by
        refine ENNReal.tsum_le_tsum fun C => (q_le S C.2 hA hk hp hw hP.1 hG).trans (mul_le_mul' le_rfl ?_)
        rw [pow_two, ENNReal.ofReal_mul hM.le, mul_assoc]
        exact mul_le_mul' le_rfl ((ref_le S C.2 hA hk hp hw hP.1 hG).trans
          (mul_le_mul' le_rfl ((ev_le S hP C.2 hA hG).trans (ht C.1 C.2))))
    _ = Wt S * (ENNReal.ofReal (S.M ^ 2) * t) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal ((Wt S).toReal + 1) * (ENNReal.ofReal (S.M ^ 2) * t) := by
        refine mul_le_mul' ?_ le_rfl
        conv_lhs => rw [← ENNReal.ofReal_toReal (wt_fin S)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (S.M ^ 2)]

end IGBlueprint.Lib.N12_2Fin
