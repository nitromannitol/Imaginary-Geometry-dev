import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N4_7Inv

/-!
# Node 22.1: the integer of the proper field next to the plane ray

On the pasted law the field `h` on `U` differs on `O` from the canonical lift of the plane field by
an integer multiple of `r` (`exists_gap`). `lev M` is the integer that matches `h` near the origin
with a lift `M` of the conditional mean (`lev_spec`). The transformation rule for the characters of
`h` survives the restriction to `lev M = k` (`paste_sel`), and the pasted law is quasi-invariant
under `h ↦ h + r θ₀` with `θ₀ = 1` on `O` (`paste_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section Shift

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {ν : Measure X} {P : Measure Z}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure P] {u : X → Y} {v : Z → Y}

/-- A quasi-invariant map which preserves the reading acts on the glued law. -/
theorem glue_shift (hu : Measurable u) (hv : Measurable v) (hac : P.map v ≪ ν.map u) {S : Z → Z}
    (hS : Measurable S) (hSP : P.map S ≪ P) (hvS : ∀ z, v (S z) = v z) :
    (glue ν P u v hu).map (Prod.map id S) ≪ glue ν P u v hu := by
  have := isProb_weight hu hv hac
  have := prob_map (P := P) hv
  set κ := condDistrib id v P
  have h1 : (P.map v) ⊗ₘ κ = P.map fun z => (v z, z) :=
    compProd_map_condDistrib (μ := P) (X := v) (Y := id) hv.aemeasurable
      measurable_id.aemeasurable
  have hm : Measurable fun z => (v z, z) := hv.prodMk measurable_id
  have h2 : (P.map v) ⊗ₘ (κ.map S) ≪ (P.map v) ⊗ₘ κ := by
    rw [Measure.compProd_map hS, h1, Measure.map_map (measurable_id.prodMap hS) hm]
    have e : (P.map (Prod.map id S ∘ fun z => (v z, z))) = (P.map S).map fun z => (v z, z) := by
      rw [Measure.map_map hm hS]
      congr 1
      funext z
      exact Prod.ext (hvS z).symm rfl
    rw [e]
    exact hSP.map hm
  have h3 := h2.kernel_of_compProd
  rw [← map_weight hu hac] at h3
  have h4 := ae_of_ae_map hu.aemeasurable h3
  unfold glue
  rw [← Measure.compProd_map hS]
  refine Measure.AbsolutelyContinuous.compProd_right ?_
  filter_upwards [h4] with x hx
  rw [Kernel.map_apply _ hS, Kernel.comap_apply]
  rwa [Kernel.map_apply _ hS] at hx

end Shift

variable {U O : Window} {m : ℂ → ℝ} {p : Seed} {ν : Measure (PlanePair p)}

/-- a test of the plane read as a test of `U` -/
abbrev toW (U : Window) (φ : ℂ → ℝ) : Test U := asTest U φ

theorem toW_apply {U : Window} {φ : TestC} (h : tsupport φ ⊆ points U) (z : ℂ) :
    toW U φ z = φ z :=
  N4_7Inv.asTest_apply_of (V := U) φ φ.contDiff φ.hasCompactSupport h z

theorem toW_mass {U : Window} {φ : TestC} (h : tsupport φ ⊆ points U) :
    mass (toW U φ) = mass φ :=
  integral_congr_ae (Eventually.of_forall fun z => toW_apply h z)

/-- `h` differs on `O` from the canonical lift by `r l`. -/
def Gap (O : Window) (x : PlanePair p × Fld U) (l : ℤ) : Prop :=
  ∀ χ : TestC, tsupport χ ⊆ points O → x.2 (toW U χ) = x.1.2.rep χ + p.r * l * mass χ

/-- the integer which matches `h` near the origin with the lift `M` -/
def lev (M : PlanePair p → PlaneField) (x : PlanePair p × Fld U) : ℤ :=
  nIdx p.r fun k => x.2 (toW U (nearTest k)) - M x.1 (nearTest k)

theorem nearTest_tsupport {O : Window} (h0 : (0 : ℂ) ∈ points O) :
    ∀ᶠ k in atTop, tsupport (nearTest k) ⊆ points O := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 O.isOpen 0 h0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (δ / 2) ^ 2) (show (1 : ℝ) < 4 by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hc : tsupport (nearTest k) ⊆ Metric.closedBall 0 (δ / 2) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    have h1 := nearTest_supp hz
    have h2 : 2 / (δ / 2) ^ 2 < 4 ^ k := hN.trans_le (pow_le_pow_right₀ (by norm_num) hk)
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : ‖z‖ ^ 2 < (δ / 2) ^ 2 := lt_of_mul_lt_mul_left (h1.trans h2) (by positivity)
    rw [mem_closedBall_zero_iff]
    exact (abs_le_of_sq_le_sq h3.le (by positivity)).trans' (le_abs_self _)
  refine hc.trans ((Metric.closedBall_subset_ball (by linarith)).trans hb)

section Facts

variable (hp : p.good) (hJ : PlanePrescription p ν) (hsnd : ν.map Prod.snd = wpField p.r)
  (hU : properData U m) (hOU : insideCompactly O U) (hO : (points O).Nonempty)
include hp hU hOU hO hsnd hJ

theorem exists_gap : ∀ᵐ x ∂paste ν hp hU O, ∃ l : ℤ, Gap O x l := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have hr := r_pos hp
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  filter_upwards [paste_read hp hJ hsnd hU hOU hO] with x hx
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 (hx : reduceField p.r _ = reduceField p.r _).symm
  refine ⟨j, fun χ hχ => ?_⟩
  let χ' : Test O := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩
  have h1 := congrArg (fun g : Fld O => g χ') hj
  have h1 : restrictField O x.2 χ' = (shift (restrictField O x.1.2.rep) (j * p.r)) χ' := h1
  rw [N21_2Fin.shift_apply, N2_3R.restrictField_apply hOU', N2_3R.restrictField_apply le_top] at h1
  have e1 : asTest U χ' = toW U χ := rfl
  have e2 : asTest ⊤ χ' = χ := DFunLike.ext _ _ fun z => N4_7.asTest_apply le_top χ' z
  rw [e1, e2] at h1
  rw [h1, show mass χ' = mass χ from rfl]
  ring

theorem lev_spec (h0 : (0 : ℂ) ∈ points O) {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField}
    {n : PlanePair p → ℤ} (h : StopData ν τ M n) :
    ∀ᵐ x ∂paste ν hp hU O, ∃ l : ℤ, Gap O x l ∧
      lev M x = l + nIdx p.r (fun k => dif Prod.snd M (nearTest k) x.1) ∧
      Tendsto (fun k => x.2 (toW U (nearTest k)) - M x.1 (nearTest k)) atTop
        (𝓝 (p.r * lev M x)) := by
  have := hJ.1
  have hr := r_pos hp
  have h1 := (paste_fst hp hJ hsnd hU hOU hO).ae_le (exists_index (F := hist τ) hr
    measurable_snd.aemeasurable h.green (ae_pit hp hJ τ))
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, exists_gap hp hJ hsnd hU hOU hO]
    with x h2 h3
  obtain ⟨l, hl⟩ := h3
  set a := nIdx p.r (fun k => dif Prod.snd M (nearTest k) x.1)
  have h4 : Tendsto (fun k => x.2 (toW U (nearTest k)) - M x.1 (nearTest k)) atTop
      (𝓝 (p.r * ((l + a : ℤ) : ℝ))) := by
    have h5 := h2.const_add (p.r * l)
    rw [← mul_add] at h5
    push_cast
    refine h5.congr' ?_
    filter_upwards [nearTest_tsupport h0] with k hk
    rw [hl _ hk, mass_nearTest, dif]; ring
  have h6 : lev M x = l + a := nIdx_eq hr h4
  exact ⟨l, hl, h6, by rw [h6]; exact h4⟩

theorem aem_lev {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (h : StopData ν τ M n) : AEMeasurable (lev (U := U) M) (paste ν hp hU O) := by
  have := hJ.1
  refine (measurable_nIdx p.r).comp_aemeasurable (aemeasurable_pi_iff.2 fun k => ?_)
  have h1 : AEMeasurable (fun x => M x (nearTest k)) ν :=
    ((mean_aesm (F := hist τ) h.green _).mono (fst_le (ν := ν) τ)).aemeasurable
  refine ((measurable_distOn_apply _).comp measurable_snd).aemeasurable.sub ?_
  exact (h1.mono_ac (paste_fst hp hJ hsnd hU hOU hO)).comp_measurable measurable_fst

/-- The rule for characters with the integer in the weight. -/
theorem paste_dir_lev (h0 : (0 : ℂ) ∈ points O) {K : Set ℂ} (hK : IsCompact K)
    (hKne : (interior K).Nonempty)
    (hKO : K ⊆ points O) {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (h : StopData ν τ M n) (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) {w : PlanePair p → ℂ}
    (hw : AEStronglyMeasurable[Fst ν τ] w ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖w x‖ ≤ C)
    (θ : zsSub (U : Set ℂ)) (hθ : ∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1))
    (χ : Test U) (c : ℝ) :
    ∫ x, cis (x.2 (χ + cmTestOn θ)) * (w x.1 * cis (c * lev M x)) ∂paste ν hp hU O =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, cis (x.2 χ) * (w x.1 * cis (c * lev M x)) ∂paste ν hp hU O := by
  have := hJ.1
  have := paste_prob hp hJ hsnd hU hOU hO
  have hr := r_pos hp
  have hfst := paste_fst hp hJ hsnd hU hOU hO
  by_cases hw0 : ∀ᵐ x ∂ν, w x = 0
  · have h1 := ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hw0)
    rw [integral_eq_zero_of_ae (h1.mono fun x hx => by simp [hx]),
      integral_eq_zero_of_ae (h1.mono fun x hx => by simp [hx]), mul_zero]
  -- the direction vanishes near the origin
  have hθ0 : (0 : ℂ) ∉ tsupport θ.1 := by
    intro h1
    refine hw0 (hθ.mono fun x hx => ?_)
    by_contra h2
    exact hx h2 h1 (mem_insert _ _)
  set nt : ℕ → Test U := fun k => toW U (nearTest k)
  have hU0 : (0 : ℂ) ∈ points U := hU.2.2.1
  have hz : ∀ᶠ k in atTop, ∫ z, nt k z * θ.1 z = 0 := by
    have h1 := nearTest_tsupport (O := ⟨(tsupport θ.1)ᶜ, (isClosed_tsupport _).isOpen_compl⟩) hθ0
    filter_upwards [h1, nearTest_tsupport hU0] with k hk hk'
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    show toW U (nearTest k) z * θ.1 z = 0
    rw [toW_apply hk']
    by_cases h2 : θ.1 z = 0
    · rw [h2, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h3 => hk h3 (subset_tsupport _ h2), zero_mul]
  -- the approximate weights
  let u : ℕ → PlanePair p → ℂ := fun k x => w x * cis (-(c / p.r * M x (nearTest k)))
  have hu : ∀ k, AEStronglyMeasurable[Fst ν τ] (u k) ν := fun k => by
    have hc : Continuous fun y : ℝ => cis (-(c / p.r * y)) :=
      continuous_cis'.comp (by fun_prop)
    exact hw.mul (hc.comp_aestronglyMeasurable (mean_aesm (F := hist τ) h.green _))
  have huC : ∀ k, ∀ᵐ x ∂ν, ‖u k x‖ ≤ C := fun k => hC.mono fun x hx => by
    show ‖w x * _‖ ≤ C
    rw [norm_mul, norm_cis1, mul_one]; exact hx
  have key : ∀ k, ∫ x, cis (x.2 ((χ + (c / p.r) • nt k) + cmTestOn θ)) * u k x.1
      ∂paste ν hp hU O = (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, (χ + (c / p.r) • nt k) z *
        θ.1 z) : ℂ) * ∫ x, cis (x.2 (χ + (c / p.r) • nt k)) * u k x.1 ∂paste ν hp hU O := fun k =>
    paste_dir hp hJ hsnd hU hOU hO hK hKne hKO h hτ (hu k) (huC k) θ
      (hθ.mono fun x hx hne => hx (left_ne_zero_of_mul hne)) _
  -- the limit of the weighted characters
  have hlim : ∀ φ : Test U, Tendsto (fun k => ∫ x, cis (x.2 (φ + (c / p.r) • nt k)) * u k x.1
      ∂paste ν hp hU O) atTop (𝓝 (∫ x, cis (x.2 φ) * (w x.1 * cis (c * lev M x))
        ∂paste ν hp hU O)) := fun φ => by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => ?_)
      (integrable_const _) (fun k => ?_) ?_
    · refine AEStronglyMeasurable.mul ((N21_2Fin.measurable_cis_pair _).comp
        measurable_snd).aestronglyMeasurable ?_
      have h1 := (hu k).mono (fst_le (ν := ν) τ)
      exact (h1.mono_ac hfst).comp_measurable measurable_fst
    · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le (huC k))] with x hx
      rw [norm_mul, norm_cis1, one_mul]; exact hx
    · filter_upwards [lev_spec hp hJ hsnd hU hOU hO h0 h] with x hx
      obtain ⟨l, -, -, h3⟩ := hx
      have h4 : Tendsto (fun k => cis (c / p.r * (x.2 (nt k) - M x.1 (nearTest k)))) atTop
          (𝓝 (cis (c * lev M x))) := by
        have h5 := (continuous_cis'.tendsto _).comp (h3.const_mul (c / p.r))
        rwa [show c / p.r * (p.r * (lev M x : ℝ)) = c * lev M x by field_simp] at h5
      refine (h4.const_mul (cis (x.2 φ) * w x.1)).congr' ?_ |>.trans_eq ?_
      · refine Eventually.of_forall fun k => ?_
        show cis (x.2 φ) * w x.1 * cis (c / p.r * (x.2 (nt k) - M x.1 (nearTest k))) = cis (x.2 (φ + (c / p.r) • nt k)) * (w x.1 * cis (-(c / p.r * M x.1 (nearTest k))))
        rw [map_add, map_smul, smul_eq_mul, cis_add', mul_sub, sub_eq_add_neg, cis_add']
        ring
      · rw [mul_assoc]
  have h1 := hlim (χ + cmTestOn θ)
  have h2 := (hlim χ).const_mul (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hz] with k hk
  have e1 : χ + cmTestOn θ + (c / p.r) • nt k = χ + (c / p.r) • nt k + cmTestOn θ := by abel
  have e2 : ∫ z, (χ + (c / p.r) • nt k) z * θ.1 z = ∫ z, χ z * θ.1 z := by
    have hi : ∀ φ : Test U, Integrable fun z => φ z * θ.1 z := fun φ =>
      (φ.continuous.mul θ.2.1.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right
    have e3 : ∀ z, (χ + (c / p.r) • nt k) z * θ.1 z = χ z * θ.1 z + c / p.r * (nt k z * θ.1 z) :=
      fun z => by
        show (χ z + c / p.r * nt k z) * θ.1 z = _
        ring
    simp only [e3]
    rw [integral_add (hi χ) ((hi (nt k)).const_mul _), integral_const_mul, hk, mul_zero, add_zero]
  rw [e1, key k, e2]

end Facts

theorem avg_cis (j : ℤ) {N : ℕ} (hN : |j| < N) :
    ((N : ℂ)⁻¹) * ∑ i ∈ Finset.range N, cis (2 * π * i / N * j) = if j = 0 then 1 else 0 := by
  have hN0 : 0 < N := by
    have := (abs_nonneg j).trans_lt hN
    exact_mod_cast this
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  set ζ : ℂ := cis (2 * π / N * j) with hζ
  have hp : ∀ i : ℕ, cis (2 * π * i / N * j) = ζ ^ i := fun i => by
    rw [hζ]; unfold cis
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [hp]
  by_cases hj : j = 0
  · have : ζ = 1 := by rw [hζ, hj]; unfold cis; simp
    rw [this, ite_eq_left hj]
    simp [hNc]
  · rw [ite_eq_right hj]
    have h1 : ζ ≠ 1 := by
      rw [hζ]; unfold cis
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h2 : ((2 * π / N * j : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
        have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by push_cast; ring :
          (n : ℂ) * (2 * π * Complex.I) = ((n * (2 * π) : ℝ) : ℂ) * Complex.I))
        exact this
      have h3 : 2 * π / N * j = n * (2 * π) := by exact_mod_cast h2
      have hpi := Real.pi_pos
      have h4 : (j : ℝ) = n * N := by field_simp at h3; linarith
      have h5 : j = n * N := by exact_mod_cast h4
      have h6 : n ≠ 0 := fun h => hj (by rw [h5, h, zero_mul])
      have h7 : (N : ℤ) ≤ |j| := by
        rw [h5, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ))]
        have := Int.one_le_abs h6
        nlinarith
      omega
    have h2 : ζ ^ N = 1 := by
      rw [← hp N, show 2 * π * N / N * j = j * (2 * π) by field_simp]
      unfold cis
      exact Complex.exp_eq_one_iff.2 ⟨j, by push_cast; ring⟩
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

section Sel

variable (hp : p.good) (hJ : PlanePrescription p ν) (hsnd : ν.map Prod.snd = wpField p.r)
  (hU : properData U m) (hOU : insideCompactly O U) (hO : (points O).Nonempty)
include hp hU hOU hO hsnd hJ

/-- **The rule for characters on the event that the integer is `k`.** -/
theorem paste_sel (h0 : (0 : ℂ) ∈ points O) {K : Set ℂ} (hK : IsCompact K)
    (hKne : (interior K).Nonempty)
    (hKO : K ⊆ points O) {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (h : StopData ν τ M n) (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) {w : PlanePair p → ℂ}
    (hw : AEStronglyMeasurable[Fst ν τ] w ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖w x‖ ≤ C)
    (θ : zsSub (U : Set ℂ)) (hθ : ∀ᵐ x ∂ν, w x ≠ 0 → tsupport θ.1 ⊆ x.1.outside (τ x.1))
    (χ : Test U) (k : ℤ) :
    ∫ x, cis (x.2 (χ + cmTestOn θ)) * (w x.1 * if lev M x = k then 1 else 0) ∂paste ν hp hU O =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, cis (x.2 χ) * (w x.1 * if lev M x = k then 1 else 0) ∂paste ν hp hU O := by
  have := hJ.1
  have := paste_prob hp hJ hsnd hU hOU hO
  have hfst := paste_fst hp hJ hsnd hU hOU hO
  have hwQ : AEStronglyMeasurable (fun x : PlanePair p × Fld U => w x.1) (paste ν hp hU O) :=
    ((hw.mono (fst_le (ν := ν) τ)).mono_ac hfst).comp_measurable measurable_fst
  have hCQ := ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hC)
  have hlev := aem_lev (U := U) hp hJ hsnd hU hOU hO h
  have hlevR : AEMeasurable (fun x => (lev (U := U) M x : ℝ)) (paste ν hp hU O) :=
    (measurable_of_countable fun j : ℤ => (j : ℝ)).comp_aemeasurable hlev
  let g : ℕ → PlanePair p × Fld U → ℂ := fun N x =>
    ((N : ℂ)⁻¹) * ∑ i ∈ Finset.range N, cis (2 * π * i / N * ((lev M x - k : ℤ) : ℝ))
  have hint : ∀ (φ : Test U) (c : ℝ), Integrable (fun x : PlanePair p × Fld U =>
      cis (x.2 φ) * (w x.1 * cis (c * lev M x))) (paste ν hp hU O) := fun φ c => by
    refine Integrable.of_bound (C := C) ?_ (hCQ.mono fun x hx => ?_)
    · exact ((N21_2Fin.measurable_cis_pair _).comp measurable_snd).aestronglyMeasurable.mul
        (hwQ.mul (continuous_cis'.measurable.comp_aemeasurable
          (hlevR.const_mul c)).aestronglyMeasurable)
    · rw [norm_mul, norm_mul, norm_cis1, norm_cis1, one_mul, mul_one]; exact hx
  have hexp : ∀ (φ : Test U) N, ∫ x, cis (x.2 φ) * (w x.1 * g N x) ∂paste ν hp hU O =
      (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, cis (-(2 * π * i / N * k)) *
        ∫ x, cis (x.2 φ) * (w x.1 * cis (2 * π * i / N * lev M x)) ∂paste ν hp hU O := fun φ N => by
    have e : ∀ x : PlanePair p × Fld U, cis (x.2 φ) * (w x.1 * g N x) =
        (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, cis (-(2 * π * i / N * k)) *
          (cis (x.2 φ) * (w x.1 * cis (2 * π * i / N * lev M x))) := fun x => by
      have e1 : ∀ i : ℕ, cis (2 * π * i / N * ((lev M x - k : ℤ) : ℝ)) =
          cis (-(2 * π * i / N * k)) * cis (2 * π * i / N * lev M x) := fun i => by
        rw [← cis_add']; congr 1; push_cast; ring
      simp only [g, e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_const_mul, integral_finset_sum _ fun i _ => (hint φ _).const_mul _]
    simp only [integral_const_mul]
  have hg1 : ∀ N x, ‖g N x‖ ≤ 1 := fun N x => by
    show ‖(N : ℂ)⁻¹ * _‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_sum_le (Finset.range N) fun i : ℕ =>
      cis (2 * π * i / N * ((lev M x - k : ℤ) : ℝ))
    simp only [norm_cis1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0]
    · exact (inv_mul_cancel₀ (by positivity)).le
  have hlim : ∀ φ : Test U, Tendsto (fun N => ∫ x, cis (x.2 φ) * (w x.1 * g N x)
      ∂paste ν hp hU O) atTop (𝓝 (∫ x, cis (x.2 φ) * (w x.1 * if lev M x = k then 1 else 0)
        ∂paste ν hp hU O)) := fun φ => by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun N => ?_)
      (integrable_const _) (fun N => hCQ.mono fun x hx => ?_) (Eventually.of_forall fun x => ?_)
    · refine ((N21_2Fin.measurable_cis_pair _).comp measurable_snd).aestronglyMeasurable.mul
        (hwQ.mul ?_)
      refine AEStronglyMeasurable.const_mul ?_ _
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      refine (continuous_cis'.measurable.comp_aemeasurable (AEMeasurable.const_mul ?_ _))
        |>.aestronglyMeasurable
      have : (fun x : PlanePair p × Fld U => ((lev M x - k : ℤ) : ℝ)) = fun x =>
          (lev M x : ℝ) - k := by funext x; push_cast; ring
      rw [this]
      exact hlevR.sub_const _
    · rw [norm_mul, norm_mul, norm_cis1, one_mul]
      calc ‖w x.1‖ * ‖g N x‖ ≤ ‖w x.1‖ * 1 :=
            mul_le_mul_of_nonneg_left (hg1 N x) (norm_nonneg _)
        _ ≤ C := by rw [mul_one]; exact hx
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (|lev M x - k|).toNat] with N hN
      have h1 : |lev M x - k| < N := by omega
      show _ = cis (x.2 φ) * (w x.1 * ((N : ℂ)⁻¹ * _))
      rw [avg_cis _ h1]
      congr 2
      by_cases h2 : lev M x = k
      · rw [ite_eq_left h2, ite_eq_left (sub_eq_zero.2 h2)]
      · rw [ite_eq_right h2, ite_eq_right (sub_ne_zero.2 h2)]
  refine tendsto_nhds_unique (hlim (χ + cmTestOn θ)) (((hlim χ).const_mul _).congr fun N => ?_)
  rw [hexp, hexp, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [paste_dir_lev hp hJ hsnd hU hOU hO h0 hK hKne hKO h hτ hw hC θ hθ χ]
  ring

/-- **Quasi-invariance of the pasted law under the deck shift.** -/
theorem paste_shift (θ : zsSub (U : Set ℂ)) (hθ : ∀ z ∈ points O, θ.1 z = 1) (j : ℤ) :
    (paste ν hp hU O).map (Prod.map id fun h => h + dirFld U θ (j * p.r)) ≪ paste ν hp hU O := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have := hJ.1
  have hml := locallyIntegrableOn_of_proper hU
  have hZ := hU.1.2
  have hG := N25_2.gff_gffLaw hZ hml
  have hP := hG.1
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have hS : ∀ s, Measurable fun h : Fld U => h + dirFld U θ s := fun s =>
    N25_2.measurable_add_fld _
  refine glue_shift (measurable_pr hp) (measurable_rd hOU')
    (paste_equiv hp hsnd hU hOU hO).1 (hS _) ?_ fun h => ?_
  · set s := (j : ℝ) * p.r
    have h1 := gff_map_eq hU (N26_1Fin.gff_tilt hZ hml hG θ s)
    have h2 : (gffLaw U m).map (fun h : Fld U => h + dirFld U θ s) =
        (gffLaw U m).withDensity fun h => ENNReal.ofReal (N26_1Fin.dens m θ s h) := by
      have h3 := congrArg (fun μ : Measure (Fld U) => μ.map fun h => h + dirFld U θ s) h1
      refine h3.symm.trans ?_
      show ((((gffLaw U m).withDensity _).map fun h : Fld U => h + dirFld U θ (-s)).map _) = _
      rw [Measure.map_map (hS _) (hS _)]
      refine Eq.trans ?_ Measure.map_id
      congr 1
      funext h
      show h + dirFld U θ (-s) + dirFld U θ s = h
      unfold dirFld
      rw [neg_smul]; abel
    rw [h2]
    exact withDensity_absolutelyContinuous _ _
  · refine (N21_2Fin.reduce_eq_iff.2 ⟨j, ?_⟩).symm
    refine N25_2.fld_ext fun φ => ?_
    rw [N21_2Fin.shift_apply, N2_3R.restrictField_apply hOU', N2_3R.restrictField_apply hOU']
    show h _ + dirFld U θ _ _ = _
    rw [dirFld_apply]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show asTest U φ z * θ.1 z = φ z
    rw [N4_7.asTest_apply hOU']
    by_cases hz : z ∈ points O
    · rw [hθ z hz, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), zero_mul]

/-- the shift moves the integer -/
theorem lev_shift (h0 : (0 : ℂ) ∈ points O) {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField}
    {n : PlanePair p → ℤ} (h : StopData ν τ M n)
    (θ : zsSub (U : Set ℂ)) (hθ : ∀ z ∈ points O, θ.1 z = 1) (j : ℤ) :
    ∀ᵐ x ∂paste ν hp hU O, lev M (x.1, x.2 + dirFld U θ (j * p.r)) = lev M x + j := by
  have hr := r_pos hp
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  filter_upwards [lev_spec hp hJ hsnd hU hOU hO h0 h] with x hx
  obtain ⟨-, -, -, h1⟩ := hx
  refine nIdx_eq hr ?_
  have h2 := h1.add_const (p.r * j)
  rw [← mul_add] at h2
  push_cast
  refine h2.congr' ?_
  filter_upwards [nearTest_tsupport h0] with k hk
  show _ = x.2 (toW U (nearTest k)) + dirFld U θ _ (toW U (nearTest k)) - _
  have e : ∫ z, toW U (nearTest k) z * θ.1 z = 1 := by
    rw [← mass_nearTest k]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show toW U (nearTest k) z * θ.1 z = nearTest k z
    rw [toW_apply (hk.trans hOU')]
    by_cases hz : z ∈ points O
    · rw [hθ z hz, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hk h), zero_mul]
  rw [dirFld_apply, e]
  ring

end Sel

end IGBlueprint.Lib.N22_1Fin
