import IGBlueprint.Lib.N47_2FinNoz
import IGBlueprint.Lib.N6_1Gir

/-!
# Node 72.2, no full fusion: a gap system with a constant drift

`ae_no_zero'`: the statement `ae_no_zero` of 47.2 for the noise `B t + c t`. On `[0,T]` this noise is a Brownian motion under an
equivalent law (Girsanov), and one localized event (`event_le'`) sees only `[0,T]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin InteractingSLE

section Event

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {e ε η : ℝ} {m i₀ : ι} {X : ι → ℝ≥0 → Ω → ℝ} {B B' : ℝ≥0 → Ω → ℝ}

/-- **One localized event.** The noise of the system is a Brownian motion up to `T`. -/
theorem event_le' [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω)) {G : Set Ω}
    (hG : MeasurableSet G) (hGc : P Gᶜ = 0) (hS : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B' · ω)) (hε : 0 < ε)
    (he : 1 ≤ e ^ 2) (htot : e ^ 2 / 2 - 2 ≤ ∑ j, ρ j) {s : ℝ} (hs : ∀ ω ∈ G, X m 0 ω = s) (hsy : s < y₀ ρ)
    (hη : 0 < η) (hηs : η ≤ s) (hη1 : η < 1) (n : ℕ) (T : ℝ≥0)
    (hT : ∀ ω, ∀ t ≤ T, B' t ω = B t ω) :
    P {ω | ω ∈ G ∧ ∃ t ≤ T, X m t ω ≤ η ∧ ∀ u ≤ t, |B u ω| < n ∧ X m u ω < y₀ ρ ∧ Gq (vG ρ m X G) (wG η m i₀ X G) u ω < n} ≤
      ENNReal.ofReal ((-Real.log s + 4 * π / ((1 / e ^ 2) * min 1 ε) * s ^ (-(1 / e ^ 2)) + Cg ρ * T) / (-Real.log η)) := by
  have hv := dens_v hX hXc hG hGc hS
  have hw := dens_w hη hX hXc hG hGc hS
  have hB' : IsFilteredBrownianReal (Ito.nullAugmented 𝓕 P) B P := by
    have := (Ito.isFilteredBrownianReal_modify hB MeasurableSet.univ (by simp) fun ω _ => hBc ω).1
    simpa using this
  have hq : 0 < e ^ 2 := by linarith
  set β : ℝ := 1 / e ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hq]; exact he
  have hm : 0 < min 1 ε := lt_min one_pos hε
  set A : ℝ := 4 * π / (β * min 1 ε) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the process is the last gap
  have hYX : ∀ ω ∈ G, ∀ t ≤ T, Yq s e (vG ρ m X G) B t ω = X m t ω := fun ω hω t ht => by
    have h1 := (hS ω hω).eq m t
    rw [hT ω t ht] at h1
    have h2 : Iq (vG ρ m X G) t ω = cotInt (fun t => X m t ω) t + ∑ j, ρ j / 2 * cotInt (fun t => X j t ω) t := by
      unfold Iq cotInt
      simp only [vG, hω, ite_true]
      rw [intervalIntegral.integral_add ((hS ω hω).cot_int m _ _)
        ((hS ω hω).sum_int _ _),
        intervalIntegral.integral_finsetSum fun j _ => ((hS ω hω).cot_int j _ _).const_mul _]
      simp only [intervalIntegral.integral_const_mul]
    unfold Yq
    rw [h2, ← hs ω hω]
    linarith
  have hL : ∀ ω ∈ G, ∀ t : ℝ≥0, Iq (wG η m i₀ X G) t ω = -∫ u in (0 : ℝ)..t, rate η m i₀ (fun i t => X i t ω) u.toNNReal := by
    intro ω hω t
    unfold Iq
    simp only [wG, hω, ite_true]
    exact intervalIntegral.integral_neg
  refine measure_low_le (e := e) (G := G) hB' hv hw hBc hB0 ⟨hηs, hsy.le⟩ hη hη1 (min_le_left _ _) (Nat.cast_nonneg n) hA0
    (Cg_nonneg ρ) T (by rw [ae_iff]; exact hGc) (fun ω hω => ?_) fun ω hω hωE => ?_
  · have h := hS ω hω
    have hall : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), ∀ j, X j u.toNNReal ω ∈ Ioo 0 (2 * π) :=
      ae_all_iff.2 fun j => h.ae_mem j T
    filter_upwards [hall, ae_restrict_mem measurableSet_Icc] with u hu huT hY
    have huT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT.2
    rw [hYX ω hω _ huT'] at hY
    set t := u.toNNReal with ht
    set x := X m t ω with hx
    set z := X i₀ t ω with hz
    have hx0 : 0 < x := (hu m).1
    have hz0 : 0 < z := (hu i₀).1
    have hxπ : x ≤ π := hY.2.trans ((min_le_left _ _).trans (by linarith [Real.pi_gt_three]))
    have hzx : z ≤ x := (h.le m t).1
    set V := Real.exp (-(-β * Iq (wG η m i₀ X G) t ω)) * x ^ (-β) with hV
    have hV0 : 0 ≤ V := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
    have hVb : (x - z) / x ≤ 2 * π * V := by
      have p0 : 0 ≤ (x - z) / x := div_nonneg (by linarith) hx0.le
      have p1 : (x - z) / x ≤ 1 := (div_le_one hx0).2 (by linarith)
      have p2 : (x - z) / x ≤ ((x - z) / x) ^ β := by
        calc (x - z) / x = ((x - z) / x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' p0 p1 hβ0.le hβ1
      have p3 : (x - z) / x ≤ 2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x := by
        refine div_le_div_of_nonneg_right ?_ hx0.le
        have := h.decay hη t
        rwa [← hL ω hω] at this
      have p4 : ((x - z) / x) ^ β ≤ (2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x) ^ β := Real.rpow_le_rpow p0 p3 hβ0.le
      have p5 : (2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x) ^ β = (2 * π) ^ β * V := by
        rw [Real.div_rpow (by positivity) hx0.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
          hV, Real.rpow_neg hx0.le, div_eq_mul_inv, mul_assoc]
        congr 3; ring
      have p6 : (2 * π) ^ β ≤ 2 * π := by
        have h2π : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
        calc (2 * π) ^ β ≤ (2 * π) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2π hβ1
          _ = 2 * π := Real.rpow_one _
      calc _ ≤ _ := p2.trans (p4.trans_eq p5)
        _ ≤ _ := mul_le_mul_of_nonneg_right p6 hV0
    have hgen := gen_ineq (ρ := ρ) (x := fun j => X j t ω) (ε := ε) (X := x) (z := z) (q := e ^ 2) (V := V) (β := β)
      (A := A) (d := 2 * π) (v := vG ρ m X G t ω) hε htot ⟨hx0, hxπ⟩ hz0 (h.le · t) hzx (h.low t)
      (y₀_small hx0.le hY.2) hβ0 (by rw [hβ, one_div, inv_mul_cancel₀ hq.ne']) hA0 hV0 hVb
      (by rw [hA]; field_simp; linarith) (by simp only [vG, hω, ite_true]; rfl)
    refine le_trans (le_of_eq ?_) hgen
    have hwv : wG η m i₀ X G t ω = -(2 / (x * z)) := by
      simp only [wG, hω, ite_true, rate]
      rw [max_eq_left hY.1]
    unfold gLog gPow gnq
    rw [← ht, hYX ω hω _ huT', ← hx, hwv]
    have r1 : x ^ (-β - 1) = x ^ (-β) / x := by rw [Real.rpow_sub hx0, Real.rpow_one]
    have r2 : x ^ (-β - 2) = x ^ (-β) / x ^ 2 := by
      rw [Real.rpow_sub hx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    beta_reduce
    rw [r1, r2, hV]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    field_simp
    ring
  · obtain ⟨-, t, htT, h1, h2⟩ := hωE
    refine ⟨t, htT, by rw [hYX ω hω t htT]; exact h1, fun u hu => ?_⟩
    rw [hYX ω hω u (hu.trans htT)]
    exact h2 u hu

/-- The last gap does not vanish by time `T` before it reaches the level `y₀`. -/
theorem no_zero_upto [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hS : ∀ᵐ ω ∂P, Sys ρ e ε m i₀ (fun i t => X i t ω) (B' · ω)) (hε : 0 < ε) (he : 1 ≤ e ^ 2)
    (htot : e ^ 2 / 2 - 2 ≤ ∑ j, ρ j) {s : ℝ} (hs0 : 0 < s) (hs : ∀ᵐ ω ∂P, X m 0 ω = s) (hsy : s < y₀ ρ) (T : ℕ)
    (hT : ∀ ω, ∀ t ≤ (T : ℝ≥0), B' t ω = B t ω) : ∀ᵐ ω ∂P, ¬∃ t ≤ (T : ℝ≥0), X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hS.and hs))
  set G := Nᶜ with hGdef
  have hG : MeasurableSet G := hN.compl
  have hGc : P Gᶜ = 0 := by rwa [hGdef, compl_compl]
  have hGp : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B' · ω) ∧ X m 0 ω = s := fun ω hω => by
    by_contra hp; exact hω (hsub hp)
  set Z : ℕ → Set Ω := fun T => {ω | ω ∈ G ∧ ∃ t ≤ (T : ℝ≥0), X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ} with hZ
  have hZ0 : P (Z T) = 0 := by
    set c : ℝ := -Real.log s + 4 * π / ((1 / e ^ 2) * min 1 ε) * s ^ (-(1 / e ^ 2)) + Cg ρ * ((T : ℝ≥0) : ℝ) with hc
    have hle : ∀ η, 0 < η → η ≤ s → η < 1 → P (Z T) ≤ ENNReal.ofReal (c / (-Real.log η)) := by
      intro η hη hηs hη1
      set E : ℕ → Set Ω := fun n => {ω | ω ∈ G ∧ ∃ t ≤ (T : ℝ≥0), X m t ω ≤ η ∧ ∀ u ≤ t, |B u ω| < n ∧ X m u ω < y₀ ρ ∧
        Gq (vG ρ m X G) (wG η m i₀ X G) u ω < n} with hE
      have hEb : ∀ n, P (E n) ≤ ENNReal.ofReal (c / (-Real.log η)) := fun n =>
        event_le' hB hBc hB0 hX hXc hG hGc (fun ω hω => (hGp ω hω).1) hε he htot (fun ω hω => (hGp ω hω).2) hsy hη hηs hη1 n T hT
      have hEm : Monotone E := by
        intro n n' hnn ω hω
        obtain ⟨hg, t, ht, h0, hu⟩ := hω
        have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
        exact ⟨hg, t, ht, h0, fun u hut => ⟨(hu u hut).1.trans_le h1, (hu u hut).2.1, (hu u hut).2.2.trans_le h1⟩⟩
      have hU : P (⋃ n, E n) ≤ ENNReal.ofReal (c / (-Real.log η)) := by
        rw [hEm.measure_iUnion]; exact iSup_le hEb
      refine (measure_mono fun ω hω => ?_).trans hU
      obtain ⟨hg, t, ht, h0, hu⟩ := hω
      have hv := dens_v (P := P) hX hXc hG hGc fun ω hω => (hGp ω hω).1
      have hw := dens_w (P := P) hη hX hXc hG hGc fun ω hω => (hGp ω hω).1
      obtain ⟨u₁, -, hu₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
        ((hBc ω).abs.continuousOn (s := Icc 0 t))
      obtain ⟨u₂, -, hu₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
        (((hv.total hw).cont ω).continuousOn (s := Icc 0 t))
      obtain ⟨n1, h1⟩ := exists_nat_gt |B u₁ ω|
      obtain ⟨n2, h2⟩ := exists_nat_gt (Gq (vG ρ m X G) (wG η m i₀ X G) u₂ ω)
      refine mem_iUnion.2 ⟨max n1 n2, hg, t, ht, by rw [h0]; exact hη.le, fun u hut => ⟨?_, hu u hut, ?_⟩⟩
      · refine (hu₁ ⟨zero_le, hut⟩).trans_lt (h1.trans_le ?_)
        exact_mod_cast le_max_left _ _
      · refine lt_of_le_of_lt (hu₂ ⟨zero_le, hut⟩) (h2.trans_le ?_)
        exact_mod_cast le_max_right _ _
    have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (c / (-Real.log η))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => c / (-Real.log η)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_div_atTop c
      simpa using ENNReal.tendsto_ofReal h1
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    have h2 : Ioo (0 : ℝ) (min s 1) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hs0 one_pos)
    filter_upwards [h2] with η hη
    exact hle η hη.1 (hη.2.le.trans (min_le_left _ _)) (hη.2.trans_le (min_le_right _ _))
  have hG' : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hGc
  filter_upwards [hG', measure_eq_zero_iff_ae_notMem.1 hZ0] with ω hω h1
  rintro ⟨t, ht, h0, hu⟩
  exact h1 ⟨hω, t, ht, h0, hu⟩

end Event

section Drift

open InteractingSLE.Girsanov IGBlueprint.Lib.N6_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {e ε : ℝ} {m i₀ : ι} {X : ι → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The constant drift up to time `T`. -/
def cst (c : ℝ) (T : ℝ≥0) (t : ℝ≥0) (_ : Ω) : ℝ := if t ≤ T then c else 0

omit mΩ in
theorem cst_int (c : ℝ) (T t : ℝ≥0) (f : ℝ → ℝ) (h0 : f 0 = 0) (ω : Ω) :
    IntervalIntegrable (fun u : ℝ => f (cst c T u.toNNReal ω)) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, f (cst c T u.toNNReal ω) = f c * min (t : ℝ) T := by
  have e : (fun u : ℝ => f (cst c T u.toNNReal ω)) = (Iic (T : ℝ)).indicator fun _ => f c := by
    funext u
    by_cases h : u ≤ T
    · rw [indicator_of_mem (show u ∈ Iic (T : ℝ) from h)]
      unfold cst; rw [ite_eq_left (Real.toNNReal_le_iff_le_coe.2 h)]
    · rw [indicator_of_notMem (show u ∉ Iic (T : ℝ) from h)]
      unfold cst; rw [ite_eq_right fun h' => h (Real.toNNReal_le_iff_le_coe.1 h'), h0]
  rw [e]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    exact (integrableOn_const (by simp)).indicator measurableSet_Iic
  · rw [intervalIntegral.integral_of_le t.coe_nonneg, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [show Ioc (0 : ℝ) t ∩ Iic (T : ℝ) = Ioc 0 (min (t : ℝ) T) by ext u; simp]
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min t.coe_nonneg T.coe_nonneg)]

/-- **The last gap does not vanish**, with a constant drift. -/
theorem ae_no_zero' (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω)) {c : ℝ}
    (hS : ∀ᵐ ω ∂P, Sys ρ e ε m i₀ (fun i t => X i t ω) (fun t => B t ω + c * t)) (hε : 0 < ε) (he : 1 ≤ e ^ 2)
    (htot : e ^ 2 / 2 - 2 ≤ ∑ j, ρ j) {s : ℝ} (hs0 : 0 < s) (hs : ∀ᵐ ω ∂P, X m 0 ω = s) (hsy : s < y₀ ρ) :
    ∀ᵐ ω ∂P, ¬∃ t, X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ := by
  have key : ∀ T : ℕ, ∀ᵐ ω ∂P, ¬∃ t ≤ (T : ℝ≥0), X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ := fun T => by
    have hreg : IsRiemannRegular P (cst (Ω := Ω) c T) := by
      refine ae_of_all _ fun ω => ae_of_all _ fun u => ?_
      by_cases h : u.toNNReal ≤ T
      · refine (continuousWithinAt_const (b := c)).congr (fun v hv => ?_) ?_
        · unfold cst; rw [ite_eq_left (le_trans hv h)]
        · unfold cst; rw [ite_eq_left h]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with v hv
        unfold cst; rw [ite_eq_right (not_le.2 hv)]
    have hint : ∀ (ω : Ω) (t : ℝ), IntervalIntegrable (fun u : ℝ => cst c (T : ℝ≥0) u.toNNReal ω ^ 2) volume 0 t := fun ω t => by
      rcases le_total 0 t with ht | ht
      · have := (cst_int c T t.toNNReal (fun x => x ^ 2) (by simp) ω).1
        rwa [Real.coe_toNNReal _ ht] at this
      · refine (intervalIntegrable_const (c := c ^ 2)).congr fun u hu => ?_
        rw [uIoc_of_ge ht] at hu
        unfold cst
        rw [Real.toNNReal_of_nonpos hu.2, ite_eq_left zero_le]
    have hE : ∀ (ω : Ω) (t : ℝ≥0), quadInt (cst c (T : ℝ≥0)) t ω ≤ c ^ 2 * (T : ℝ≥0) := fun ω t => by
      show ∫ u in (0 : ℝ)..t, _ ≤ _
      rw [(cst_int c T t (fun x => x ^ 2) (by simp) ω).2]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg c)
    obtain ⟨Z, hZm, hZ0, -, -, -, -, hpos, hBM⟩ := girsanov_energy (θ := cst c T) (b := c ^ 2 * (T : ℝ≥0)) hB (ae_of_all _ hBc)
      (fun i => (Measurable.stronglyMeasurable (Measurable.ite (measurableSet_le (measurable_subtype_coe.comp
        (@measurable_fst _ _ _ (𝓕 i))) measurable_const) measurable_const measurable_const)))
      hreg hint hE
    · have hQ : IsProbabilityMeasure (weight P Z) := hBM.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      have hdr : ∀ t ω, girsanovProcess B (cst c T) t ω = B t ω + c * min (t : ℝ) (T : ℝ≥0) := fun t ω => by
        show _ + ∫ u in (0 : ℝ)..t, _ = _
        rw [show (∫ u in (0 : ℝ)..t, cst c T u.toNNReal ω) = _ from (cst_int c T t id rfl ω).2]; rfl
      have hPQ : P ≪ weight P Z := by
        refine withDensity_absolutelyContinuous' (hZm.ennreal_ofReal.aemeasurable) ?_
        filter_upwards [hpos] with ω h using (ENNReal.ofReal_pos.2 h).ne'
      have hQP : weight P Z ≪ P := withDensity_absolutelyContinuous _ _
      refine hPQ.ae_le (no_zero_upto (B := girsanovProcess B (cst c T)) (B' := fun t ω => B t ω + c * t) hBM (fun ω => ?_) (fun ω => ?_) hX hXc
        (hQP.ae_le hS) hε he htot hs0 (hQP.ae_le hs) hsy T fun ω t ht => ?_)
      · simp only [hdr]
        exact (hBc ω).add (continuous_const.mul (NNReal.continuous_coe.min continuous_const))
      · rw [hdr, hB0]; simp
      · rw [hdr, min_eq_left (NNReal.coe_le_coe.2 ht)]
  filter_upwards [ae_all_iff.2 key] with ω h1
  rintro ⟨t, h0, hu⟩
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact h1 T ⟨t, hT, h0, hu⟩

end Drift

end IGBlueprint.Lib.N72_2Fin
